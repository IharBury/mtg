import Mtg.Engine.Catalog
import Mtg.Engine.Catalog.Duskmourn
import Mtg.Engine.Game
import Mtg.Engine.Agent
import Mtg.Engine.Tests.Common

/-!
# "Activated This Turn" (CR 700.10)

End-to-end parser, canonical `ToOracle` round-trip, and runtime gameplay tests
covering **CR 700.10** (*"Some cards refer to a permanent 'that was activated
this turn.' This means that the permanent was the source of an ability that was
activated this turn, regardless of whether that permanent still has that
activated ability or the player who activated it is still in the game."*):

1. **Parser, AST (`ObjectHistoryPred.activatedThisTurn`), Layer-3 `HasTextChange`,
   Negative Parse Guards, & Canonical `ToOracle` Round-Trips**:
   - Official Gatherer paper CR 700.10 card *Cut Short* (MOM #10, both with and
     without Convoke reminder text)
   - Synthetic positive/negated singular & plural noun-phrase clauses, standalone
     conditions (`"if that permanent was/wasn't activated this turn"`, `"if it
     was/wasn't activated this turn"`, `"as long as this permanent was/wasn't
     activated this turn"`), activation restrictions, LKI trigger conditions,
     and CR 613 Layer 4 / Layer 6 / Layer 7 static abilities
   - Layer-3 `HasTextChange` invariance and negative parse guards (*Deadlock Trap*,
     *Dragon Whelp*, and `"Its activated abilities can't be activated this turn."`)
2. **Core CR 700.10 Semantics — *Cut Short* & Official Gatherer Rulings (2023-04-14)**:
   - Unactivated planeswalker & untapped creature rejected; tapped creature
     destroyed (including paying with Convoke, and Convoke tapping NOT counting
     as activating the tapped creature)
   - Planeswalker loyalty abilities (`+1`, `0`, `-2`, `-X`)
   - Ability lifecycle: still on the stack (in-response *Cut Short*), resolved,
     countered (*Stifle*), and fizzled (illegal target)
   - Non-loyalty activated abilities AND activated mana abilities on a planeswalker
   - Layer-6 ability loss (*Dress Down* / lose all abilities) — still activated
   - Emblems are separate (CR 114.5 / Gatherer ruling): activating an emblem's
     ability does NOT mark its source planeswalker (or the emblem) as activated
3. **All Activation Sources vs. Non-Activation Exclusions**:
   - Permanent types & activation paths: creature activated ability, `{T}`
     ability, `{Q}` untap ability, mana dork (`tapForMana`), basic land
     (`Forest` tapped for `{G}`), Equipment (`Equip`), Vehicle (`Crew`),
     Mount (`Saddle`), Outlast, Exhaust, Artifact, Enchantment
   - Exclusions: triggered abilities (upkeep trigger & triggered mana ability
     *Wild Growth*), static abilities, playing a land (CR 116.2a / 305.1),
     turning face up via Morph (CR 116.2b / 702.37e), unlocking a Room door
     (CR 116.2m / 709.5e), tapping for Convoke (CR 702.51a), copying an
     activated ability on the stack (CR 707.10), CR 734.1 reversed activation
     proposals, and non-battlefield activations (hand Cycling, graveyard
     activation countered by *Stifle*, command-zone emblem activation)
4. **Identity, Zone Changes, Type Changes, Phasing, LKI, Layer 4/6/7 Statics,
   Multiplayer Departed Activator (CR 700.10 / CR 800.4a), & Replay Determinism**:
   - Turn-boundary reset on turn `T + 1`
   - CR 400.7 blink/flicker identity reset vs. CR 701.27 in-place transform
     preservation vs. exile-and-return transform reset
   - Type change after activation (artifact/creature activated, then becomes a
     planeswalker → legal target for *Cut Short*)
   - Phasing out & back in within the same turn (CR 702.26b,d)
   - LKI trigger evaluation on a permanent that leaves the battlefield after
     activating (vs. unactivated permanent leaving, and CR 601.2h–i / 603.4
     self-sacrifice cost timing)
   - Layer-4 (`evalObjPredL4` / `evalCondL4`), Layer-6, and Layer-7 static
     abilities and continuous filters
   - 3-player FFA: stolen planeswalker activated by an opponent who then concedes
     (CR 700.10 / CR 800.4a) remains activated this turn and legal for *Cut Short*
   - Exact `Game.replayEvents` determinism
-/

namespace Mtg.Engine.Tests.ActivatedThisTurn

open Mtg.Engine
open Mtg.Engine.Catalog
open Mtg.Engine.Tests

private def actMain : Game :=
  emptyHand (emptyHand (skipTo started .precombatMain 40) ⟨0⟩) ⟨1⟩

private def actEveryColor (g : Game) (p : PlayerId) (n : Nat) : Game :=
  [Color.white, .blue, .black, .red, .green].foldl (fun acc c => withMana acc p c n) g

private def actRoundtripOk (c : CardDef) : Bool :=
  c.modellingError?.isNone &&
    match parseOracleCard c.renderFullOracle with
    | .ok c2 => c2 == c
    | .error _ => false

private def actPassAll (g : Game) : Game := Id.run do
  let mut cur := g
  for _ in [0:16] do
    if cur.pending != .none || cur.stack.isEmpty || cur.over then break
    match cur.actor with
    | some p => cur := mustApply cur p .pass
    | none => break
  return cur

private def actPayIfNeeded (g : Game) (p : PlayerId) : Game :=
  match g.pending with
  | .activateManaAbilities _ => mustApply g p .pay
  | _ => g

private def actAdvanceToNextTurnMain (g : Game) (maxSteps : Nat := 160) : Game := Id.run do
  let startTurn := g.turnNumber
  let mut cur := g
  for _ in [0:maxSteps] do
    if cur.turnNumber > startTurn && cur.step == .precombatMain then break
    if cur.over then break
    match cur.pending with
    | .none =>
      match cur.actor with
      | some p => cur := mustApply cur p .pass
      | none => break
    | .declareAttackers | .declareBlockers => cur := applyIdle cur
    | _ => break
  return cur

private def actAddPerm (g : Game) (card : CardDef) (owner : PlayerId)
    (controller : PlayerId := owner) (summoningSick : Bool := false)
    (tapped : Bool := false) (faceDown : Bool := false)
    (counters : CounterBag := #[]) : Game × ObjectId :=
  let (g1, obj) := g.allocObject card owner .battlefield (some controller)
    (status := { summoningSick, tapped, faceDown, counters })
  (g1, obj.id)

private def actCastOneTarget (g : Game) (p : PlayerId) (cardName : String) (t : Target) : Game :=
  let id := (handCardNamed g p cardName).id
  let g1 := mustApply g p (.cast id)
  let g2 := mustApply g1 p (.target t)
  let g3 := actPayIfNeeded g2 p
  actPassAll g3

private def actCanTargetWith (g : Game) (p : PlayerId) (cardName : String) (t : Target) : Bool :=
  let id := (handCardNamed g p cardName).id
  match g.apply p (.cast id) with
  | .ok g1 => (g1.apply p (.target t)).isOk
  | .error _ => false

private def actHasHistoryActivated : ObjectPred → Bool
  | .history .activatedThisTurn => true
  | .all ps | .any ps => ps.attach.any fun ⟨q, _⟩ => actHasHistoryActivated q
  | .not q | .unlessBracketRemoved _ q => actHasHistoryActivated q
  | _ => false

/-! ### 1. Official Gatherer Card (*Cut Short*) & Synthetic Fixtures -/

/-- Official Gatherer *Cut Short* (MOM #10, with Convoke reminder text). -/
private def aCutShort : CardDef :=
  parseOracleCard! (String.intercalate "\n" [
    "Cut Short",
    "{2}{W}",
    "Instant",
    "Convoke (Your creatures can help cast this spell. Each creature you tap while casting this spell pays for {1} or one mana of that creature's color.)",
    "Destroy target planeswalker that was activated this turn or tapped creature."
  ])

/-- Official Gatherer *Cut Short* without Convoke reminder text. -/
private def aCutShortBare : CardDef :=
  parseOracleCard! (String.intercalate "\n" [
    "Cut Short",
    "{2}{W}",
    "Instant",
    "Convoke",
    "Destroy target planeswalker that was activated this turn or tapped creature."
  ])

/-- Synthetic *Cut Short* variants covering positive/negated, singular/plural, conditions,
restrictions, triggers, and Layer 4/6/7 statics. -/
private def aDestroyPermActivated : CardDef :=
  parseOracleCard! (String.intercalate "\n" [
    "Destroy Activated Perm Test",
    "{1}{W}",
    "Instant",
    "Destroy target permanent that was activated this turn."
  ])

private def aExileCreatureActivated : CardDef :=
  parseOracleCard! (String.intercalate "\n" [
    "Exile Activated Creature Test",
    "{1}{W}",
    "Instant",
    "Exile target creature that was activated this turn."
  ])

private def aDestroyUnactivatedArtifact : CardDef :=
  parseOracleCard! (String.intercalate "\n" [
    "Destroy Unactivated Artifact Test",
    "{1}{W}",
    "Instant",
    "Destroy target artifact that wasn't activated this turn."
  ])

private def aDestroyAllActivatedPerms : CardDef :=
  parseOracleCard! (String.intercalate "\n" [
    "Destroy All Activated Perms Test",
    "{3}{W}",
    "Sorcery",
    "Destroy all permanents that were activated this turn."
  ])

private def aTapAllUnactivatedCreatures : CardDef :=
  parseOracleCard! (String.intercalate "\n" [
    "Tap All Unactivated Creatures Test",
    "{2}{W}",
    "Instant",
    "Tap all creatures that weren't activated this turn."
  ])

private def aStaticL7IfActivated : CardDef :=
  parseOracleCard! (String.intercalate "\n" [
    "Static L7 Activated Test",
    "{1}{G}",
    "Creature — Elf",
    "2/2",
    "{1}: You gain 1 life.",
    "As long as this permanent was activated this turn, this permanent gets +2/+2."
  ])

private def aStaticL6IfNotActivated : CardDef :=
  parseOracleCard! (String.intercalate "\n" [
    "Static L6 Unactivated Test",
    "{1}{U}",
    "Creature — Wizard",
    "1/3",
    "{1}: You gain 1 life.",
    "As long as this permanent wasn't activated this turn, this permanent has hexproof."
  ])

private def aStaticL4IfActivated : CardDef :=
  parseOracleCard! (String.intercalate "\n" [
    "Static L4 Activated Test",
    "{2}",
    "Creature — Construct",
    "2/2",
    "{1}: You gain 1 life.",
    "As long as this permanent was activated this turn, this permanent is an artifact in addition to its other types."
  ])

private def aStaticL4FilterActivated : CardDef :=
  parseOracleCard! (String.intercalate "\n" [
    "Static L4 Filter Activated Test",
    "{2}{G}",
    "Enchantment",
    "Each creature that was activated this turn is a Beast in addition to its other types."
  ])

private def aLeaveTriggerIfActivated : CardDef :=
  parseOracleCard! (String.intercalate "\n" [
    "Leave Trigger Activated Test",
    "{1}{U}",
    "Enchantment",
    "Whenever a permanent leaves the battlefield, if it was activated this turn, draw a card."
  ])

private def aTargetFollowupIfActivated : CardDef :=
  parseOracleCard! (String.intercalate "\n" [
    "Target Followup Activated Test",
    "{1}{W}",
    "Instant",
    "Tap target permanent. If that permanent was activated this turn, draw a card."
  ])

private def aTargetFollowupIfNotActivated : CardDef :=
  parseOracleCard! (String.intercalate "\n" [
    "Target Followup Unactivated Test",
    "{1}{W}",
    "Instant",
    "Tap target permanent. If that permanent wasn't activated this turn, you gain 2 life."
  ])

private def aActivateOnlyIfActivated : CardDef :=
  parseOracleCard! (String.intercalate "\n" [
    "Activate Only If Activated Test",
    "{2}",
    "Artifact",
    "{1}: You gain 1 life.",
    "{1}: Draw a card. Activate only if this permanent was activated this turn."
  ])

private def aActivateOnlyIfNotActivated : CardDef :=
  parseOracleCard! (String.intercalate "\n" [
    "Activate Only If Unactivated Test",
    "{2}",
    "Artifact",
    "{1}: You gain 1 life.",
    "{1}: Draw a card. Activate only if this permanent wasn't activated this turn."
  ])

/-- Negative parse guard fixtures (other cards mentioning "activated this turn" / "has been activated"). -/
private def aGuardDeadlockTrap : CardDef :=
  parseOracleCard! (String.intercalate "\n" [
    "Deadlock Trap",
    "{3}",
    "Artifact",
    "This artifact enters tapped.",
    "When this artifact enters, you get {E}{E} (two energy counters).",
    "{T}, Pay {E}: Tap target creature or planeswalker. Its activated abilities can't be activated this turn."
  ])

private def aGuardCantBeActivated : CardDef :=
  parseOracleCard! (String.intercalate "\n" [
    "Ability Lock Guard Test",
    "{1}{U}",
    "Instant",
    "Tap target creature. Its activated abilities can't be activated this turn."
  ])

private def aGuardDragonWhelp : CardDef :=
  parseOracleCard! (String.intercalate "\n" [
    "Dragon Whelp",
    "{2}{R}{R}",
    "Creature — Dragon",
    "2/3",
    "Flying",
    "{R}: This creature gets +1/+0 until end of turn. If this ability has been activated four or more times this turn, sacrifice this creature at the beginning of the next end step."
  ])

/-- Gameplay fixtures for CR 700.10 tests. -/
private def aTestPlaneswalker : CardDef :=
  parseOracleCard! (String.intercalate "\n" [
    "Test Walker",
    "{2}{U}",
    "Legendary Planeswalker — Jace",
    "4",
    "+1: You gain 1 life.",
    "0: Scry 1.",
    "-2: Target creature gets -1/-1 until end of turn.",
    "-X: You gain X life."
  ])

private def aWalkerWithNonLoyalty : CardDef :=
  parseOracleCard! (String.intercalate "\n" [
    "Multi Ability Walker",
    "{2}{G}",
    "Legendary Planeswalker — Nissa",
    "3",
    "+1: You gain 1 life.",
    "{1}: You gain 1 life.",
    "{T}: Add {G}."
  ])

private def aWalkerWithStaticAndTrigger : CardDef :=
  parseOracleCard! (String.intercalate "\n" [
    "Passive Walker",
    "{2}{W}",
    "Legendary Planeswalker — Gideon",
    "4",
    "Creatures you control get +1/+1.",
    "At the beginning of your upkeep, you gain 1 life.",
    "+1: You gain 1 life."
  ])

private def aStifle : CardDef :=
  parseOracleCard! (String.intercalate "\n" [
    "Stifle",
    "{U}",
    "Instant",
    "Counter target activated or triggered ability."
  ])

private def aStripAbilities : CardDef :=
  parseOracleCard! (String.intercalate "\n" [
    "Strip Abilities Test",
    "{1}{U}",
    "Instant",
    "Target permanent loses all abilities until end of turn."
  ])

private def aBlinkPerm : CardDef :=
  parseOracleCard! (String.intercalate "\n" [
    "Blink Perm Test",
    "{W}",
    "Instant",
    "Exile target permanent, then return it to the battlefield under its owner's control."
  ])

private def aMakePlaneswalker : CardDef :=
  parseOracleCard! (String.intercalate "\n" [
    "Make Planeswalker Test",
    "{1}{U}",
    "Instant",
    "Target permanent becomes a planeswalker in addition to its other types until end of turn."
  ])

private def aPhaseOutPerm : CardDef :=
  parseOracleCard! (String.intercalate "\n" [
    "Phase Out Test",
    "{U}",
    "Instant",
    "Target permanent phases out."
  ])

private def aStealPerm : CardDef :=
  parseOracleCard! (String.intercalate "\n" [
    "Steal Perm Test",
    "{2}{U}",
    "Sorcery",
    "Gain control of target permanent."
  ])

private def aPlainCreature : CardDef :=
  parseOracleCard! (String.intercalate "\n" [
    "Plain Bear",
    "{1}{G}",
    "Creature — Bear",
    "2/2"
  ])

private def aWhiteSoldier : CardDef :=
  parseOracleCard! (String.intercalate "\n" [
    "White Soldier",
    "{W}",
    "Creature — Soldier",
    "1/1"
  ])

private def aSelfSacCreature : CardDef :=
  parseOracleCard! (String.intercalate "\n" [
    "Self Sac Test",
    "{1}",
    "Artifact Creature — Construct",
    "1/1",
    "Sacrifice this creature: You gain 2 life."
  ])

private def aManaDork : CardDef :=
  parseOracleCard! (String.intercalate "\n" [
    "Mana Dork Test",
    "{G}",
    "Creature — Elf Druid",
    "1/1",
    "{T}: Add {G}."
  ])

private def aUntapCreature : CardDef :=
  parseOracleCard! (String.intercalate "\n" [
    "Untap Symbol Creature Test",
    "{1}{U}",
    "Creature — Merfolk",
    "1/3",
    "{Q}: You gain 1 life."
  ])

private def aOutlastCreature : CardDef :=
  parseOracleCard! (String.intercalate "\n" [
    "Outlast Creature Test",
    "{1}{W}",
    "Creature — Human Soldier",
    "2/2",
    "Outlast {W}"
  ])

private def aExhaustCreature : CardDef :=
  parseOracleCard! (String.intercalate "\n" [
    "Exhaust Creature Test",
    "{1}{R}",
    "Creature — Goblin",
    "2/2",
    "Exhaust — {1}: You gain 1 life."
  ])

private def aEquipArtifact : CardDef :=
  parseOracleCard! (String.intercalate "\n" [
    "Equip Artifact Test",
    "{1}",
    "Artifact — Equipment",
    "Equipped creature gets +1/+1.",
    "Equip {1}"
  ])

private def aCrewVehicle : CardDef :=
  parseOracleCard! (String.intercalate "\n" [
    "Crew Vehicle Test",
    "{2}",
    "Artifact — Vehicle",
    "3/3",
    "Crew 1"
  ])

private def aSaddleMount : CardDef :=
  parseOracleCard! (String.intercalate "\n" [
    "Saddle Mount Test",
    "{2}",
    "Creature — Horse Mount",
    "2/2",
    "Saddle 1"
  ])

private def aMorphCreature : CardDef :=
  parseOracleCard! (String.intercalate "\n" [
    "Morph Special Action Test",
    "{2}{U}",
    "Creature — Illusion",
    "2/2",
    "Morph {1}{U}"
  ])

private def aCyclingCard : CardDef :=
  parseOracleCard! (String.intercalate "\n" [
    "Cycling Hand Test",
    "{2}{W}",
    "Creature — Bird",
    "2/2",
    "Cycling {1}"
  ])

private def aGraveyardActCard : CardDef :=
  parseOracleCard! (String.intercalate "\n" [
    "Graveyard Ability Test",
    "{1}{B}",
    "Creature — Skeleton",
    "1/1",
    "{1}{B}: Return this card from your graveyard to the battlefield tapped."
  ])

private def aTransformDfc : CardDef :=
  let front := parseOracleCard! (String.intercalate "\n" [
    "Dfc Front Test",
    "{1}{U}",
    "Creature — Human Wizard",
    "1/2",
    "{1}: Transform this creature."
  ])
  let back := parseOracleCard! (String.intercalate "\n" [
    "Dfc Back Walker",
    "",
    "Legendary Planeswalker — Jace",
    "3",
    "+1: You gain 1 life."
  ])
  { front with otherFace := some back }

private def aExileReturnDfc : CardDef :=
  let front := parseOracleCard! (String.intercalate "\n" [
    "Exile Transform Front",
    "{1}{U}",
    "Creature — Human Wizard",
    "1/2",
    "{1}: Exile this creature, then return it to the battlefield transformed under its owner's control."
  ])
  let back := parseOracleCard! (String.intercalate "\n" [
    "Exile Transform Walker",
    "",
    "Legendary Planeswalker — Jace",
    "3",
    "+1: You gain 1 life."
  ])
  { front with otherFace := some back }

private def aTriggerManaAura : CardDef :=
  parseOracleCard! (String.intercalate "\n" [
    "Wild Growth",
    "{G}",
    "Enchantment — Aura",
    "Enchant land",
    "Whenever enchanted land is tapped for mana, its controller adds an additional {G}."
  ])

private def aMurder : CardDef :=
  parseOracleCard! (String.intercalate "\n" [
    "Murder",
    "{1}{B}{B}",
    "Instant",
    "Destroy target creature."
  ])

private def aEmblemMakerWalker : CardDef :=
  parseOracleCard! (String.intercalate "\n" [
    "Emblem Maker Walker",
    "{2}{W}",
    "Legendary Planeswalker — Karn",
    "4",
    "-2: You get an emblem with \"{0}: You gain 1 life.\""
  ])

private def aEnchantmentAct : CardDef :=
  parseOracleCard! (String.intercalate "\n" [
    "Activated Enchantment Test",
    "{1}{W}",
    "Enchantment",
    "{1}: You gain 1 life."
  ])

private def aCopyAbilitySpell : CardDef :=
  parseOracleCard! (String.intercalate "\n" [
    "Copy Ability Test",
    "{1}{U}",
    "Instant",
    "Copy target activated ability."
  ])

private def aTargetAbilityCreature : CardDef :=
  parseOracleCard! (String.intercalate "\n" [
    "Target Ability Creature",
    "{1}{B}",
    "Creature — Zombie",
    "2/2",
    "{1}: Target creature gets -1/-1 until end of turn."
  ])

private def aUnpayableActPerm : CardDef :=
  parseOracleCard! (String.intercalate "\n" [
    "Unpayable Cost Perm",
    "{1}",
    "Artifact",
    "{5}: You gain 1 life."
  ])

/-! ### 2. Guard Suite 1 — Parser, AST, `HasTextChange`, Negative Guards, & Round-Trips -/

#guard
  let cutShortOk :=
    actRoundtripOk aCutShort &&
    actRoundtripOk aCutShortBare &&
    aCutShort == aCutShortBare &&
    KeywordAbility.hasConvoke aCutShort.keywords &&
    match aCutShort.spellEffect with
    | some eff =>
      match eff.targets.slots[0]? with
      | some slot =>
        match slot.domain with
        | .object .battlefield (.any #[.all ps1, .all ps2]) =>
          ps1.contains (.hasType .planeswalker) &&
          ps1.contains (.history .activatedThisTurn) &&
          ps2.contains (.tapped true) &&
          ps2.contains (.hasType .creature)
        | _ => false
      | none => false
    | none => false
  let syntheticsOk :=
    [aDestroyPermActivated, aExileCreatureActivated, aDestroyUnactivatedArtifact,
     aDestroyAllActivatedPerms, aTapAllUnactivatedCreatures,
     aStaticL7IfActivated, aStaticL6IfNotActivated, aStaticL4IfActivated,
     aStaticL4FilterActivated, aLeaveTriggerIfActivated,
     aTargetFollowupIfActivated, aTargetFollowupIfNotActivated,
     aActivateOnlyIfActivated, aActivateOnlyIfNotActivated].all actRoundtripOk
  -- Layer-3 HasTextChange invariance on ObjectHistoryPred.activatedThisTurn
  let tcColor : Array TextChange := #[.replaceColorWord .white .black]
  let tcType : Array TextChange := #[.replaceCreatureType (CardSubtype.ofName "Elf") (CardSubtype.ofName "Goblin")]
  let textChangeOk :=
    HasTextChange.applyTextChanges tcColor (ObjectPred.history .activatedThisTurn) == .history .activatedThisTurn &&
    HasTextChange.applyTextChanges tcType (ObjectPred.history .activatedThisTurn) == .history .activatedThisTurn &&
    HasTextChange.applyTextChanges tcColor (ObjectPred.not (.history .activatedThisTurn)) == .not (.history .activatedThisTurn)
  -- Negative parse guards: other cards mentioning "activated this turn" must NOT parse .history .activatedThisTurn
  let negGuardsOk :=
    aGuardDeadlockTrap.modellingError?.isNone &&
    aGuardCantBeActivated.modellingError?.isNone &&
    aGuardDragonWhelp.modellingError?.isNone &&
    ![aGuardDeadlockTrap, aGuardCantBeActivated, aGuardDragonWhelp].any fun c =>
      (c.spellEffect.toList.any fun eff =>
        eff.targets.slots.any fun sl =>
          match sl.domain with
          | .object _ pred => actHasHistoryActivated pred
          | _ => false)
  cutShortOk && syntheticsOk && textChangeOk && negGuardsOk

/-! ### 3. Guard Suite 2 — *Cut Short* & Official Gatherer Rulings (2023-04-14) -/

#guard
  -- (a) Unactivated planeswalker & untapped creature rejected; tapped creature destroyed via Convoke,
  --     and tapping creatures for Convoke does NOT mark those creatures as activated this turn!
  let g0 := withMana actMain ⟨0⟩ .white 1
  let (g0, pwId) := actAddPerm g0 aTestPlaneswalker ⟨1⟩ ⟨1⟩ (counters := #[(.loyalty, 4)])
  let (g0, untappedCre) := actAddPerm g0 aPlainCreature ⟨1⟩ ⟨1⟩ (tapped := false)
  let (g0, tappedCre) := actAddPerm g0 aPlainCreature ⟨1⟩ ⟨1⟩ (tapped := true)
  let (g0, convCre1) := actAddPerm g0 aWhiteSoldier ⟨0⟩ ⟨0⟩
  let (g0, convCre2) := actAddPerm g0 aWhiteSoldier ⟨0⟩ ⟨0⟩
  let g0 := addToHand g0 aCutShort ⟨0⟩
  let rejectUnactivatedPw := !actCanTargetWith g0 ⟨0⟩ "Cut Short" (.permanent pwId)
  let rejectUntappedCre := !actCanTargetWith g0 ⟨0⟩ "Cut Short" (.permanent untappedCre)
  let allowTappedCre := actCanTargetWith g0 ⟨0⟩ "Cut Short" (.permanent tappedCre)
  -- Cast Cut Short ({2}{W}) using {W} from pool + Convoke tapping convCre1 & convCre2!
  let csId := (handCardNamed g0 ⟨0⟩ "Cut Short").id
  let gConv1 := mustApply (mustApply g0 ⟨0⟩ (.cast csId)) ⟨0⟩ (.target (.permanent tappedCre))
  let gConv2 := mustApply gConv1 ⟨0⟩ (.choosePermanents #[convCre1, convCre2])
  let gConv3 := actPassAll (mustApply gConv2 ⟨0⟩ .pay)
  let convokeCutShortOk :=
    !gConv3.battlefield.any (·.id == tappedCre) &&
    (gConv3.object! convCre1).status.tapped &&
    (gConv3.object! convCre2).status.tapped &&
    !gConv3.wasActivatedThisTurn convCre1 &&
    !gConv3.wasActivatedThisTurn convCre2
  -- (b) Planeswalker loyalty abilities (+1, 0, -2, -X) + in-response while ability is still on stack
  let gLBase := actEveryColor actMain ⟨0⟩ 6
  -- +1 (index 0) and cast Cut Short IN RESPONSE while +1 is still on stack!
  let (gLP0, pwPlus) := actAddPerm gLBase aTestPlaneswalker ⟨0⟩ ⟨0⟩ (counters := #[(.loyalty, 4)])
  let gLP0 := addToHand gLP0 aCutShort ⟨0⟩
  let gLPlusStack := actPayIfNeeded (mustApply gLP0 ⟨0⟩ (.activate pwPlus 0)) ⟨0⟩
  let stillOnStackOk :=
    !gLPlusStack.stack.isEmpty &&
    gLPlusStack.wasActivatedThisTurn pwPlus &&
    actCanTargetWith gLPlusStack ⟨0⟩ "Cut Short" (.permanent pwPlus)
  let gLPlusKill := actCastOneTarget gLPlusStack ⟨0⟩ "Cut Short" (.permanent pwPlus)
  let killedInResponseOk := !gLPlusKill.battlefield.any (·.id == pwPlus)
  -- 0 (index 1) and let it resolve
  let (gLZ0, pwZero) := actAddPerm gLBase aTestPlaneswalker ⟨0⟩ ⟨0⟩ (counters := #[(.loyalty, 4)])
  let gLZero0 := actPayIfNeeded (mustApply gLZ0 ⟨0⟩ (.activate pwZero 1)) ⟨0⟩
  let gLZero1 :=
    match gLZero0.pending with
    | .scry p _ _ => actPassAll (mustApply gLZero0 p (.scry #[] #[]))
    | _ =>
      let gTmp := actPassAll gLZero0
      match gTmp.pending with
      | .scry p n _ => actPassAll (mustApply gTmp p (.scry (gTmp.scryLookedIds p n) #[]))
      | _ => gTmp
  let zeroLoyaltyOk := gLZero1.wasActivatedThisTurn pwZero
  -- -2 (index 2) targeting dummyCre, then Stifle it -> STILL activated this turn!
  let (gLM0, pwMinus) := actAddPerm gLBase aTestPlaneswalker ⟨0⟩ ⟨0⟩ (counters := #[(.loyalty, 4)])
  let (gLM0, dummyCre) := actAddPerm gLM0 aPlainCreature ⟨1⟩ ⟨1⟩
  let gLM0 := addToHand gLM0 aCutShort ⟨0⟩
  let gLMinus0 := addToHand gLM0 aStifle ⟨0⟩
  let gLMinus1 := actPayIfNeeded (mustApply (mustApply gLMinus0 ⟨0⟩ (.activate pwMinus 2)) ⟨0⟩ (.target (.permanent dummyCre))) ⟨0⟩
  let minusStackId := gLMinus1.stack.back!.objectId
  let gLMinusCountered := actCastOneTarget gLMinus1 ⟨0⟩ "Stifle" (.card minusStackId)
  let counteredStillActivatedOk :=
    gLMinusCountered.stack.isEmpty &&
    gLMinusCountered.wasActivatedThisTurn pwMinus &&
    actCanTargetWith gLMinusCountered ⟨0⟩ "Cut Short" (.permanent pwMinus)
  -- -2 targeting dummyCre, then Murder dummyCre so -2 fizzles -> STILL activated this turn!
  let gLFiz0 := addToHand gLM0 aMurder ⟨0⟩
  let gLFiz1 := actPayIfNeeded (mustApply (mustApply gLFiz0 ⟨0⟩ (.activate pwMinus 2)) ⟨0⟩ (.target (.permanent dummyCre))) ⟨0⟩
  let gLFiz2 := actCastOneTarget gLFiz1 ⟨0⟩ "Murder" (.permanent dummyCre)
  let fizzledStillActivatedOk :=
    gLFiz2.stack.isEmpty &&
    gLFiz2.wasActivatedThisTurn pwMinus &&
    actCanTargetWith gLFiz2 ⟨0⟩ "Cut Short" (.permanent pwMinus)
  -- -X (index 3) with X = 1
  let (gLX0, pwX) := actAddPerm gLBase aTestPlaneswalker ⟨0⟩ ⟨0⟩ (counters := #[(.loyalty, 4)])
  let gLX1 := actPassAll (actPayIfNeeded (mustApply (mustApply gLX0 ⟨0⟩ (.activate pwX 3)) ⟨0⟩ (.chooseX 1)) ⟨0⟩)
  let xLoyaltyOk := gLX1.wasActivatedThisTurn pwX
  -- (c) Non-loyalty activated ability AND activated mana ability on a planeswalker (Gatherer 2023-04-14)
  let gNL0 := actEveryColor actMain ⟨0⟩ 6
  let (gNL0, pwReg) := actAddPerm gNL0 aWalkerWithNonLoyalty ⟨0⟩ ⟨0⟩ (counters := #[(.loyalty, 3)])
  let (gNL0, pwOther) := actAddPerm gNL0 aTestPlaneswalker ⟨0⟩ ⟨0⟩ (counters := #[(.loyalty, 4)])
  let gNL0 := addToHand gNL0 aCutShort ⟨0⟩
  let gNL1 := actPassAll (actPayIfNeeded (mustApply gNL0 ⟨0⟩ (.activate pwReg 1)) ⟨0⟩)
  let nonLoyaltyActOk :=
    gNL1.wasActivatedThisTurn pwReg &&
    actCanTargetWith gNL1 ⟨0⟩ "Cut Short" (.permanent pwReg) &&
    !gNL1.wasActivatedThisTurn pwOther
  let (gNLM0, pwMana) := actAddPerm (addToHand (actEveryColor actMain ⟨0⟩ 6) aCutShort ⟨0⟩)
    aWalkerWithNonLoyalty ⟨0⟩ ⟨0⟩ (counters := #[(.loyalty, 3)])
  let gNLM1 := mustApply gNLM0 ⟨0⟩ (.tapForMana pwMana (.colored .green))
  let manaAbilityOnPwOk :=
    gNLM1.wasActivatedThisTurn pwMana &&
    actCanTargetWith gNLM1 ⟨0⟩ "Cut Short" (.permanent pwMana)
  -- (d) Losing all abilities in Layer 6 after activation -> STILL activated this turn! (CR 700.10 & Gatherer 2023-04-14)
  let gStrip0 := addToHand gLP0 aStripAbilities ⟨0⟩
  let gStrip1 := actPassAll (actPayIfNeeded (mustApply gStrip0 ⟨0⟩ (.activate pwPlus 0)) ⟨0⟩)
  let gStrip2 := actCastOneTarget gStrip1 ⟨0⟩ "Strip Abilities Test" (.permanent pwPlus)
  let lostAbilitiesStillActOk :=
    (gStrip2.activatedAbilitiesOf (gStrip2.object! pwPlus)).isEmpty &&
    gStrip2.wasActivatedThisTurn pwPlus &&
    actCanTargetWith gStrip2 ⟨0⟩ "Cut Short" (.permanent pwPlus) &&
    !(actCastOneTarget gStrip2 ⟨0⟩ "Cut Short" (.permanent pwPlus)).battlefield.any (·.id == pwPlus)
  -- (e) Emblems are separate (CR 114.5 & Gatherer 2023-04-14): a planeswalker creates an emblem
  --     with an activated ability on Turn T; on P0's next turn (Turn T+2), activating the emblem's
  --     ability resolves in the command zone and does NOT mark the planeswalker (or emblem) activated!
  let gEmb0 := actEveryColor actMain ⟨0⟩ 6
  let (gEmb0, embPw) := actAddPerm gEmb0 aEmblemMakerWalker ⟨0⟩ ⟨0⟩ (counters := #[(.loyalty, 4)])
  let gEmb1 := actPassAll (actPayIfNeeded (mustApply gEmb0 ⟨0⟩ (.activate embPw 0)) ⟨0⟩)
  let embObj := ((gEmb1.zoneObjects .command).find? (fun o => o.owner == ⟨0⟩ && o.printed.types.isEmpty)).get!
  let gEmbNext := addToHand (actEveryColor (actAdvanceToNextTurnMain (actAdvanceToNextTurnMain gEmb1)) ⟨0⟩ 6) aCutShort ⟨0⟩
  let embLifePre := (gEmbNext.player ⟨0⟩).life
  let gEmb2 := actPassAll (actPayIfNeeded (mustApply gEmbNext ⟨0⟩ (.activate embObj.id 0)) ⟨0⟩)
  let emblemSeparateOk :=
    (gEmb2.player ⟨0⟩).life == embLifePre + 1 &&
    !gEmb2.wasActivatedThisTurn embPw &&
    !gEmb2.wasActivatedThisTurn embObj.id &&
    !EvalExpr.evalObjectPred gEmb2 { controller := ⟨0⟩ } (.live (gEmb2.object! embObj.id)) (.history .activatedThisTurn) &&
    !actCanTargetWith gEmb2 ⟨0⟩ "Cut Short" (.permanent embPw)
  rejectUnactivatedPw && rejectUntappedCre && allowTappedCre && convokeCutShortOk &&
  stillOnStackOk && killedInResponseOk && zeroLoyaltyOk &&
  counteredStillActivatedOk && fizzledStillActivatedOk && xLoyaltyOk &&
  nonLoyaltyActOk && manaAbilityOnPwOk && lostAbilitiesStillActOk && emblemSeparateOk

/-! ### 4. Guard Suite 3 — All Activation Sources vs. Non-Activation Exclusions -/

#guard
  let g0 := actEveryColor actMain ⟨0⟩ 12
  let (g0, dorkId) := actAddPerm g0 aManaDork ⟨0⟩ ⟨0⟩
  let (g0, forestId) := actAddPerm g0 forest ⟨0⟩ ⟨0⟩
  let (g0, untapId) := actAddPerm g0 aUntapCreature ⟨0⟩ ⟨0⟩ (tapped := true)
  let (g0, outlastId) := actAddPerm g0 aOutlastCreature ⟨0⟩ ⟨0⟩
  let (g0, exhaustId) := actAddPerm g0 aExhaustCreature ⟨0⟩ ⟨0⟩
  let (g0, equipId) := actAddPerm g0 aEquipArtifact ⟨0⟩ ⟨0⟩
  let (g0, bearId) := actAddPerm g0 aPlainCreature ⟨0⟩ ⟨0⟩
  let (g0, vehId) := actAddPerm g0 aCrewVehicle ⟨0⟩ ⟨0⟩
  let (g0, mountId) := actAddPerm g0 aSaddleMount ⟨0⟩ ⟨0⟩
  let (g0, enchId) := actAddPerm g0 aEnchantmentAct ⟨0⟩ ⟨0⟩
  let (g0, crewHelper) := actAddPerm g0 aPlainCreature ⟨0⟩ ⟨0⟩
  let (g0, saddleHelper) := actAddPerm g0 aPlainCreature ⟨0⟩ ⟨0⟩
  -- Activate each permanent type/keyword!
  let g1 := mustApply g0 ⟨0⟩ (.tapForMana dorkId (.colored .green))
  let g1 := mustApply g1 ⟨0⟩ (.tapForMana forestId (.colored .green))
  let g1 := actPassAll (actPayIfNeeded (mustApply g1 ⟨0⟩ (.activate untapId 0)) ⟨0⟩)
  let g1 := actPassAll (actPayIfNeeded (mustApply g1 ⟨0⟩ (.activate outlastId 0)) ⟨0⟩)
  let g1 := actPassAll (actPayIfNeeded (mustApply g1 ⟨0⟩ (.activate exhaustId 0)) ⟨0⟩)
  let g1 := actPassAll (actPayIfNeeded (mustApply (mustApply g1 ⟨0⟩ (.activate equipId 0)) ⟨0⟩ (.target (.permanent bearId))) ⟨0⟩)
  let g1 := actPassAll (mustApply (mustApply g1 ⟨0⟩ (.activate vehId 0)) ⟨0⟩ (.choosePermanents #[crewHelper]))
  let g1 := actPassAll (mustApply (mustApply g1 ⟨0⟩ (.activate mountId 0)) ⟨0⟩ (.choosePermanents #[saddleHelper]))
  let g1 := actPassAll (actPayIfNeeded (mustApply g1 ⟨0⟩ (.activate enchId 0)) ⟨0⟩)
  let allSourcesOk :=
    g1.wasActivatedThisTurn dorkId &&
    g1.wasActivatedThisTurn forestId &&
    g1.wasActivatedThisTurn untapId &&
    g1.wasActivatedThisTurn outlastId &&
    g1.wasActivatedThisTurn exhaustId &&
    g1.wasActivatedThisTurn equipId &&
    g1.wasActivatedThisTurn vehId &&
    g1.wasActivatedThisTurn mountId &&
    g1.wasActivatedThisTurn enchId &&
    -- Helper creatures tapped to pay Crew/Saddle costs were NOT themselves activated!
    !g1.wasActivatedThisTurn bearId &&
    !g1.wasActivatedThisTurn crewHelper &&
    !g1.wasActivatedThisTurn saddleHelper
  -- Non-activation exclusions:
  -- (a) Static ability & triggered ability (upkeep trigger) on a planeswalker do NOT count!
  let gTrig0 := actEveryColor actMain ⟨0⟩ 6
  let (gTrig0, passPw) := actAddPerm gTrig0 aWalkerWithStaticAndTrigger ⟨0⟩ ⟨0⟩ (counters := #[(.loyalty, 4)])
  let gTrigNext := actAdvanceToNextTurnMain (actAdvanceToNextTurnMain gTrig0) -- P0's next upkeep ran & triggered!
  let staticAndTriggerExclOk := !gTrigNext.wasActivatedThisTurn passPw
  -- (b) Triggered mana ability (Wild Growth) does NOT mark Wild Growth as activated!
  let gWg0 := actEveryColor actMain ⟨0⟩ 6
  let (gWg0, wgLand) := actAddPerm gWg0 forest ⟨0⟩ ⟨0⟩
  let gWg0 := addAttachedAura gWg0 aTriggerManaAura (gWg0.object! wgLand) ⟨0⟩ ⟨0⟩
  let wgAuraId := (namedPermanent gWg0 "Wild Growth").id
  let gWg1 := mustApply gWg0 ⟨0⟩ (.tapForMana wgLand (.colored .green))
  let trigManaExclOk :=
    gWg1.wasActivatedThisTurn wgLand &&
    !gWg1.wasActivatedThisTurn wgAuraId
  -- (c) Playing a land (CR 116.2a / 305.1) does NOT mark the land as activated!
  let gLand0 := addToHand actMain forest ⟨0⟩
  let gLand1 := mustApply gLand0 ⟨0⟩ (.playLand (handCardNamed gLand0 ⟨0⟩ "Forest").id)
  let playedLandId := (namedPermanent gLand1 "Forest").id
  let playLandExclOk := !gLand1.wasActivatedThisTurn playedLandId
  -- (d) Turning a face-down Morph creature face up (CR 116.2b / 702.37e) does NOT count!
  let gMo0 := addToHand (actEveryColor actMain ⟨0⟩ 10) aMorphCreature ⟨0⟩
  let mCid := (handCardNamed gMo0 ⟨0⟩ "Morph Special Action Test").id
  let gMoBf := actPassAll (mustApply (mustApply (mustApply gMo0 ⟨0⟩ (.cast mCid)) ⟨0⟩ (.announceAlternativeCast true)) ⟨0⟩ .pay)
  let mPermId := ((gMoBf.permanentsOf ⟨0⟩).find? (·.status.faceDown)).get!.id
  let gMoUp := actPassAll (mustApply (mustApply gMoBf ⟨0⟩ (.activate mPermId 0)) ⟨0⟩ .pay)
  let morphExclOk :=
    !(gMoUp.object! mPermId).status.faceDown &&
    !gMoUp.wasActivatedThisTurn mPermId
  -- (e) Copying an activated ability on the stack (CR 707.10) does NOT activate any other permanent!
  let gCop0 := actEveryColor actMain ⟨0⟩ 10
  let (gCop0, copSrc) := actAddPerm gCop0 aTargetAbilityCreature ⟨0⟩ ⟨0⟩
  let (gCop0, copOther) := actAddPerm gCop0 aTargetAbilityCreature ⟨0⟩ ⟨0⟩
  let gCop0 := addToHand gCop0 aCopyAbilitySpell ⟨0⟩
  let gCop1 := actPayIfNeeded (mustApply (mustApply gCop0 ⟨0⟩ (.activate copSrc 0)) ⟨0⟩ (.target (.permanent copOther))) ⟨0⟩
  let abStackId := gCop1.stack.back!.objectId
  let gCop2 := actCastOneTarget gCop1 ⟨0⟩ "Copy Ability Test" (.card abStackId)
  let copyExclOk :=
    gCop2.wasActivatedThisTurn copSrc &&
    !gCop2.wasActivatedThisTurn copOther
  -- (f) CR 734.1 reversed activation proposal (unpayable {5} cost) does NOT count!
  let gRev0 := actMain -- 0 mana in pool
  let (gRev0, unpayId) := actAddPerm gRev0 aUnpayableActPerm ⟨0⟩ ⟨0⟩
  let gRev1 :=
    match gRev0.apply ⟨0⟩ (.activate unpayId 0) with
    | .ok gP =>
      match gP.apply ⟨0⟩ .pay with
      | .ok gDone => gDone
      | .error _ => gP
    | .error _ => gRev0
  let reversedExclOk := !gRev1.wasActivatedThisTurn unpayId
  -- (g) Non-battlefield activations (Cycling from hand; graveyard ability countered by Stifle
  --     so the card stays in graveyard with the SAME ObjectId) do NOT count!
  let gNb0 := actEveryColor actMain ⟨0⟩ 10
  let gNb0 := addToHand gNb0 aCyclingCard ⟨0⟩
  let cycId := (handCardNamed gNb0 ⟨0⟩ "Cycling Hand Test").id
  let gNb1 := actPassAll (actPayIfNeeded (mustApply gNb0 ⟨0⟩ (.activate cycId 0)) ⟨0⟩)
  let cycGyId := (namedGraveyardCard gNb1 ⟨0⟩ "Cycling Hand Test").id
  let gNb2 := addToGraveyard (addToHand gNb1 aStifle ⟨0⟩) aGraveyardActCard ⟨0⟩
  let gyCardId := (namedGraveyardCard gNb2 ⟨0⟩ "Graveyard Ability Test").id
  let gNb3 := actPayIfNeeded (mustApply gNb2 ⟨0⟩ (.activate gyCardId 0)) ⟨0⟩
  let gyStackId := gNb3.stack.back!.objectId
  let gNb4 := actCastOneTarget gNb3 ⟨0⟩ "Stifle" (.card gyStackId)
  let nonBfExclOk :=
    !gNb1.wasActivatedThisTurn cycId &&
    !gNb1.wasActivatedThisTurn cycGyId &&
    (gNb4.findObject? gyCardId).any (·.zone == .graveyard ⟨0⟩) &&
    !gNb4.wasActivatedThisTurn gyCardId &&
    !EvalExpr.evalObjectPred gNb4 { controller := ⟨0⟩ } (.live (gNb4.object! gyCardId)) (.history .activatedThisTurn)
  -- (h) Unlocking a Room door (CR 116.2m / 709.5e) is a special action, NOT activating an ability!
  let gRm0 := withBlueMana (addToHand actMain bottomlessPoolLockerRoom ⟨0⟩) ⟨0⟩ 6
  let rmCardId := (handCardNamed gRm0 ⟨0⟩ "Bottomless Pool").id
  let gRm1 := actPassAll (mustApply (mustApply gRm0 ⟨0⟩ (.cast rmCardId)) ⟨0⟩ .pay)
  let gRm2 := Idle.settle (match gRm1.pending with
    | .chooseTargets p => mustApply gRm1 p .decline
    | _ => gRm1) 40
  let rmBfId := (namedPermanent gRm2 "Bottomless Pool").id
  let gRm3 := Idle.settle (mustApply (mustApply gRm2 ⟨0⟩ (.unlockDoor rmBfId true)) ⟨0⟩ .pay) 40
  let roomUnlockExclOk :=
    (gRm3.object! rmBfId).status.rightDoorUnlocked &&
    !gRm3.wasActivatedThisTurn rmBfId
  allSourcesOk && staticAndTriggerExclOk && trigManaExclOk &&
  playLandExclOk && morphExclOk && copyExclOk && reversedExclOk && nonBfExclOk && roomUnlockExclOk

/-! ### 5. Guard Suite 4 — Turn Reset, Identity (Blink/Transform/Phasing), Type Change,
    LKI, Layer 4/6/7 Statics, 3-Player Departed Activator (CR 700.10 / 800.4a), & Replay -/

#guard
  -- 4a. Turn-boundary reset: activated on turn T, NOT activated on turn T + 1!
  let gT0 := actEveryColor actMain ⟨0⟩ 6
  let (gT0, tPw) := actAddPerm gT0 aTestPlaneswalker ⟨0⟩ ⟨0⟩ (counters := #[(.loyalty, 4)])
  let gT1 := actPassAll (actPayIfNeeded (mustApply gT0 ⟨0⟩ (.activate tPw 0)) ⟨0⟩)
  let gT2 := actAdvanceToNextTurnMain gT1
  gT1.wasActivatedThisTurn tPw &&
    gT2.turnNumber > gT1.turnNumber &&
    !gT2.wasActivatedThisTurn tPw

#guard
  -- 4b. CR 400.7 blink/flicker resets identity; in-place transform preserves identity;
  --     exile-and-return transform resets identity!
  let gId0 := actEveryColor actMain ⟨0⟩ 10
  let (gId0, blkPw) := actAddPerm gId0 aTestPlaneswalker ⟨0⟩ ⟨0⟩ (counters := #[(.loyalty, 4)])
  let (gId0, inPlaceDfc) := actAddPerm gId0 aTransformDfc ⟨0⟩ ⟨0⟩ (counters := #[(.loyalty, 3)])
  let (gId0, exRetDfc) := actAddPerm gId0 aExileReturnDfc ⟨0⟩ ⟨0⟩
  let gId0 := addToHand (addToHand gId0 aBlinkPerm ⟨0⟩) aCutShort ⟨0⟩
  let gId1 := actPassAll (actPayIfNeeded (mustApply gId0 ⟨0⟩ (.activate blkPw 0)) ⟨0⟩)
  let gId2 := actCastOneTarget gId1 ⟨0⟩ "Blink Perm Test" (.permanent blkPw)
  let newBlkPw := (namedPermanent gId2 "Test Walker").id
  let blinkResetOk :=
    newBlkPw != blkPw &&
    !gId2.wasActivatedThisTurn newBlkPw &&
    !actCanTargetWith gId2 ⟨0⟩ "Cut Short" (.permanent newBlkPw)
  -- In-place transform: creature activates its transform ability -> transforms in place into a
  -- planeswalker with the SAME ObjectId -> IS activated this turn and legal for Cut Short!
  let gId3 := actPassAll (actPayIfNeeded (mustApply gId2 ⟨0⟩ (.activate inPlaceDfc 0)) ⟨0⟩)
  let inPlaceTransformOk :=
    gId3.isPlaneswalker (gId3.object! inPlaceDfc) &&
    gId3.wasActivatedThisTurn inPlaceDfc &&
    actCanTargetWith gId3 ⟨0⟩ "Cut Short" (.permanent inPlaceDfc)
  -- Exile-and-return transform: creature activates its exile-transform ability -> returns as a
  -- NEW planeswalker object (CR 400.7) -> NOT activated this turn, NOT legal for Cut Short!
  let gId4 := actPassAll (actPayIfNeeded (mustApply gId3 ⟨0⟩ (.activate exRetDfc 0)) ⟨0⟩)
  let newExRetPw := (namedPermanent gId4 "Exile Transform Walker").id
  let exileReturnTransformOk :=
    newExRetPw != exRetDfc &&
    gId4.isPlaneswalker (gId4.object! newExRetPw) &&
    !gId4.wasActivatedThisTurn newExRetPw &&
    !actCanTargetWith gId4 ⟨0⟩ "Cut Short" (.permanent newExRetPw)
  blinkResetOk && inPlaceTransformOk && exileReturnTransformOk

#guard
  -- 4c. Type change after activation & Phasing (CR 702.26b,d)
  let gTc0 := actEveryColor actMain ⟨0⟩ 10
  let (gTc0, tcCre) := actAddPerm gTc0 aManaDork ⟨0⟩ ⟨0⟩ (counters := #[(.loyalty, 3)])
  let gTc0 := addToHand (addToHand gTc0 aMakePlaneswalker ⟨0⟩) aCutShort ⟨0⟩
  let gTc1 := mustApply gTc0 ⟨0⟩ (.tapForMana tcCre (.colored .green))
  let gTc2 := actCastOneTarget gTc1 ⟨0⟩ "Make Planeswalker Test" (.permanent tcCre)
  let typeChangeAfterActOk :=
    gTc2.isPlaneswalker (gTc2.object! tcCre) &&
    gTc2.wasActivatedThisTurn tcCre &&
    actCanTargetWith gTc2 ⟨0⟩ "Cut Short" (.permanent tcCre)
  let gPh0 := actEveryColor actMain ⟨0⟩ 10
  let (gPh0, phPw) := actAddPerm gPh0 aTestPlaneswalker ⟨0⟩ ⟨0⟩ (counters := #[(.loyalty, 4)])
  let gPh0 := addToHand (addToHand gPh0 aPhaseOutPerm ⟨0⟩) aCutShort ⟨0⟩
  let gPh1 := actPassAll (actPayIfNeeded (mustApply gPh0 ⟨0⟩ (.activate phPw 0)) ⟨0⟩)
  let gPh2 := actCastOneTarget gPh1 ⟨0⟩ "Phase Out Test" (.permanent phPw)
  let phasedOutUntargetable :=
    (gPh2.object! phPw).status.phasedOut &&
    !actCanTargetWith gPh2 ⟨0⟩ "Cut Short" (.permanent phPw)
  let gPh3 := gPh2.phaseIn (gPh2.object! phPw)
  let phasedBackInStillAct :=
    !(gPh3.object! phPw).status.phasedOut &&
    gPh3.wasActivatedThisTurn phPw &&
    actCanTargetWith gPh3 ⟨0⟩ "Cut Short" (.permanent phPw)
  typeChangeAfterActOk && phasedOutUntargetable && phasedBackInStillAct

#guard
  -- 4d. LKI trigger evaluation on a permanent that leaves the battlefield after activating,
  --     vs. unactivated permanent leaving, vs. CR 601.2h–i / 603.4 self-sacrifice cost timing!
  let gLki0 := actEveryColor actMain ⟨0⟩ 10
  let (gLki0, _) := actAddPerm gLki0 aLeaveTriggerIfActivated ⟨0⟩ ⟨0⟩
  let (gLki0, actCre) := actAddPerm gLki0 aStaticL7IfActivated ⟨0⟩ ⟨0⟩
  let (gLki0, sacId) := actAddPerm gLki0 aSelfSacCreature ⟨0⟩ ⟨0⟩
  let (gLki0, unactBear) := actAddPerm gLki0 aPlainCreature ⟨0⟩ ⟨0⟩
  -- (i) Permanent activated this turn, THEN destroyed -> intervening-if LKI LTB trigger DOES draw!
  let gLki1 := actPassAll (actPayIfNeeded (mustApply gLki0 ⟨0⟩ (.activate actCre 0)) ⟨0⟩)
  let gLki1 := addToHand gLki1 aMurder ⟨0⟩
  let handPreActKill := (gLki1.player ⟨0⟩).hand.size
  let gLki2 := actCastOneTarget gLki1 ⟨0⟩ "Murder" (.permanent actCre)
  let actLeaveLkiDrewOk := (gLki2.player ⟨0⟩).hand.size == handPreActKill -- -1 Murder +1 draw
  -- (ii) Unactivated permanent sacrifices itself in CR 601.2h to pay its OWN activation cost:
  --      at sacrifice time (601.2h) the ability has not yet become activated (601.2i), so the
  --      CR 603.4 intervening-if trigger does NOT fire; after 601.2i completes, `wasActivatedThisTurn sacId` IS true!
  let handBeforeSac := (gLki2.player ⟨0⟩).hand.size
  let gLki3 := actPassAll (actPayIfNeeded (mustApply gLki2 ⟨0⟩ (.activate sacId 0)) ⟨0⟩)
  let selfSacTimingOk :=
    (gLki3.player ⟨0⟩).hand.size == handBeforeSac &&
    gLki3.wasActivatedThisTurn sacId
  -- (iii) Killing an unactivated permanent does NOT trigger "if it was activated this turn"!
  let gLki4 := addToHand gLki3 aMurder ⟨0⟩
  let handPreUnactKill := (gLki4.player ⟨0⟩).hand.size
  let gLki5 := actCastOneTarget gLki4 ⟨0⟩ "Murder" (.permanent unactBear)
  let unactLeaveNoDrawOk := (gLki5.player ⟨0⟩).hand.size == handPreUnactKill - 1
  actLeaveLkiDrewOk && selfSacTimingOk && unactLeaveNoDrawOk

#guard
  -- 4e. Layer 4, Layer 6, Layer 7 static abilities, continuous filter, activation restrictions,
  --     follow-up condition, plural spell execution, & replay determinism!
  let gSt0 := actEveryColor actMain ⟨0⟩ 12
  let (gSt0, stL7) := actAddPerm gSt0 aStaticL7IfActivated ⟨0⟩ ⟨0⟩
  let (gSt0, stL6) := actAddPerm gSt0 aStaticL6IfNotActivated ⟨0⟩ ⟨0⟩
  let (gSt0, stL4) := actAddPerm gSt0 aStaticL4IfActivated ⟨0⟩ ⟨0⟩
  let (gSt0, _) := actAddPerm gSt0 aStaticL4FilterActivated ⟨0⟩ ⟨0⟩
  let (gSt0, stActReq) := actAddPerm gSt0 aActivateOnlyIfActivated ⟨0⟩ ⟨0⟩
  let (gSt0, stUnactReq) := actAddPerm gSt0 aActivateOnlyIfNotActivated ⟨0⟩ ⟨0⟩
  let beastSub := CardSubtype.ofName "Beast"
  let staticsBeforeOk :=
    gSt0.power (gSt0.object! stL7) == 2 &&
    gSt0.hasHexproof (gSt0.object! stL6) &&
    !gSt0.isArtifact (gSt0.object! stL4) &&
    !gSt0.hasSubtype (gSt0.object! stL7) beastSub &&
    !(gSt0.apply ⟨0⟩ (.activate stActReq 1)).isOk &&
    (gSt0.apply ⟨0⟩ (.activate stUnactReq 1)).isOk
  let gSt1 := actPassAll (actPayIfNeeded (mustApply gSt0 ⟨0⟩ (.activate stL7 0)) ⟨0⟩)
  let gSt1 := actPassAll (actPayIfNeeded (mustApply gSt1 ⟨0⟩ (.activate stL6 0)) ⟨0⟩)
  let gSt1 := actPassAll (actPayIfNeeded (mustApply gSt1 ⟨0⟩ (.activate stL4 0)) ⟨0⟩)
  let gSt1 := actPassAll (actPayIfNeeded (mustApply gSt1 ⟨0⟩ (.activate stActReq 0)) ⟨0⟩)
  let gSt1 := actPassAll (actPayIfNeeded (mustApply gSt1 ⟨0⟩ (.activate stUnactReq 0)) ⟨0⟩)
  let staticsAfterOk :=
    gSt1.power (gSt1.object! stL7) == 4 &&
    !gSt1.hasHexproof (gSt1.object! stL6) &&
    gSt1.isArtifact (gSt1.object! stL4) &&
    gSt1.hasSubtype (gSt1.object! stL7) beastSub &&
    (gSt1.apply ⟨0⟩ (.activate stActReq 1)).isOk &&
    !(gSt1.apply ⟨0⟩ (.activate stUnactReq 1)).isOk
  let gFol0 := addToHand (addToHand gSt1 aTargetFollowupIfActivated ⟨0⟩) aDestroyAllActivatedPerms ⟨0⟩
  let folHandPre := (gFol0.player ⟨0⟩).hand.size
  let gFol1 := actCastOneTarget gFol0 ⟨0⟩ "Target Followup Activated Test" (.permanent stL7)
  let folDrewOk := (gFol1.player ⟨0⟩).hand.size == folHandPre -- -1 cast +1 draw
  let (gFol1, unactSurvivor) := actAddPerm gFol1 aPlainCreature ⟨1⟩ ⟨1⟩
  let gFol2 := actPassAll (actPayIfNeeded (mustApply gFol1 ⟨0⟩ (.cast (handCardNamed gFol1 ⟨0⟩ "Destroy All Activated Perms Test").id)) ⟨0⟩)
  let destroyAllActivatedOk :=
    !gFol2.battlefield.any (·.id == stL7) &&
    !gFol2.battlefield.any (·.id == stL4) &&
    gFol2.battlefield.any (·.id == unactSurvivor)
  let replayStaticsOk :=
    gSt0.replayEvents (gSt1.events.extract gSt0.events.size gSt1.events.size) == gSt1
  staticsBeforeOk && staticsAfterOk && folDrewOk && destroyAllActivatedOk && replayStaticsOk

#guard
  -- 4f. 3-player FFA: CR 700.10 departed activating player (CR 800.4a) & replay determinism!
  let g3p0 := skipTo miniThreePlayer .precombatMain 40
  let pAct := g3p0.activePlayer
  let oppA := (g3p0.livingOpponents pAct)[0]!.id
  let oppB := (g3p0.livingOpponents pAct)[1]!.id
  let g3p0 := actEveryColor (actEveryColor g3p0 pAct 8) oppB 8
  let (g3p0, stolenPw) := actAddPerm g3p0 aTestPlaneswalker oppA oppA (counters := #[(.loyalty, 4)])
  let g3p0 := addToHand (addToHand g3p0 aStealPerm pAct) aCutShort oppB
  let g3p1 := actCastOneTarget g3p0 pAct "Steal Perm Test" (.permanent stolenPw)
  -- pAct now controls oppA's planeswalker and activates its +1 ability (putting it on stack)
  let g3p2 := actPayIfNeeded (mustApply g3p1 pAct (.activate stolenPw 0)) pAct
  -- pAct concedes while the loyalty ability is on the stack!
  let g3p3 := mustApply g3p2 pAct .concede
  -- Control reverted to oppA, pAct is no longer in the game, yet stolenPw was STILL activated this turn!
  let departedActivatorOk :=
    !g3p3.stillInGame pAct &&
    g3p3.controllerOf (g3p3.object! stolenPw) == some oppA &&
    g3p3.wasActivatedThisTurn stolenPw &&
    -- Advance priority to oppB if needed so oppB can cast Cut Short on stolenPw
    (let gForB :=
      match g3p3.actor with
      | some p => if p == oppB then g3p3 else mustApply g3p3 p .pass
      | none => g3p3
     actCanTargetWith gForB oppB "Cut Short" (.permanent stolenPw) &&
       !(actCastOneTarget gForB oppB "Cut Short" (.permanent stolenPw)).battlefield.any (·.id == stolenPw))
  let replay3pOk :=
    g3p0.replayEvents (g3p3.events.extract g3p0.events.size g3p3.events.size) == g3p3
  departedActivatorOk && replay3pOk

end Mtg.Engine.Tests.ActivatedThisTurn
