import Mtg.Engine.Catalog
import Mtg.Engine.Catalog.MysteryBooster2
import Mtg.Engine.Game
import Mtg.Engine.Agent
import Mtg.Engine.Tests.Common

/-!
# World Supertype & World Rule (CR 205.4f / CR 704.5k)

End-to-end parser, canonical `ToOracle` round-trip, and runtime gameplay tests
covering **CR 205.4f** (*"Any permanent with the supertype 'world' is subject to
the state-based action for world permanents, also called the 'world rule' (see
rule 704.5k)."*) and **CR 704.5k** (*"If two or more permanents have the world
supertype, all except the one that has had the world supertype for the shortest
amount of time are put into their owners' graveyards. In the event of a tie for
the shortest amount of time, all are put into their owners' graveyards. This is
called the 'world rule.'"*):

1. **Parser, AST, & Canonical `ToOracle` Round-Trips**:
   - Official Gatherer *Concordant Crossroads* and *Gravity Sphere*, catalog
     `alberixTheTradePlanet` (*Alberix, the Trade Planet*), Legendary World
     Enchantment, World Creature, World Land, and `"world"` / `"nonworld"`
     predicates and token creation.
2. **Core CR 704.5k Sequential Entry (0, 1, 2, 3+ World Permanents; Across Players)**:
   - Zero and one World permanents stay undisturbed with no World Rule SBA.
   - Sequential casting by the same player and across different players keeps
     the permanent that has had `Supertype.world` for the shortest amount of
     time and puts the older one into its **owner's** graveyard (CR 400.3,
     verified even when stolen via Layer 2 control change), emitting
     `EventCause.stateBased .worldRule` with `ZoneVerb.put` and `actor = none`.
   - Real catalog *Alberix, the Trade Planet* vs. *Concordant Crossroads*.
3. **Simultaneous Entry Ties, Multi-World Ties, & CR 704.4 Mid-Resolution Sequential Entry**:
   - Simultaneous `enterBattlefieldBatch` and `createToken (count := 2)` ties
     put **all** tied World permanents into their owners' graveyards (tokens
     then cease to exist in Pass 2 per CR 704.5d).
   - 3-permanent tie for shortest time (`T1 < T2 = T3`) puts all three into
     their owners' graveyards; 2 tied older + 1 strictly newer (`T1 = T2 < T3`)
     keeps only the unique newest.
   - Two sequential instructions inside one resolving spell (`T1 < T2`) put the
     older World permanent into its owner's graveyard and keep the newer one
     once SBAs run after resolution (CR 704.4).
4. **Non-Destruction, Non-Sacrifice, LKI Triggers, & CR 614.6 / 704.7 Replacements**:
   - Indestructible, Regeneration shield, Shield counter, and `"can't be
     sacrificed"` do **not** prevent CR 704.5k; `"whenever you sacrifice"` does
     **not** trigger; `"dies"` / leaves-the-battlefield triggers **do** fire
     with pre-SBA LKI (CR 704.8).
   - *Rest in Peace* and finality counters exile the CR 704.5k victim instead of
     putting it into its owner's graveyard.
   - Competing non-commuting replacements open `Pending.chooseReplacement`
     cleanly inside `finishSbaSweep`, pausing and resuming `SbaSweepStage.worldRule`
     for remaining victims.
5. **Layer 1a Copies, Cleanup-Step Expiry (CR 514.3a), Layer 1b Face-Down Masking, & DFCs**:
   - *Clone* entering as a copy of an existing World permanent replaces it; a
     non-world permanent becoming a copy of a World permanent replaces it; an
     older World permanent copying a newer World permanent keeps its earlier
     continuous timestamp and goes to its owner's graveyard.
   - Cleanup-step expiry: World A becomes a non-world copy until end of turn
     (clearing `worldSupertypeSince`), World B enters, and at cleanup (`clearEOT`)
     World A regains `world` with a newer timestamp than World B — CR 704.5k
     puts World B into its owner's graveyard, grants priority in cleanup, and
     schedules an extra cleanup step (CR 514.3a).
   - Face-down masking (CR 708.2a): manifested World permanent does not collide
     while face down; turning it face up after World A puts World A into its
     owner's graveyard; turning two face-down World permanents face up
     simultaneously (`turnPermanentsFaceUp`) ties and puts both into graveyards.
   - Transforming a non-world DFC front face into a World back face gives it a
     new timestamp; simultaneous multi-transform (`transformPermanents`) ties.
6. **Layer 4 Supertype Changes, Multi-Pass SBA Fixpoint, Phasing (CR 702.26b, d),
   & Legendary World Permanents (CR 704.3 + CR 704.5j + CR 704.5k)**:
   - Layer-4 granting `Supertype.world` beats older World permanents;
     simultaneous Layer-4 grant to two permanents ties; changing card types with
     `mode := .set` preserves `Supertype.world` (CR 205.4b).
   - Multi-pass fixpoint: Pass 1 kills a 0/0 permanent stripping `world` from
     World A (so World A regains `world` at Pass 1 close, newer than World B);
     Pass 2 puts World B into its owner's graveyard.
   - Phasing (CR 702.26b, d): phased-out World A does not collide with World B;
     when World A phases back in later, its original earlier timestamp is
     preserved (including unstamped direct-fixture phase-out) and World A goes
     to its owner's graveyard while World B survives.
   - Legendary World permanents: controlling two same-named Legendary World
     permanents (`T1 < T2`) — keeping the newer `T2` under CR 704.5j lets `T2`
     survive; keeping the older `T1` under CR 704.5j causes CR 704.5k (from the
     same simultaneous pass `preBf`) to put `T1` into its owner's graveyard too.
7. **Non-Battlefield Exclusion, CR 400.7 Blink Reset, 3-Player FFA, Two-Headed Giant,
   `Agent.choose`, & `Game.replayEvents` Determinism**.
-/

namespace Mtg.Engine.Tests.WorldRule

open Mtg.Engine
open Mtg.Engine.Catalog
open Mtg.Engine.Tests

private def wrMain : Game :=
  emptyHand (emptyHand miniAfterDraw ⟨0⟩) ⟨1⟩

private def wrEveryColor (g : Game) (p : PlayerId) (n : Nat) : Game :=
  [Color.white, .blue, .black, .red, .green].foldl (fun acc c => withMana acc p c n) g

private def wrRoundtripOk (c : CardDef) : Bool :=
  c.modellingError?.isNone &&
    match parseOracleCard c.renderFullOracle with
    | .ok c2 => c2 == c
    | .error _ => false

private def wrPassAll (g : Game) : Game := Id.run do
  let mut cur := g
  for _ in [0:40] do
    if cur.over || cur.pending != .none || cur.stack.isEmpty then break
    match cur.actor with
    | none => break
    | some p =>
      match cur.apply p .pass with
      | .ok g' => cur := g'
      | .error _ => break
  return cur

private def wrAddPerm (g : Game) (c : CardDef) (owner ctrl : PlayerId)
    (faceDown : Bool := false) (phasedOut : Bool := false)
    (counters : CounterBag := #[]) : Game × ObjectId :=
  let (g1, obj) := g.allocObject c owner .battlefield (some ctrl)
    (status := {
      summoningSick := false
      faceDown := faceDown
      manifested := faceDown
      phasedOut := phasedOut
      phasedOutController := if phasedOut then some ctrl else none
      counters := counters
    })
  (g1, obj.id)

private def wrCastAndResolve (g : Game) (p : PlayerId) (name : String) : Game :=
  let cid := (handCardNamed g p name).id
  let g1 := mustApply g p (.cast cid)
  let g2 := if g1.proposedSpell.isSome then mustApply g1 p .pay else g1
  wrPassAll g2

private def wrHasWorldRuleSba (g : Game) (cardName : String) : Bool :=
  g.events.any fun ev =>
    match ev with
    | .rules _ (.zone (.moved before _ .battlefield (.graveyard _) .put none _ _ _))
        (.stateBased .worldRule) _ =>
      before.name == cardName
    | _ => false

private def wrInGraveyard (g : Game) (p : PlayerId) (cardName : String) : Bool :=
  (g.player p).graveyard.any fun id => (g.object! id).printed.name == cardName

private def wrInExile (g : Game) (cardName : String) : Bool :=
  (g.zoneObjects .exile).any fun o => o.printed.name == cardName

private def wrAdvanceToTurnStep (g : Game) (targetTurn : Nat) (targetStep : Step)
    (fuel : Nat := 160) : Game := Id.run do
  let mut cur := g
  for _ in [0:fuel] do
    if cur.over then break
    if cur.turnNumber >= targetTurn && cur.step == targetStep &&
        cur.stack.isEmpty && cur.pending == .none then
      break
    match cur.pending, cur.actor with
    | .declareAttackers, some p => cur := mustApply cur p (.declareAttackers #[])
    | .declareBlockers, some p => cur := mustApply cur p (.declareBlockers #[])
    | .none, some p => cur := mustApply cur p .pass
    | _, _ => break
  return cur

/-! ### Official & Synthetic Card Fixtures -/

/-- Official Gatherer Oracle text: Concordant Crossroads. -/
private def wrConcordantCrossroads : CardDef :=
  fromOracle [
    "Concordant Crossroads",
    "{G}",
    "World Enchantment",
    "All creatures have haste."
  ]

/-- Official Gatherer Oracle text: Gravity Sphere. -/
private def wrGravitySphere : CardDef :=
  fromOracle [
    "Gravity Sphere",
    "{2}{R}",
    "World Enchantment",
    "All creatures lose flying."
  ]

private def wrWorldBeacon : CardDef :=
  fromOracle [
    "World Beacon",
    "{1}",
    "World Enchantment"
  ]

private def wrWorldCitadel : CardDef :=
  fromOracle [
    "World Citadel",
    "{1}",
    "World Enchantment"
  ]

private def wrIndestructibleWorldCreature : CardDef :=
  fromOracle [
    "World Titan",
    "{2}",
    "World Creature — Golem",
    "3/3",
    "Indestructible"
  ]

private def wrDyingWorldCreature : CardDef :=
  fromOracle [
    "Mournful World",
    "{1}",
    "World Creature — Spirit",
    "2/2",
    "When Mournful World dies, you gain 3 life."
  ]

private def wrSacWatcher : CardDef :=
  fromOracle [
    "Sacrifice Auditor",
    "{1}",
    "Enchantment",
    "Whenever you sacrifice a permanent, you gain 5 life."
  ]

private def wrCantSacSelf : CardDef :=
  { name := "Cant Sac World"
    types := #[.enchantment]
    supertypes := #[.world]
    staticAbilities := #[.ruleModifying none (.player (.cantSacrifice .any (.sameAs .this)))] }

private def wrLegendaryWorld : CardDef :=
  fromOracle [
    "Crown of Worlds",
    "{1}",
    "Legendary World Enchantment"
  ]

private def wrPlainRelic : CardDef :=
  fromOracle [
    "Plain Relic",
    "{1}",
    "Artifact"
  ]

private def wrPlainRelicTwo : CardDef :=
  fromOracle [
    "Plain Relic Two",
    "{1}",
    "Artifact"
  ]

private def wrWorldToken : CardDef :=
  { name := "World Spark"
    types := #[.enchantment]
    supertypes := #[.world]
    isToken := true }

private def wrPhasingWorld : CardDef :=
  fromOracle [
    "Drifting World",
    "{1}",
    "World Enchantment",
    "Phasing"
  ]

private def wrRestInPeace : CardDef :=
  fromOracle [
    "Rest in Peace",
    "{1}{W}",
    "Enchantment",
    "When Rest in Peace enters, exile all graveyards.",
    "If a card or token would be put into a graveyard from anywhere, exile it instead."
  ]

private def wrShuffleWorldOne : CardDef :=
  fromOracle [
    "Shuffle World One",
    "{1}",
    "World Enchantment",
    "If Shuffle World One would be put into a graveyard from anywhere, shuffle it into its owner's library instead."
  ]

private def wrShuffleWorldTwo : CardDef :=
  fromOracle [
    "Shuffle World Two",
    "{1}",
    "World Enchantment",
    "If Shuffle World Two would be put into a graveyard from anywhere, shuffle it into its owner's library instead."
  ]

private def wrClone : CardDef :=
  fromOracle [
    "Clone",
    "{3}{U}",
    "Creature — Shapeshifter",
    "0/0",
    "You may have Clone enter as a copy of any creature on the battlefield."
  ]

private def wrTransformingWorld : CardDef :=
  let back : CardDef :=
    { name := "Awakened World"
      types := #[.enchantment]
      supertypes := #[.world] }
  { name := "Dormant Seed"
    types := #[.enchantment]
    otherFace := some back }

private def wrTransformingWorldTwo : CardDef :=
  let back : CardDef :=
    { name := "Awakened World Two"
      types := #[.enchantment]
      supertypes := #[.world] }
  { name := "Dormant Seed Two"
    types := #[.enchantment]
    otherFace := some back }

private def wrSuppressBeaconZeroZero : CardDef :=
  let beaconOnly : ObjectFilter := { zones := .battlefield, pred := .named (.literal "World Beacon") }
  let stripWorld : TypeSetMod := { mode := .add, removeSupertypes := #[.world] }
  { name := "Beacon Nullifier"
    types := #[.creature]
    power := some (.fixed 0)
    toughness := some (.fixed 0)
    staticAbilities := #[.continuous none beaconOnly (.modifyTypes stripWorld)] }

private def wrSuppressAllWorldZeroZero : CardDef :=
  let otherPerms : ObjectFilter := { zones := .battlefield, pred := .otherThan .this }
  let stripWorld : TypeSetMod := { mode := .add, removeSupertypes := #[.world] }
  { name := "World Nullifier"
    types := #[.creature]
    power := some (.fixed 0)
    toughness := some (.fixed 0)
    staticAbilities := #[.continuous none otherPerms (.modifyTypes stripWorld)] }

private def wrWorldPredCard : CardDef :=
  fromOracle [
    "World Seeker",
    "{1}{W}",
    "Sorcery",
    "Destroy target world enchantment."
  ]

private def wrNonWorldPredCard : CardDef :=
  fromOracle [
    "Nonworld Seeker",
    "{1}{W}",
    "Sorcery",
    "Destroy target nonworld enchantment."
  ]

/-! ### 1. Parser, AST, & Canonical `ToOracle` Round-Trips -/

#guard
  Supertype.ofOracle? "world" == some .world &&
  Supertype.ofOracle? "World" == some .world &&
  Supertype.world.englishName == "World" &&
  Supertype.world.oracleWord == "world" &&
  wrConcordantCrossroads.hasSupertype .world &&
  wrGravitySphere.hasSupertype .world &&
  alberixTheTradePlanet.hasSupertype .world &&
  wrLegendaryWorld.hasSupertype .world &&
  wrLegendaryWorld.hasSupertype .legendary &&
  wrRoundtripOk wrConcordantCrossroads &&
  wrRoundtripOk wrGravitySphere &&
  wrRoundtripOk wrWorldBeacon &&
  wrRoundtripOk wrIndestructibleWorldCreature &&
  wrRoundtripOk wrLegendaryWorld &&
  wrRoundtripOk wrPhasingWorld &&
  wrRoundtripOk wrWorldPredCard &&
  wrRoundtripOk wrNonWorldPredCard

/-! ### 2. Core CR 704.5k Sequential Entry (0, 1, 2 Permanents; Same Player, Cross-Player, Stolen Owner CR 400.3, & Catalog Alberix) -/

-- 2a. 0 and 1 World permanents: no World Rule SBA fires; permanent survives.
#guard
  let g0 := wrMain.checkSBA
  let g1 := wrEveryColor (addToHand wrMain wrConcordantCrossroads ⟨0⟩) ⟨0⟩ 4
  let g1 := wrCastAndResolve g1 ⟨0⟩ "Concordant Crossroads"
  !g0.events.any (fun ev => match ev with | .rules _ _ (.stateBased .worldRule) _ => true | _ => false) &&
  onBattlefield g1 "Concordant Crossroads" &&
  !wrHasWorldRuleSba g1 "Concordant Crossroads"

-- 2b. Sequential same-player cast: Concordant Crossroads then Gravity Sphere -> Crossroads put in P0 graveyard, Gravity Sphere stays.
#guard
  let g0 := wrEveryColor (addToHand (addToHand wrMain wrConcordantCrossroads ⟨0⟩) wrGravitySphere ⟨0⟩) ⟨0⟩ 6
  let g1 := wrCastAndResolve g0 ⟨0⟩ "Concordant Crossroads"
  let g2 := wrCastAndResolve g1 ⟨0⟩ "Gravity Sphere"
  !onBattlefield g2 "Concordant Crossroads" &&
  wrInGraveyard g2 ⟨0⟩ "Concordant Crossroads" &&
  wrHasWorldRuleSba g2 "Concordant Crossroads" &&
  onBattlefield g2 "Gravity Sphere" &&
  Game.replayEvents g2.events == g2

-- 2c. Cross-player World Rule: P0 casts Concordant Crossroads; P1 casts Gravity Sphere on P1's turn -> P0's goes to P0 graveyard, P1's stays.
#guard
  let g0 := wrEveryColor (addToHand wrMain wrConcordantCrossroads ⟨0⟩) ⟨0⟩ 4
  let g1 := wrCastAndResolve g0 ⟨0⟩ "Concordant Crossroads"
  let g2 := wrAdvanceToTurnStep g1 2 .precombatMain
  let g2 := wrEveryColor (addToHand g2 wrGravitySphere ⟨1⟩) ⟨1⟩ 6
  let g3 := wrCastAndResolve g2 ⟨1⟩ "Gravity Sphere"
  !onBattlefield g3 "Concordant Crossroads" &&
  wrInGraveyard g3 ⟨0⟩ "Concordant Crossroads" &&
  wrHasWorldRuleSba g3 "Concordant Crossroads" &&
  onBattlefield g3 "Gravity Sphere" &&
  Game.replayEvents g3.events == g3

-- 2d. Stolen World permanent (CR 400.3): P0 owns Concordant Crossroads, P1 steals control of it, P1 casts Gravity Sphere -> Crossroads goes to OWNER P0's graveyard!
#guard
  let g0 := wrEveryColor (addToHand wrMain wrConcordantCrossroads ⟨0⟩) ⟨0⟩ 4
  let g1 := wrCastAndResolve g0 ⟨0⟩ "Concordant Crossroads"
  let ccId := (namedPermanent g1 "Concordant Crossroads").id
  let g1 := g1.createEffect (.layered (.objects #[ccId]) (.control ⟨1⟩) .indefinite)
  let g2 := wrAdvanceToTurnStep g1 2 .precombatMain
  let g2 := wrEveryColor (addToHand g2 wrGravitySphere ⟨1⟩) ⟨1⟩ 6
  let g3 := wrCastAndResolve g2 ⟨1⟩ "Gravity Sphere"
  !onBattlefield g3 "Concordant Crossroads" &&
  wrInGraveyard g3 ⟨0⟩ "Concordant Crossroads" &&
  !wrInGraveyard g3 ⟨1⟩ "Concordant Crossroads" &&
  onBattlefield g3 "Gravity Sphere"

-- 2e. Real catalog card `alberixTheTradePlanet` vs Concordant Crossroads.
#guard
  let g0 := wrEveryColor (addToHand (addToHand wrMain wrConcordantCrossroads ⟨0⟩) alberixTheTradePlanet ⟨0⟩) ⟨0⟩ 8
  let g1 := wrCastAndResolve g0 ⟨0⟩ "Concordant Crossroads"
  let g2 := wrCastAndResolve g1 ⟨0⟩ "Alberix, the Trade Planet"
  !onBattlefield g2 "Concordant Crossroads" &&
  wrInGraveyard g2 ⟨0⟩ "Concordant Crossroads" &&
  wrHasWorldRuleSba g2 "Concordant Crossroads" &&
  onBattlefield g2 "Alberix, the Trade Planet" &&
  Game.replayEvents g2.events == g2

/-! ### 3. Simultaneous Entry Ties, Multi-World Ties, & CR 704.4 Mid-Resolution Sequential Entry -/

-- 3a. Two World permanents entering simultaneously in one batch -> TIE -> BOTH put into owners' graveyards!
#guard
  let (g0, o1) := wrMain.allocObject wrWorldBeacon ⟨0⟩ (.hand ⟨0⟩) none
  let (g0, o2) := g0.allocObject wrWorldCitadel ⟨1⟩ (.hand ⟨1⟩) none
  let g1 := g0.withBatch (some (.gameRule .continuousEffect)) fun g =>
    g.enterBattlefieldBatch ⟨0⟩ #[o1.id, o2.id] (useCardOwner := true)
      (cause := some (.gameRule .continuousEffect))
  let g2 := g1.checkSBA
  !onBattlefield g2 "World Beacon" &&
  !onBattlefield g2 "World Citadel" &&
  wrInGraveyard g2 ⟨0⟩ "World Beacon" &&
  wrInGraveyard g2 ⟨1⟩ "World Citadel" &&
  wrHasWorldRuleSba g2 "World Beacon" &&
  wrHasWorldRuleSba g2 "World Citadel" &&
  Game.replayEvents g2.events == g2

-- 3b. Two World tokens created simultaneously (`count := 2`) -> TIE -> both put into graveyard in Pass 1 (`.worldRule`) and cease to exist in Pass 2 (CR 704.5d)!
#guard
  let (g1, _) := wrMain.createToken ⟨0⟩ wrWorldToken (count := 2)
    (cause := some (.gameRule .continuousEffect))
  let g2 := g1.checkSBA
  !onBattlefield g2 "World Spark" &&
  !wrInGraveyard g2 ⟨0⟩ "World Spark" &&
  g2.objects.all (fun o => o.printed.name != "World Spark") &&
  wrHasWorldRuleSba g2 "World Spark" &&
  Game.replayEvents g2.events == g2

-- 3c. Three World permanents: 1 older (T1) + 2 simultaneously entered newer (T2 = T3) -> tie for shortest time -> ALL THREE go to owners' graveyards!
#guard
  let g0 := wrEveryColor (addToHand wrMain wrConcordantCrossroads ⟨0⟩) ⟨0⟩ 4
  let g1 := wrCastAndResolve g0 ⟨0⟩ "Concordant Crossroads"
  let (g1, o2) := g1.allocObject wrWorldBeacon ⟨0⟩ (.hand ⟨0⟩) none
  let (g1, o3) := g1.allocObject wrWorldCitadel ⟨1⟩ (.hand ⟨1⟩) none
  let g2 := g1.withBatch (some (.gameRule .continuousEffect)) fun g =>
    g.enterBattlefieldBatch ⟨0⟩ #[o2.id, o3.id] (useCardOwner := true)
      (cause := some (.gameRule .continuousEffect))
  let g3 := g2.checkSBA
  !onBattlefield g3 "Concordant Crossroads" &&
  !onBattlefield g3 "World Beacon" &&
  !onBattlefield g3 "World Citadel" &&
  wrInGraveyard g3 ⟨0⟩ "Concordant Crossroads" &&
  wrInGraveyard g3 ⟨0⟩ "World Beacon" &&
  wrInGraveyard g3 ⟨1⟩ "World Citadel"

-- 3d. Three World permanents: 2 tied older (T1 = T2) + 1 strictly newer (T3) -> the two older go to graveyards, unique newest survives!
#guard
  let (g0, o1) := wrMain.allocObject wrWorldBeacon ⟨0⟩ (.hand ⟨0⟩) none
  let (g0, o2) := g0.allocObject wrWorldCitadel ⟨1⟩ (.hand ⟨1⟩) none
  let (g0, o3) := g0.allocObject wrConcordantCrossroads ⟨0⟩ (.hand ⟨0⟩) none
  -- Enter o1 and o2 simultaneously (batch 1), then enter o3 sequentially (batch 2) before checking SBAs.
  let g1 := g0.withBatch (some (.gameRule .continuousEffect)) fun g =>
    g.enterBattlefieldBatch ⟨0⟩ #[o1.id, o2.id] (useCardOwner := true)
      (cause := some (.gameRule .continuousEffect))
  let g2 := g1.withBatch (some (.gameRule .continuousEffect)) fun g =>
    g.enterBattlefieldBatch ⟨0⟩ #[o3.id] (useCardOwner := true)
      (cause := some (.gameRule .continuousEffect))
  let g3 := g2.checkSBA
  !onBattlefield g3 "World Beacon" &&
  !onBattlefield g3 "World Citadel" &&
  wrInGraveyard g3 ⟨0⟩ "World Beacon" &&
  wrInGraveyard g3 ⟨1⟩ "World Citadel" &&
  onBattlefield g3 "Concordant Crossroads"

-- 3e. CR 704.4: Two sequential instructions inside one resolving spell put World A then World B onto the battlefield:
-- mid-resolution both momentarily coexist, then post-resolution SBA keeps World B and puts World A in graveyard.
#guard
  let seqSpell : CardDef :=
    { name := "Dual World Summons"
      manaCost := ManaCost.zero
      types := #[.sorcery]
      spellAbility := some {
        effect := { body := .seq #[
          .moveZone (.inZones (.handOf .you) (.named (.literal "World Beacon")))
            (.battlefield .controller) .put,
          .moveZone (.inZones (.handOf .you) (.named (.literal "World Citadel")))
            (.battlefield .controller) .put
        ] }
      } }
  let g0 := addToHand (addToHand (addToHand wrMain wrWorldBeacon ⟨0⟩) wrWorldCitadel ⟨0⟩) seqSpell ⟨0⟩
  let g1 := wrCastAndResolve g0 ⟨0⟩ "Dual World Summons"
  !onBattlefield g1 "World Beacon" &&
  wrInGraveyard g1 ⟨0⟩ "World Beacon" &&
  wrHasWorldRuleSba g1 "World Beacon" &&
  onBattlefield g1 "World Citadel" &&
  Game.replayEvents g1.events == g1

/-! ### 4. Non-Destruction, Non-Sacrifice, LKI Triggers, & CR 614.6 / 704.7 Replacements -/

-- 4a. Indestructible, Regeneration shield, Shield counter, and "can't be sacrificed" do NOT prevent CR 704.5k;
-- "whenever you sacrifice" does NOT trigger; "when dies" trigger DOES fire with pre-SBA LKI!
#guard
  -- (i) Indestructible + Regeneration shield + Shield counter on World Titan
  let g0 := wrEveryColor (addToHand (addToHand wrMain wrIndestructibleWorldCreature ⟨0⟩) wrGravitySphere ⟨0⟩) ⟨0⟩ 8
  let g1 := wrCastAndResolve g0 ⟨0⟩ "World Titan"
  let titanId := (namedPermanent g1 "World Titan").id
  let g1 := g1.recordPutCounters titanId .shield 1
  let g1 := g1.record (GameEvent.regenerationShieldAdded g1.turnNumber
    (g1.snapshot (g1.object! titanId)) (cause := .gameRule .continuousEffect))
  let g2 := wrCastAndResolve g1 ⟨0⟩ "Gravity Sphere"
  let indOk := !onBattlefield g2 "World Titan" &&
    wrInGraveyard g2 ⟨0⟩ "World Titan" &&
    onBattlefield g2 "Gravity Sphere"
  -- (ii) "can't be sacrificed" + Sacrifice Auditor watcher (must NOT trigger)
  let (gS0, _) := wrAddPerm wrMain wrCantSacSelf ⟨0⟩ ⟨0⟩
  let (gS0, _) := wrAddPerm gS0 wrSacWatcher ⟨0⟩ ⟨0⟩
  let gS0 := wrEveryColor (addToHand gS0 wrGravitySphere ⟨0⟩) ⟨0⟩ 6
  let lifeBefore := (gS0.player ⟨0⟩).life
  let gS1 := wrCastAndResolve gS0 ⟨0⟩ "Gravity Sphere"
  let sacOk := !onBattlefield gS1 "Cant Sac World" &&
    wrInGraveyard gS1 ⟨0⟩ "Cant Sac World" &&
    (gS1.player ⟨0⟩).life == lifeBefore
  -- (iii) "When Mournful World dies, you gain 3 life." DOES trigger via CR 704.5k!
  let gD0 := wrEveryColor (addToHand (addToHand wrMain wrDyingWorldCreature ⟨0⟩) wrGravitySphere ⟨0⟩) ⟨0⟩ 8
  let gD1 := wrCastAndResolve gD0 ⟨0⟩ "Mournful World"
  let lifeD0 := (gD1.player ⟨0⟩).life
  let gD2 := wrCastAndResolve gD1 ⟨0⟩ "Gravity Sphere"
  let diesOk := !onBattlefield gD2 "Mournful World" &&
    wrInGraveyard gD2 ⟨0⟩ "Mournful World" &&
    (gD2.player ⟨0⟩).life == lifeD0 + 3
  indOk && sacOk && diesOk

-- 4b. CR 614.6 / 704.7: Rest in Peace and finality counter exile the CR 704.5k victim instead of graveyard.
#guard
  -- (i) Rest in Peace
  let (gR0, _) := wrAddPerm wrMain wrRestInPeace ⟨0⟩ ⟨0⟩
  let gR0 := wrEveryColor (addToHand (addToHand gR0 wrWorldBeacon ⟨0⟩) wrWorldCitadel ⟨0⟩) ⟨0⟩ 6
  let gR1 := wrCastAndResolve gR0 ⟨0⟩ "World Beacon"
  let gR2 := wrCastAndResolve gR1 ⟨0⟩ "World Citadel"
  let ripOk := !onBattlefield gR2 "World Beacon" &&
    !wrInGraveyard gR2 ⟨0⟩ "World Beacon" &&
    wrInExile gR2 "World Beacon" &&
    onBattlefield gR2 "World Citadel"
  -- (ii) Finality counter
  let gF0 := wrEveryColor (addToHand (addToHand wrMain wrWorldBeacon ⟨0⟩) wrWorldCitadel ⟨0⟩) ⟨0⟩ 6
  let gF1 := wrCastAndResolve gF0 ⟨0⟩ "World Beacon"
  let bId := (namedPermanent gF1 "World Beacon").id
  let gF1 := gF1.recordPutCounters bId .finality 1
  let gF2 := wrCastAndResolve gF1 ⟨0⟩ "World Citadel"
  let finOk := !onBattlefield gF2 "World Beacon" &&
    !wrInGraveyard gF2 ⟨0⟩ "World Beacon" &&
    wrInExile gF2 "World Beacon" &&
    onBattlefield gF2 "World Citadel"
  ripOk && finOk

-- 4c. CR 616.1 / 704.7: Two non-commuting competing replacements (Rest in Peace vs. shuffle-into-library)
-- on a tied pair of World permanents pause cleanly at `SbaSweepStage.worldRule` and resume for both victims!
#guard
  let (g0, _) := wrAddPerm wrMain wrRestInPeace ⟨0⟩ ⟨0⟩
  let (g0, o1) := g0.allocObject wrShuffleWorldOne ⟨0⟩ (.hand ⟨0⟩) none
  let (g0, o2) := g0.allocObject wrShuffleWorldTwo ⟨0⟩ (.hand ⟨0⟩) none
  let g1 := g0.withBatch (some (.gameRule .continuousEffect)) fun g =>
    g.enterBattlefieldBatch ⟨0⟩ #[o1.id, o2.id] (cause := some (.gameRule .continuousEffect))
  let g2 := g1.checkSBA
  -- First victim pauses on Pending.chooseReplacement
  let paused1 := match g2.pending with | .chooseReplacement p cs => p == ⟨0⟩ && cs.size >= 2 | _ => false
  -- Choose index 0 for first victim; should pause for second victim too!
  let g3 := match g2.pending with
    | .chooseReplacement p cs =>
      match cs[0]? with
      | some rid => mustApply g2 p (.chooseReplacement rid)
      | none => g2
    | _ => g2
  let paused2 := match g3.pending with | .chooseReplacement p cs => p == ⟨0⟩ && cs.size >= 2 | _ => false
  let g4 := match g3.pending with
    | .chooseReplacement p cs =>
      match cs[1]? with
      | some rid => mustApply g3 p (.chooseReplacement rid)
      | none => g3
    | _ => g3
  let done := g4.pending == .none &&
    !onBattlefield g4 "Shuffle World One" &&
    !onBattlefield g4 "Shuffle World Two" &&
    !wrInGraveyard g4 ⟨0⟩ "Shuffle World One" &&
    !wrInGraveyard g4 ⟨0⟩ "Shuffle World Two" &&
    Game.replayEvents g4.events == g4
  paused1 && paused2 && done

/-! ### 5. Layer 1a Copies, Cleanup-Step Expiry (CR 514.3a), Layer 1b Face-Down, & DFCs -/

-- 5a. Layer 1a copies:
-- (i) Clone entering as a copy of World Titan replaces original World Titan!
-- (ii) Non-world permanent M (entered earlier) copying World A (entered later) gains world later -> World A goes to graveyard!
-- (iii) World A (entered earlier) copying World B (entered later) retains World A's continuous earlier timestamp -> World A goes to graveyard!
#guard
  -- (i) Clone enters as a copy of World Titan -> original World Titan goes to graveyard, Clone survives!
  let gCl0 := wrEveryColor (addToHand (addToHand wrMain wrIndestructibleWorldCreature ⟨0⟩) wrClone ⟨0⟩) ⟨0⟩ 8
  let gCl1 := wrCastAndResolve gCl0 ⟨0⟩ "World Titan"
  let origTitanId := (namedPermanent gCl1 "World Titan").id
  let gCl2 := wrPassAll (mustApply (mustApply gCl1 ⟨0⟩ (.cast (handCardNamed gCl1 ⟨0⟩ "Clone").id)) ⟨0⟩ .pay)
  let gCl3 := match gCl2.pending with
    | .chooseReplacement p _ => wrPassAll (mustApply gCl2 p (.choosePermanents #[origTitanId]))
    | _ => gCl2
  let cloneEtbOk := !gCl3.battlefield.any (fun o => o.id == origTitanId) &&
    wrInGraveyard gCl3 ⟨0⟩ "World Titan" &&
    gCl3.battlefield.any (fun o => o.id != origTitanId && gCl3.name o == "World Titan")
  -- (ii) Plain Relic (T1) copies World Beacon (T2) at T3 -> World Beacon goes to graveyard, Plain Relic (copy) survives!
  let (g1, mId) := wrAddPerm wrMain wrPlainRelic ⟨0⟩ ⟨0⟩
  let g1 := wrEveryColor (addToHand g1 wrWorldBeacon ⟨0⟩) ⟨0⟩ 4
  let g2 := wrCastAndResolve g1 ⟨0⟩ "World Beacon"
  let wbId := (namedPermanent g2 "World Beacon").id
  let g3 := (g2.createEffect (.layered (.objects #[mId]) (.copy wrWorldBeacon) .indefinite)).checkSBA
  let copyNewOk := g3.battlefield.any (fun o => o.id == mId) &&
    !g3.battlefield.any (fun o => o.id == wbId) &&
    wrInGraveyard g3 ⟨0⟩ "World Beacon"
  -- (iii) World Beacon (T1) copies World Citadel (T2) -> Beacon already had world since T1 < T2, so Beacon goes to graveyard!
  let gD0 := wrEveryColor (addToHand wrMain wrWorldBeacon ⟨0⟩) ⟨0⟩ 4
  let gD1 := wrCastAndResolve gD0 ⟨0⟩ "World Beacon"
  let bId1 := (namedPermanent gD1 "World Beacon").id
  let (gD1, cHand) := gD1.allocObject wrWorldCitadel ⟨0⟩ (.hand ⟨0⟩) none
  let gD2 := gD1.withBatch (some (.gameRule .continuousEffect)) fun g =>
    g.enterBattlefieldBatch ⟨0⟩ #[cHand.id] (cause := some (.gameRule .continuousEffect))
  let cId2 := (namedPermanent gD2 "World Citadel").id
  let gD3 := (gD2.createEffect (.layered (.objects #[bId1]) (.copy wrWorldCitadel) .indefinite)).checkSBA
  let copyKeepOldOk := !gD3.battlefield.any (fun o => o.id == bId1) &&
    gD3.battlefield.any (fun o => o.id == cId2) &&
    wrInGraveyard gD3 ⟨0⟩ "World Beacon"
  cloneEtbOk && copyNewOk && copyKeepOldOk && Game.replayEvents g3.events == g3

-- 5b. Cleanup-step expiry (CR 514.2 / 514.3a): World Beacon (T1) becomes a non-world copy until EOT (clearing timestamp),
-- World Citadel enters (T2); at cleanup `clearEOT` (T3) Beacon regains `world` (T3 > T2) ->
-- World Citadel goes to graveyard, cleanup grants priority, and an extra cleanup step runs!
#guard
  let g0 := wrEveryColor (addToHand (addToHand wrMain wrWorldBeacon ⟨0⟩) wrWorldCitadel ⟨0⟩) ⟨0⟩ 6
  let g1 := wrCastAndResolve g0 ⟨0⟩ "World Beacon"
  let bId := (namedPermanent g1 "World Beacon").id
  -- Make Beacon a non-world copy until end of turn -> loses `.world`, clears `worldSupertypeSince`
  let g2 := g1.createEffect (.layered (.objects #[bId]) (.copy wrPlainRelic) .untilEndOfTurn)
  -- Cast World Citadel -> both coexist cleanly during the turn!
  let g3 := wrCastAndResolve g2 ⟨0⟩ "World Citadel"
  let bothMidTurn := g3.battlefield.any (fun o => o.id == bId) && onBattlefield g3 "World Citadel"
  -- Advance to cleanup step (turn 1): clearEOT expires the copy effect so Beacon regains `.world` at T3 > T2!
  let gCleanup := wrAdvanceToTurnStep g3 1 .cleanup
  -- Wait: advancing stops at cleanup when priority is granted (because CR 704.5k fired during cleanup per CR 514.3a)!
  let cleanupPriorityGranted := gCleanup.turnNumber == 1 && gCleanup.step == .cleanup &&
    gCleanup.cleanupGivesPriority && gCleanup.actor.isSome &&
    gCleanup.battlefield.any (fun o => o.id == bId) &&
    !onBattlefield gCleanup "World Citadel" &&
    wrInGraveyard gCleanup ⟨0⟩ "World Citadel" &&
    wrHasWorldRuleSba gCleanup "World Citadel"
  -- Passing priority through cleanup runs an extra cleanup step and advances to Turn 2!
  let gNext := wrAdvanceToTurnStep gCleanup 2 .upkeep
  bothMidTurn && cleanupPriorityGranted && gNext.turnNumber == 2 &&
    Game.replayEvents gCleanup.events == gCleanup

-- 5c. Layer 1b face-down masking (CR 708.2a):
-- (i) Manifested World Citadel coexists with World Beacon; turning Citadel face up later gives it a newer timestamp -> World Beacon goes to graveyard!
-- (ii) Turning two manifested World permanents face up simultaneously (`turnPermanentsFaceUp`) ties -> BOTH go to graveyards!
#guard
  let g0 := wrEveryColor (addToHand wrMain wrWorldBeacon ⟨0⟩) ⟨0⟩ 4
  let g1 := wrCastAndResolve g0 ⟨0⟩ "World Beacon"
  let (g1, fdId) := wrAddPerm g1 wrWorldCitadel ⟨0⟩ ⟨0⟩ (faceDown := true)
  let g1 := g1.checkSBA
  let coexistFd := onBattlefield g1 "World Beacon" && g1.battlefield.any (fun o => o.id == fdId)
  let g2 := (g1.turnPermanentFaceUp ⟨0⟩ fdId).checkSBA
  let faceUpBeatsOlder := !onBattlefield g2 "World Beacon" &&
    wrInGraveyard g2 ⟨0⟩ "World Beacon" &&
    onBattlefield g2 "World Citadel"
  -- Simultaneous turn face up -> TIE
  let (gT0, fd1) := wrAddPerm wrMain wrWorldBeacon ⟨0⟩ ⟨0⟩ (faceDown := true)
  let (gT0, fd2) := wrAddPerm gT0 wrWorldCitadel ⟨1⟩ ⟨1⟩ (faceDown := true)
  let gT1 := (gT0.turnPermanentsFaceUp ⟨0⟩ #[fd1, fd2] (.gameRule .continuousEffect)).checkSBA
  let simFaceUpTie := !onBattlefield gT1 "World Beacon" && !onBattlefield gT1 "World Citadel" &&
    wrInGraveyard gT1 ⟨0⟩ "World Beacon" && wrInGraveyard gT1 ⟨1⟩ "World Citadel"
  coexistFd && faceUpBeatsOlder && simFaceUpTie && Game.replayEvents g2.events == g2

-- 5d. DFC transformation (CR 701.27 / 712.15):
-- (i) Transforming a non-world front face into a World back face gives it a newer timestamp -> older World permanent goes to graveyard!
-- (ii) Transforming two DFCs simultaneously into World back faces (`transformPermanents`) ties -> BOTH go to graveyards!
#guard
  let g0 := wrEveryColor (addToHand wrMain wrWorldBeacon ⟨0⟩) ⟨0⟩ 4
  let g1 := wrCastAndResolve g0 ⟨0⟩ "World Beacon"
  let (g1, dfcId) := wrAddPerm g1 wrTransformingWorld ⟨0⟩ ⟨0⟩
  let g1 := g1.checkSBA
  let g2 := (g1.transformPermanent ⟨0⟩ (some dfcId) (cause := some (.gameRule .continuousEffect))).checkSBA
  let tfBeatsOlder := !onBattlefield g2 "World Beacon" &&
    wrInGraveyard g2 ⟨0⟩ "World Beacon" &&
    onBattlefield g2 "Awakened World"
  -- Simultaneous multi-transform -> TIE
  let (gT0, d1) := wrAddPerm wrMain wrTransformingWorld ⟨0⟩ ⟨0⟩
  let (gT0, d2) := wrAddPerm gT0 wrTransformingWorldTwo ⟨1⟩ ⟨1⟩
  let gT1 := (gT0.transformPermanents ⟨0⟩ #[d1, d2] (.gameRule .continuousEffect)).checkSBA
  let simTfTie := !onBattlefield gT1 "Awakened World" && !onBattlefield gT1 "Awakened World Two" &&
    wrInGraveyard gT1 ⟨0⟩ "Dormant Seed" && wrInGraveyard gT1 ⟨1⟩ "Dormant Seed Two"
  tfBeatsOlder && simTfTie

/-! ### 6. Layer 4 Supertype Changes, Multi-Pass Fixpoint, Phasing (CR 702.26b, d), & Legendary World (CR 704.3) -/

-- 6a. Layer 4 supertype changes:
-- (i) Granting `Supertype.world` to a non-world permanent beats an existing World permanent.
-- (ii) Simultaneously granting `Supertype.world` to two non-world permanents ties -> BOTH go to graveyards!
-- (iii) Setting card type to Creature (`mode := .set`, empty supertypes) preserves `Supertype.world` (CR 205.4b).
#guard
  let (g0, r1) := wrAddPerm wrMain wrPlainRelic ⟨0⟩ ⟨0⟩
  let g0 := wrEveryColor (addToHand g0 wrWorldBeacon ⟨0⟩) ⟨0⟩ 4
  let g1 := wrCastAndResolve g0 ⟨0⟩ "World Beacon"
  let g2 := (g1.createEffect (.layered (.objects #[r1]) (.types .add #[] #[] #[.world]) .indefinite)).checkSBA
  let grantBeatsOlder := !onBattlefield g2 "World Beacon" &&
    wrInGraveyard g2 ⟨0⟩ "World Beacon" &&
    onBattlefield g2 "Plain Relic"
  -- Simultaneous Layer 4 grant to two permanents -> TIE
  let (gS0, p1) := wrAddPerm wrMain wrPlainRelic ⟨0⟩ ⟨0⟩
  let (gS0, p2) := wrAddPerm gS0 wrPlainRelicTwo ⟨1⟩ ⟨1⟩
  let gS1 := (gS0.createEffect (.layered (.objects #[p1, p2]) (.types .add #[] #[] #[.world]) .indefinite)).checkSBA
  let simGrantTie := !onBattlefield gS1 "Plain Relic" && !onBattlefield gS1 "Plain Relic Two" &&
    wrInGraveyard gS1 ⟨0⟩ "Plain Relic" && wrInGraveyard gS1 ⟨1⟩ "Plain Relic Two"
  -- CR 205.4b: `mode := .set` changing type to Creature preserves `.world`
  let gT0 := wrEveryColor (addToHand (addToHand wrMain wrWorldBeacon ⟨0⟩) wrWorldCitadel ⟨0⟩) ⟨0⟩ 6
  let gT1 := wrCastAndResolve gT0 ⟨0⟩ "World Beacon"
  let bId := (namedPermanent gT1 "World Beacon").id
  let gT2 := gT1.createEffect (.layered (.objects #[bId]) (.types .set #[.creature] #[] #[]) .indefinite)
  let stillWorld := gT2.hasSupertype (gT2.object! bId) .world
  let gT3 := wrCastAndResolve gT2 ⟨0⟩ "World Citadel"
  let setPreservesWorldSba := stillWorld && !onBattlefield gT3 "World Beacon" &&
    wrInGraveyard gT3 ⟨0⟩ "World Beacon" && onBattlefield gT3 "World Citadel"
  grantBeatsOlder && simGrantTie && setPreservesWorldSba

-- 6b. Multi-pass SBA fixpoint (CR 704.3):
-- (i) Beacon Nullifier (0/0) strips `world` from World Beacon only; World Citadel enters WITH `world` (T2);
--     Pass 1 kills Beacon Nullifier (so Beacon regains `world` at Pass 1 batch close, T3 > T2);
--     Pass 2 puts World Citadel into its owner's graveyard and keeps World Beacon!
-- (ii) World Nullifier (0/0) strips `world` from BOTH World Beacon and World Citadel;
--      Pass 1 kills World Nullifier so BOTH regain `world` simultaneously at Pass 1 close (T3 = T3);
--      Pass 2 ties and puts BOTH into their owners' graveyards!
#guard
  -- (i) Single suppressor -> Beacon regains world later than Citadel -> Citadel goes to graveyard
  let g0 := wrEveryColor (addToHand wrMain wrWorldBeacon ⟨0⟩) ⟨0⟩ 4
  let g1 := wrCastAndResolve g0 ⟨0⟩ "World Beacon"
  let (g1, _) := wrAddPerm g1 wrSuppressBeaconZeroZero ⟨0⟩ ⟨0⟩
  let (g1, cHand) := g1.allocObject wrWorldCitadel ⟨0⟩ (.hand ⟨0⟩) none
  let g2 := g1.withBatch (some (.gameRule .continuousEffect)) fun g =>
    g.enterBattlefieldBatch ⟨0⟩ #[cHand.id] (cause := some (.gameRule .continuousEffect))
  let g3 := g2.checkSBA
  let singleReacquireOk := !onBattlefield g3 "Beacon Nullifier" &&
    onBattlefield g3 "World Beacon" &&
    !onBattlefield g3 "World Citadel" &&
    wrInGraveyard g3 ⟨0⟩ "World Citadel"
  -- (ii) Global suppressor -> both Beacon and Citadel regain world simultaneously at Pass 1 close -> TIE!
  let gA0 := wrEveryColor (addToHand wrMain wrWorldBeacon ⟨0⟩) ⟨0⟩ 4
  let gA1 := wrCastAndResolve gA0 ⟨0⟩ "World Beacon"
  let (gA1, _) := wrAddPerm gA1 wrSuppressAllWorldZeroZero ⟨0⟩ ⟨0⟩
  let (gA1, cHandA) := gA1.allocObject wrWorldCitadel ⟨0⟩ (.hand ⟨0⟩) none
  let gA2 := gA1.withBatch (some (.gameRule .continuousEffect)) fun g =>
    g.enterBattlefieldBatch ⟨0⟩ #[cHandA.id] (cause := some (.gameRule .continuousEffect))
  let gA3 := gA2.checkSBA
  let simReacquireTieOk := !onBattlefield gA3 "World Nullifier" &&
    !onBattlefield gA3 "World Beacon" &&
    !onBattlefield gA3 "World Citadel" &&
    wrInGraveyard gA3 ⟨0⟩ "World Beacon" &&
    wrInGraveyard gA3 ⟨0⟩ "World Citadel"
  singleReacquireOk && simReacquireTieOk

-- 6c. Phasing (CR 702.26b, d):
-- (i) Drifting World (cast turn 1) phases out on turn 3 untap; World Citadel cast turn 3 stays;
--     on turn 5 untap Drifting World phases back in keeping its Turn 1 timestamp -> Drifting World goes to graveyard, Citadel stays!
-- (ii) Unstamped direct-fixture Drifting World phasing out preserves its fallback timestamp across phase-out/phase-in!
#guard
  let g0 := wrEveryColor (addToHand wrMain wrPhasingWorld ⟨0⟩) ⟨0⟩ 4
  let g1 := wrCastAndResolve g0 ⟨0⟩ "Drifting World"
  -- Advance to Turn 3 Precombat Main: Drifting World phased out in Turn 3 untap!
  let gT3 := wrAdvanceToTurnStep g1 3 .precombatMain
  let phasedOutT3 := gT3.objects.any (fun o => o.printed.name == "Drifting World" && o.status.phasedOut)
  let gT3 := wrEveryColor (addToHand gT3 wrWorldCitadel ⟨0⟩) ⟨0⟩ 4
  let gT3b := wrCastAndResolve gT3 ⟨0⟩ "World Citadel"
  let citadelCoexists := onBattlefield gT3b "World Citadel"
  -- Advance to Turn 5 Upkeep: Drifting World phases back in during Turn 5 untap keeping Turn 1 timestamp,
  -- then upkeep SBA puts Drifting World in graveyard and keeps World Citadel!
  let gT5 := wrAdvanceToTurnStep gT3b 5 .upkeep
  let phasingPreservedTs := !onBattlefield gT5 "Drifting World" &&
    wrInGraveyard gT5 ⟨0⟩ "Drifting World" &&
    wrHasWorldRuleSba gT5 "Drifting World" &&
    onBattlefield gT5 "World Citadel" &&
    Game.replayEvents gT5.events == gT5
  -- (ii) Direct-fixture unstamped Drifting World phasing out via untapStepPhasing preserves fallback ts < newer batch!
  let (gF0, fId) := wrAddPerm wrMain wrPhasingWorld ⟨0⟩ ⟨0⟩
  let gF1 := gF0.untapStepPhasing ⟨0⟩
  let gF1 := wrEveryColor (addToHand gF1 wrWorldCitadel ⟨0⟩) ⟨0⟩ 4
  let gF2 := wrCastAndResolve gF1 ⟨0⟩ "World Citadel"
  let gF3 := (gF2.untapStepPhasing ⟨0⟩).checkSBA
  let fixturePhasingOk := (gF1.object! fId).status.worldSupertypeSince.isSome &&
    !onBattlefield gF3 "Drifting World" &&
    wrInGraveyard gF3 ⟨0⟩ "Drifting World" &&
    onBattlefield gF3 "World Citadel"
  phasedOutT3 && citadelCoexists && phasingPreservedTs && fixturePhasingOk

-- 6d. CR 704.3 Simultaneous Pass — Legendary World Permanents (CR 704.5j + CR 704.5k):
-- Player 0 controls two copies of Crown of Worlds (L1 entered at T1 < L2 entered at T2):
--   - Choosing to keep L2 (newer): L1 leaves via legend rule, L2 survives!
--   - Choosing to keep L1 (older): L2 leaves via legend rule, AND L1 leaves via world rule in the same pass!
#guard
  let g0 := wrEveryColor (addToHand (addToHand wrMain wrLegendaryWorld ⟨0⟩) wrLegendaryWorld ⟨0⟩) ⟨0⟩ 6
  let g1 := wrCastAndResolve g0 ⟨0⟩ "Crown of Worlds"
  let l1Id := (namedPermanent g1 "Crown of Worlds").id
  let cid2 := (handCardNamed g1 ⟨0⟩ "Crown of Worlds").id
  let gPaused := wrPassAll (mustApply (mustApply g1 ⟨0⟩ (.cast cid2)) ⟨0⟩ .pay)
  let l2Id :=
    match gPaused.battlefield.find? (fun o => o.id != l1Id && o.printed.name == "Crown of Worlds") with
    | some o => o.id
    | none => l1Id
  let isLegendPrompt := match gPaused.pending with
    | .chooseLegend p nm ids => p == ⟨0⟩ && nm == "Crown of Worlds" && ids.size == 2
    | _ => false
  -- Branch A: keep newer L2 -> L2 survives, L1 in graveyard
  let gKeepNew := mustApply gPaused ⟨0⟩ (.keepLegend l2Id)
  let keepNewOk := gKeepNew.pending == .none &&
    gKeepNew.battlefield.any (fun o => o.id == l2Id) &&
    !gKeepNew.battlefield.any (fun o => o.id == l1Id) &&
    (gKeepNew.player ⟨0⟩).graveyard.size == 1 &&
    Game.replayEvents gKeepNew.events == gKeepNew
  -- Branch B: keep older L1 -> L2 leaves via legend rule AND L1 leaves via world rule -> BOTH in graveyard!
  let gKeepOld := mustApply gPaused ⟨0⟩ (.keepLegend l1Id)
  let keepOldOk := gKeepOld.pending == .none &&
    !gKeepOld.battlefield.any (fun o => o.id == l1Id) &&
    !gKeepOld.battlefield.any (fun o => o.id == l2Id) &&
    (gKeepOld.player ⟨0⟩).graveyard.size == 2 &&
    wrHasWorldRuleSba gKeepOld "Crown of Worlds" &&
    Game.replayEvents gKeepOld.events == gKeepOld
  -- Agent.choose handles the Legendary World prompt cleanly
  let agentOk := (Agent.choose gPaused ⟨0⟩).isSome
  isLegendPrompt && keepNewOk && keepOldOk && agentOk

/-! ### 7. Non-Battlefield Exclusion, CR 400.7 Blink Reset, 3-Player FFA, Two-Headed Giant, & Replay Determinism -/

-- 7a. Non-battlefield World cards (hand, graveyard, exile, stack) never trigger CR 704.5k.
#guard
  let g0 := wrEveryColor (addToHand wrMain wrConcordantCrossroads ⟨0⟩) ⟨0⟩ 8
  let g1 := wrCastAndResolve g0 ⟨0⟩ "Concordant Crossroads"
  let g1 := addToHand g1 wrWorldBeacon ⟨0⟩
  let g1 := addToGraveyard g1 wrWorldCitadel ⟨0⟩
  let (g1, _) := g1.allocObject wrGravitySphere ⟨0⟩ .exile none
  -- Put another World spell on the stack without resolving
  let g2 := mustApply (mustApply g1 ⟨0⟩ (.cast (handCardNamed g1 ⟨0⟩ "World Beacon").id)) ⟨0⟩ .pay
  let g3 := g2.checkSBA
  onBattlefield g3 "Concordant Crossroads" &&
  !wrHasWorldRuleSba g3 "Concordant Crossroads"

-- 7b. CR 400.7 Blink reset: blinking World Beacon (T1) after World Citadel (T2) makes Beacon a new object with T3 > T2 -> Citadel goes to graveyard!
#guard
  let g0 := wrEveryColor (addToHand wrMain wrWorldBeacon ⟨0⟩) ⟨0⟩ 4
  let g1 := wrCastAndResolve g0 ⟨0⟩ "World Beacon"
  let bId := (namedPermanent g1 "World Beacon").id
  let (g1, cHand) := g1.allocObject wrWorldCitadel ⟨0⟩ (.hand ⟨0⟩) none
  let g2 := g1.withBatch (some (.gameRule .continuousEffect)) fun g =>
    g.enterBattlefieldBatch ⟨0⟩ #[cHand.id] (cause := some (.gameRule .continuousEffect))
  -- Exile Beacon and return it to battlefield (CR 400.7 new object with newer timestamp T3 > T2)
  let (g3, exId) := g2.move bId .exile none (verb := some .exile) (cause := some (.gameRule .continuousEffect))
  let g4 := g3.withBatch (some (.gameRule .continuousEffect)) fun g =>
    g.enterBattlefieldBatch ⟨0⟩ #[exId] (cause := some (.gameRule .continuousEffect))
  let g5 := g4.checkSBA
  onBattlefield g5 "World Beacon" &&
  !onBattlefield g5 "World Citadel" &&
  wrInGraveyard g5 ⟨0⟩ "World Citadel" &&
  Game.replayEvents g5.events == g5

-- 7c. 3-Player FFA & Two-Headed Giant (CR 810): World Rule is global across all players/teams.
#guard
  -- 3-Player FFA: P0 enters World Beacon (T1), P1 enters World Citadel (T2), P2 enters Gravity Sphere (T3) -> only P2's stays!
  let (g3p, w0) := miniThreePlayer.allocObject wrWorldBeacon ⟨0⟩ (.hand ⟨0⟩) none
  let (g3p, w1) := g3p.allocObject wrWorldCitadel ⟨1⟩ (.hand ⟨1⟩) none
  let (g3p, w2) := g3p.allocObject wrGravitySphere ⟨2⟩ (.hand ⟨2⟩) none
  let g3p := g3p.withBatch (some (.gameRule .continuousEffect)) fun g =>
    g.enterBattlefieldBatch ⟨0⟩ #[w0.id] (cause := some (.gameRule .continuousEffect))
  let g3p := g3p.withBatch (some (.gameRule .continuousEffect)) fun g =>
    g.enterBattlefieldBatch ⟨1⟩ #[w1.id] (cause := some (.gameRule .continuousEffect))
  let g3p := g3p.withBatch (some (.gameRule .continuousEffect)) fun g =>
    g.enterBattlefieldBatch ⟨2⟩ #[w2.id] (cause := some (.gameRule .continuousEffect))
  let g3p := g3p.checkSBA
  let ffaOk := !onBattlefield g3p "World Beacon" &&
    !onBattlefield g3p "World Citadel" &&
    wrInGraveyard g3p ⟨0⟩ "World Beacon" &&
    wrInGraveyard g3p ⟨1⟩ "World Citadel" &&
    onBattlefield g3p "Gravity Sphere"
  -- Two-Headed Giant: teammates P0 and P1 share the global battlefield -> P0's older World goes to P0's graveyard, P1's newer World survives!
  let (g2h, t0) := miniTwoHeadedGiant.allocObject wrWorldBeacon ⟨0⟩ (.hand ⟨0⟩) none
  let (g2h, t1) := g2h.allocObject wrWorldCitadel ⟨1⟩ (.hand ⟨1⟩) none
  let g2h := g2h.withBatch (some (.gameRule .continuousEffect)) fun g =>
    g.enterBattlefieldBatch ⟨0⟩ #[t0.id] (cause := some (.gameRule .continuousEffect))
  let g2h := g2h.withBatch (some (.gameRule .continuousEffect)) fun g =>
    g.enterBattlefieldBatch ⟨1⟩ #[t1.id] (cause := some (.gameRule .continuousEffect))
  let g2h := g2h.checkSBA
  let thgOk := !onBattlefield g2h "World Beacon" &&
    wrInGraveyard g2h ⟨0⟩ "World Beacon" &&
    onBattlefield g2h "World Citadel"
  ffaOk && thgOk

end Mtg.Engine.Tests.WorldRule
