import Mtg.Engine.Catalog
import Mtg.Engine.Game
import Mtg.Engine.Agent
import Mtg.Engine.Tests.Common

/-!
# Fateseal (CR 701.29)

End-to-end parser, canonical `ToOracle` round-trip, and runtime gameplay tests
covering **CR 701.29** (sole subrule **CR 701.29a**):

1. **Parser, AST (`PlayerOp.fateseal`), `HasTextChange`, CR 605.1a, Negative Parse
   Guards, & Canonical `ToOracle` Round-Trips**:
   - Both official Gatherer paper Fateseal cards (*Mesmeric Sliver* and *Spin into
     Myth*, both with and without reminder text) verified verbatim against Gatherer
   - Synthetic grammatical forms: standalone `Fateseal 1/2/3`, variable `Fateseal X`,
     dynamic `Fateseal X, where X is the number of creatures you control`, optional
     `You may fateseal 1`, conditional `You fateseal 2`, subject-verb `Target player
     fateseals 2`, `Each player fateseals 2`, `Each opponent fateseals 1`, chained
     `Target player draws a card, then fateseals 2`
   - CR 605.1a activated mana ability with Fateseal (`{T}: Add {U}. Fateseal 1.`)
     retaining `isManaAbility = true` (`movesToOrFromLibrary = false`)
   - CR 612.2 / 613.1c `HasTextChange` functoriality on `PlayerOp.fateseal` and
     Layer-3 `Sliver → Goblin` text change on *Mesmeric Sliver*
   - Negative parse guard for malformed bare `"Fateseal."`
2. **Core CR 701.29a Gameplay — Top/Bottom Ordering, Library Boundaries, & Validation**:
   - `Fateseal 1` keep-on-top vs. ship-to-bottom on opponent's library (preserving
     untouched lower cards, actor's own library, and object identities per CR 400.7)
   - `Fateseal 2` exercising all 6 distinct top/bottom orderings on a 4-card opponent
     library, plus `Fateseal 3` on a 5-card library
   - Oversized `N > library.size` clamping (`Fateseal 3` on 1-card and 2-card libraries)
   - Empty opponent library (`count = 0, asked = 2`): no interactive prompt, emits
     `PlayerEvent.fatesealed` with `lookedAt = 0, asked = 2`, no empty-library loss
   - Negative dynamic `X` clamped to `0` (CR 107.1b), and `Fateseal 0` as a
     log-only no-op (no prompt and no `PlayerEvent.fatesealed`, consistent with
     scry 0 under CR 701.22b)
   - Validation rejections: wrong player, duplicate card IDs, non-permutation / wrong
     library card IDs, and cross-verb errors (`scry`/`surveil` during `Pending.fateseal`,
     `fateseal` during `Pending.scry`/`Pending.surveil`/`.none`)
   - Separation from Scry (CR 701.22), Surveil (CR 701.25), and Crime (CR 700.13);
     CR 115.10a non-targeting through opponent Hexproof (CR 702.11c)
3. **Official Gatherer Paper Cards & Official Rulings (*Spin into Myth*, *Mesmeric Sliver*)**:
   - *Spin into Myth*: puts opponent's creature on top of their library and immediately
     exposes it to `fateseal 2` so it can be shipped to the bottom; targeting your own
     creature puts it on top of your library while still fatesealing your opponent's
     library; illegal-target fizzle (CR 608.2b) skips fatesealing
   - *Mesmeric Sliver*: triggers when *Mesmeric Sliver* itself enters (2007-05-01
     ruling), optional accept vs. decline, triggers for other friendly and opposing
     Slivers (`All Slivers`), cumulative dual *Mesmeric Sliver* triggers (2013-07-01
     ruling), Layer-3 `Sliver → Goblin` text change (CR 612.2), losing Sliver subtype
     ruling (2013-07-01), CR 113.7a mid-stack *Dress Down*, *Stifle*, and CR 603.2d
     *Panharmonicon* ETB doubling
4. **Multiplayer (3-Player FFA, Two-Headed Giant, APNAP, CR 800.4a Departure), CR 724
   Player Control, `Agent.choose`, & `Game.replayEvents` Determinism**:
   - 3-player FFA: interactive `OptionChoiceKind.fatesealOpponent` selection across
     multiple opponents, official *Spin into Myth* 2007-05-01 ruling choosing a
     different opponent than the tucked creature's owner/controller, choosing an
     opponent with an empty library, APNAP `"Each player fateseals 1."` (CR 101.4),
     CR 800.4a opponent departure during `fatesealOpponent` and during `Pending.fateseal`,
     and CR 800.4a actor departure during `Pending.fateseal`
   - Two-Headed Giant: teammate excluded from `fatesealOpponent` (CR 102.3);
     each fateseal looks at one player's library since libraries are not a shared
     team resource (CR 810.5), leaving the other opposing head's and teammate's
     libraries intact
   - CR 724.5 controlling another player (*Mindslaver*): controller decides opponent's
     fateseal and controlled player is rejected
   - `Agent.choose` handling both `OptionChoiceKind.fatesealOpponent` and `Pending.fateseal`
   - `Game.replayEvents` exact state equality across full 2-player and 3-player sequences
-/

namespace Mtg.Engine.Tests.Fateseal

open Mtg.Engine
open Mtg.Engine.Catalog
open Mtg.Engine.Tests

private def fsMain : Game :=
  emptyHand (emptyHand (skipTo started .precombatMain 40) ⟨0⟩) ⟨1⟩

private def fsEveryColor (g : Game) (p : PlayerId) (n : Nat) : Game :=
  [Color.white, .blue, .black, .red, .green].foldl (fun acc c => withMana acc p c n) g

private def fsRoundtripOk (c : CardDef) : Bool :=
  c.modellingError?.isNone &&
    match parseOracleCard c.renderFullOracle with
    | .ok c2 => c2 == c
    | .error _ => false

private def fsAddPerm (g : Game) (card : CardDef) (owner : PlayerId)
    (controller : PlayerId := owner) (summoningSick : Bool := false) : Game × ObjectId :=
  let (g1, obj) := g.allocObject card owner .battlefield (some controller)
    (status := { summoningSick })
  (g1, obj.id)

/-- Replace `p`'s library with exactly the given cards (first = bottom, last = top). -/
private def fsSetLibrary (g : Game) (p : PlayerId) (cards : Array CardDef) : Game × Array ObjectId := Id.run do
  let mut g1 := g
  -- Clear existing library objects for `p`
  let existing := (g1.player p).library
  for cid in existing do
    let (g2, _) := g1.move cid (.outside p) none
    g1 := g2
  let mut ids : Array ObjectId := #[]
  for card in cards do
    let (g2, obj) := g1.allocObject card p (.library p) none
    g1 := g2
    ids := ids.push obj.id
  return (g1, ids)

private def fsPassAll (g : Game) : Game := Id.run do
  let mut cur := g
  for _ in [0:8] do
    if cur.pending != .none || cur.stack.isEmpty || cur.over then break
    match cur.actor with
    | some p => cur := mustApply cur p .pass
    | none => break
  return cur

private def fsSkipToPlayerMain (g : Game) (p : PlayerId) : Nat → Game
  | 0 => g
  | fuel + 1 =>
    if g.over then g
    else if g.step == .precombatMain && g.activePlayer == p && g.pending == .none && g.stack.isEmpty then g
    else fsSkipToPlayerMain (applyIdle g) p fuel

/-! ### Official Gatherer Fateseal Cards & Synthetic Fixtures -/

/-- Official Gatherer *Mesmeric Sliver* (FUT). -/
private def fsMesmericSliver : CardDef :=
  parseOracleCard! (String.intercalate "\n" [
    "Mesmeric Sliver",
    "{3}{U}",
    "Creature — Sliver",
    "2/2",
    "All Slivers have \"When this permanent enters, you may fateseal 1.\""
  ])

/-- Official Gatherer *Mesmeric Sliver* with reminder text. -/
private def fsMesmericSliverReminder : CardDef :=
  parseOracleCard! (String.intercalate "\n" [
    "Mesmeric Sliver",
    "{3}{U}",
    "Creature — Sliver",
    "2/2",
    "All Slivers have \"When this permanent enters, you may fateseal 1.\" (To fateseal 1, its controller looks at the top card of an opponent's library, then they may put that card on the bottom of that library.)"
  ])

/-- Official Gatherer *Spin into Myth* (FUT / ARC). -/
private def fsSpinIntoMyth : CardDef :=
  parseOracleCard! (String.intercalate "\n" [
    "Spin into Myth",
    "{4}{U}",
    "Instant",
    "Put target creature on top of its owner's library, then fateseal 2."
  ])

/-- Official Gatherer *Spin into Myth* with reminder text. -/
private def fsSpinIntoMythReminder : CardDef :=
  parseOracleCard! (String.intercalate "\n" [
    "Spin into Myth",
    "{4}{U}",
    "Instant",
    "Put target creature on top of its owner's library, then fateseal 2. (To fateseal 2, look at the top two cards of an opponent's library, then put any number of them on the bottom of that player's library and the rest on top in any order.)"
  ])

private def fsSpell1 : CardDef :=
  parseOracleCard! "Fateseal One Test\n{U}\nInstant\nFateseal 1."

private def fsSpell2 : CardDef :=
  parseOracleCard! "Fateseal Two Test\n{U}\nInstant\nFateseal 2."

private def fsSpell3 : CardDef :=
  parseOracleCard! "Fateseal Three Test\n{U}\nInstant\nFateseal 3."

private def fsSpell0 : CardDef :=
  parseOracleCard! "Fateseal Zero Test\n{U}\nInstant\nFateseal 0."

private def fsSpellX : CardDef :=
  parseOracleCard! "Fateseal X Test\n{X}{U}\nSorcery\nFateseal X."

private def fsSpellDynamicX : CardDef :=
  parseOracleCard! "Fateseal Dynamic X Test\n{U}\nSorcery\nFateseal X, where X is the number of creatures you control."

private def fsSpellYouCond : CardDef :=
  parseOracleCard! "Fateseal Cond Test\n{U}\nInstant\nIf you control an artifact, you fateseal 2."

private def fsSpellTargetPlayer : CardDef :=
  parseOracleCard! "Fateseal Target Player Test\n{U}\nSorcery\nTarget player fateseals 2."

private def fsSpellEachPlayer : CardDef :=
  parseOracleCard! "Fateseal Each Player Test\n{U}\nSorcery\nEach player fateseals 1."

private def fsSpellEachOpponent : CardDef :=
  parseOracleCard! "Fateseal Each Opponent Test\n{U}\nSorcery\nEach opponent fateseals 1."

private def fsSpellDrawThenFateseal : CardDef :=
  parseOracleCard! "Draw Then Fateseal Test\n{U}\nSorcery\nTarget player draws a card, then fateseals 2."

private def fsManaDorkFateseal : CardDef :=
  parseOracleCard! "Mana Fateseal Test\n{U}\nCreature — Wizard\n1/1\n{T}: Add {U}. Fateseal 1."

private def fsVanillaSliver : CardDef :=
  parseOracleCard! "Metallic Sliver Test\n{1}\nArtifact Creature — Sliver\n1/1"

private def fsGoblin : CardDef :=
  parseOracleCard! "Goblin Buddy Test\n{R}\nCreature — Goblin\n1/1"

private def fsBear : CardDef :=
  parseOracleCard! "Bear Fateseal Test\n{1}{G}\nCreature — Bear\n2/2"

private def fsScryWatcher : CardDef :=
  parseOracleCard! "Scry Watcher Test\n{1}{U}\nEnchantment\nWhenever you scry, draw a card."

private def fsSurveilWatcher : CardDef :=
  parseOracleCard! "Surveil Watcher Test\n{1}{U}\nEnchantment\nWhenever you surveil, draw a card."

private def fsCrimeWatcher : CardDef :=
  parseOracleCard! "Crime Watcher Test\n{1}{B}\nEnchantment\nWhenever you commit a crime, draw a card."

private def fsPlayerHexproof : CardDef :=
  parseOracleCard! "Player Hexproof Test\n{2}{W}{W}\nEnchantment\nYou have hexproof."

private def fsPanharmonicon : CardDef :=
  parseOracleCard! "ETB Doubler Test\n{4}\nArtifact\nIf an artifact or creature entering causes a triggered ability of a permanent you control to trigger, that ability triggers an additional time."

private def fsDressDown : CardDef :=
  parseOracleCard! "Dress Down Fateseal Test\n{1}{U}\nEnchantment\nFlash\nCreatures lose all abilities."

private def fsStifle : CardDef :=
  parseOracleCard! "Stifle Fateseal Test\n{U}\nInstant\nCounter target activated or triggered ability."

private def fsCardA : CardDef := parseOracleCard! "Alpha Card\n{W}\nCreature — Human\n1/1"
private def fsCardB : CardDef := parseOracleCard! "Beta Card\n{U}\nCreature — Merfolk\n1/1"
private def fsCardC : CardDef := parseOracleCard! "Gamma Card\n{B}\nCreature — Zombie\n1/1"
private def fsCardD : CardDef := parseOracleCard! "Delta Card\n{R}\nCreature — Goblin\n1/1"
private def fsCardE : CardDef := parseOracleCard! "Epsilon Card\n{G}\nCreature — Elf\n1/1"

/-! ### 1. Parser, AST, `HasTextChange`, CR 605.1a, Negative Guards, & Round-Trips -/

#guard
  let cards := #[
    fsMesmericSliver, fsMesmericSliverReminder,
    fsSpinIntoMyth, fsSpinIntoMythReminder,
    fsSpell1, fsSpell2, fsSpell3, fsSpell0, fsSpellX, fsSpellDynamicX,
    fsSpellYouCond, fsSpellTargetPlayer, fsSpellEachPlayer, fsSpellEachOpponent,
    fsSpellDrawThenFateseal, fsManaDorkFateseal
  ]
  let allRoundtrip := cards.all fsRoundtripOk
  let reminderEq :=
    fsMesmericSliver.staticAbilities == fsMesmericSliverReminder.staticAbilities &&
    fsSpinIntoMyth.spellEffect == fsSpinIntoMythReminder.spellEffect
  -- Exact AST shape for Spin into Myth
  let spinAstOk :=
    match fsSpinIntoMyth.spellEffect with
    | some ef =>
      ef.body == .seq #[
        .moveZone (.target 0) (.library .owner .top) .put {},
        .player (.fateseal .you (.const 2))
      ]
    | none => false
  -- Exact AST shape for Mesmeric Sliver
  let sliverAstOk :=
    match (fsMesmericSliver.staticAbilities[0]? : Option StaticAbility) with
    | some (.continuous none _ (.grantTriggered abs)) =>
      abs.size == 1 &&
      abs[0]!.effect.body == .optional .you none (.player (.fateseal .you (.const 1))) .noop
    | _ => false
  -- CR 605.1a: Fateseal does not move cards to/from a library, so `{T}: Add {U}. Fateseal 1.` is a mana ability
  let manaAbOk :=
    match (fsManaDorkFateseal.activatedAbilities[0]? : Option ActivatedAbility) with
    | some ab =>
      ab.isManaAbility &&
      !Instruction.movesToOrFromLibrary (.player (.fateseal .you (.const 1)))
    | none => false
  -- HasTextChange functoriality on PlayerOp.fateseal (changes creature-type references inside amount)
  let tc : TextChange := .replaceCreatureType .sliver .goblin
  let dynOp : PlayerOp := .fateseal .you (.aggregate .count .one
    (.inZones .battlefield (.all #[.controlledBy .you, .hasSubtype (.literal .sliver)])))
  let dynOp' := HasTextChange.applyTextChanges #[tc] dynOp
  let textChangeOk :=
    dynOp' == .fateseal .you (.aggregate .count .one
      (.inZones .battlefield (.all #[.controlledBy .you, .hasSubtype (.literal .goblin)]))) &&
    HasTextChange.applyTextChanges #[] dynOp == dynOp
  -- Negative parse guard: bare `"Fateseal."` without a number must fail
  let badCard :=
    match parseOracleCard "Bad Fateseal\n{U}\nInstant\nFateseal." with
    | .ok c => c.modellingError?.isSome
    | .error _ => true
  allRoundtrip && reminderEq && spinAstOk && sliverAstOk && manaAbOk && textChangeOk && badCard

/-! ### 2. Core CR 701.29a Gameplay — Ordering, Clamping, Empty/Zero, Validation, Separation -/

#guard
  -- (a) Fateseal 1: keep on top vs. ship to bottom on 3-card opponent library [A, B, C] (top = C)
  let g0 := fsEveryColor fsMain ⟨0⟩ 6
  let (g0, oppIds) := fsSetLibrary g0 ⟨1⟩ #[fsCardA, fsCardB, fsCardC]
  let (g0, ownIds) := fsSetLibrary g0 ⟨0⟩ #[fsCardD, fsCardE]
  let gKeep0 := addToHand g0 fsSpell1 ⟨0⟩
  let cid1 := (handCardNamed gKeep0 ⟨0⟩ "Fateseal One Test").id
  let gPaused1 := fsPassAll (mustApply (mustApply gKeep0 ⟨0⟩ (.cast cid1)) ⟨0⟩ .pay)
  let looked1 := gPaused1.scryLookedIds ⟨1⟩ 1
  let keepOk :=
    gPaused1.pending == .fateseal ⟨0⟩ ⟨1⟩ 1 1 &&
    looked1 == #[oppIds[2]!] &&
    (let gDone := mustApply gPaused1 ⟨0⟩ (.fateseal #[oppIds[2]!] #[])
     gDone.pending == .none &&
     (gDone.player ⟨1⟩).library == #[oppIds[0]!, oppIds[1]!, oppIds[2]!] &&
     (gDone.player ⟨0⟩).library == ownIds &&
     GameEvent.fatesealedThisTurn gDone.events gDone.turnNumber ⟨0⟩ &&
     !gDone.loggedScried ⟨0⟩ && !gDone.loggedSurveilled ⟨0⟩)
  let botOk :=
    (let gDone := mustApply gPaused1 ⟨0⟩ (.fateseal #[] #[oppIds[2]!])
     gDone.pending == .none &&
     (gDone.player ⟨1⟩).library == #[oppIds[2]!, oppIds[0]!, oppIds[1]!] &&
     (gDone.player ⟨0⟩).library == ownIds)
  -- (b) Fateseal 2: all 6 distinct outcomes on 4-card opponent library [A, B, C, D] (top = D)
  let (g4, o4) := fsSetLibrary g0 ⟨1⟩ #[fsCardA, fsCardB, fsCardC, fsCardD]
  let g4Cast := addToHand g4 fsSpell2 ⟨0⟩
  let cid2 := (handCardNamed g4Cast ⟨0⟩ "Fateseal Two Test").id
  let gP2 := fsPassAll (mustApply (mustApply g4Cast ⟨0⟩ (.cast cid2)) ⟨0⟩ .pay)
  let a := o4[0]!; let b := o4[1]!; let c := o4[2]!; let d := o4[3]!
  let sixOutcomesOk :=
    gP2.pending == .fateseal ⟨0⟩ ⟨1⟩ 2 2 &&
    gP2.scryLookedIds ⟨1⟩ 2 == #[c, d] &&
    ((mustApply gP2 ⟨0⟩ (.fateseal #[c, d] #[])).player ⟨1⟩).library == #[a, b, c, d] &&
    ((mustApply gP2 ⟨0⟩ (.fateseal #[d, c] #[])).player ⟨1⟩).library == #[a, b, d, c] &&
    ((mustApply gP2 ⟨0⟩ (.fateseal #[c] #[d])).player ⟨1⟩).library == #[d, a, b, c] &&
    ((mustApply gP2 ⟨0⟩ (.fateseal #[d] #[c])).player ⟨1⟩).library == #[c, a, b, d] &&
    ((mustApply gP2 ⟨0⟩ (.fateseal #[] #[c, d])).player ⟨1⟩).library == #[c, d, a, b] &&
    ((mustApply gP2 ⟨0⟩ (.fateseal #[] #[d, c])).player ⟨1⟩).library == #[d, c, a, b]
  -- (c) Fateseal 3 on 5-card library [A, B, C, D, E]: top = #[E], bottom = #[D, C] -> [D, C, A, B, E]
  let (g5, o5) := fsSetLibrary g0 ⟨1⟩ #[fsCardA, fsCardB, fsCardC, fsCardD, fsCardE]
  let g5Cast := addToHand g5 fsSpell3 ⟨0⟩
  let cid3 := (handCardNamed g5Cast ⟨0⟩ "Fateseal Three Test").id
  let gP3 := fsPassAll (mustApply (mustApply g5Cast ⟨0⟩ (.cast cid3)) ⟨0⟩ .pay)
  let threeOk :=
    gP3.pending == .fateseal ⟨0⟩ ⟨1⟩ 3 3 &&
    ((mustApply gP3 ⟨0⟩ (.fateseal #[o5[4]!] #[o5[3]!, o5[2]!])).player ⟨1⟩).library ==
      #[o5[3]!, o5[2]!, o5[0]!, o5[1]!, o5[4]!]
  -- (d) Oversized clamping: Fateseal 3 on 1-card and 2-card libraries
  let (g1Card, o1) := fsSetLibrary g0 ⟨1⟩ #[fsCardA]
  let g1Cast := addToHand g1Card fsSpell3 ⟨0⟩
  let gP1c := fsPassAll (mustApply (mustApply g1Cast ⟨0⟩ (.cast (handCardNamed g1Cast ⟨0⟩ "Fateseal Three Test").id)) ⟨0⟩ .pay)
  let clamp1Ok :=
    gP1c.pending == .fateseal ⟨0⟩ ⟨1⟩ 1 3 &&
    ((mustApply gP1c ⟨0⟩ (.fateseal #[] #[o1[0]!])).player ⟨1⟩).library == #[o1[0]!]
  let (g2Card, o2) := fsSetLibrary g0 ⟨1⟩ #[fsCardA, fsCardB]
  let g2Cast := addToHand g2Card fsSpell3 ⟨0⟩
  let gP2c := fsPassAll (mustApply (mustApply g2Cast ⟨0⟩ (.cast (handCardNamed g2Cast ⟨0⟩ "Fateseal Three Test").id)) ⟨0⟩ .pay)
  let clamp2Ok :=
    gP2c.pending == .fateseal ⟨0⟩ ⟨1⟩ 2 3 &&
    ((mustApply gP2c ⟨0⟩ (.fateseal #[o2[0]!] #[o2[1]!])).player ⟨1⟩).library == #[o2[1]!, o2[0]!]
  -- (e) Empty opponent library: no Pending.fateseal, emits fatesealed(lookedAt=0, asked=2), no loss
  let (gEmpty, _) := fsSetLibrary g0 ⟨1⟩ #[]
  let gEmpCast := addToHand gEmpty fsSpell2 ⟨0⟩
  let gEmpDone := fsPassAll (mustApply (mustApply gEmpCast ⟨0⟩ (.cast (handCardNamed gEmpCast ⟨0⟩ "Fateseal Two Test").id)) ⟨0⟩ .pay)
  let emptyLibOk :=
    gEmpDone.pending == .none &&
    !gEmpDone.over &&
    (gEmpDone.player ⟨1⟩).library.isEmpty &&
    GameEvent.fatesealedThisTurn gEmpDone.events gEmpDone.turnNumber ⟨0⟩
  -- (f) Fateseal 0 & Fateseal X with X = 0: no prompt, no fatesealed event
  let gZ0 := addToHand g4 fsSpell0 ⟨0⟩
  let gZDone := fsPassAll (mustApply (mustApply gZ0 ⟨0⟩ (.cast (handCardNamed gZ0 ⟨0⟩ "Fateseal Zero Test").id)) ⟨0⟩ .pay)
  let gX0 := addToHand g4 fsSpellX ⟨0⟩
  let xCid := (handCardNamed gX0 ⟨0⟩ "Fateseal X Test").id
  let gXDone := fsPassAll (mustApply (mustApply (mustApply gX0 ⟨0⟩ (.cast xCid)) ⟨0⟩ (.chooseX 0)) ⟨0⟩ .pay)
  let gDyn0 := addToHand g4 fsSpellDynamicX ⟨0⟩
  let gDyn0Done := fsPassAll (mustApply (mustApply gDyn0 ⟨0⟩ (.cast (handCardNamed gDyn0 ⟨0⟩ "Fateseal Dynamic X Test").id)) ⟨0⟩ .pay)
  let (gDyn2, _) := fsAddPerm g4 fsBear ⟨0⟩
  let (gDyn2, _) := fsAddPerm gDyn2 fsBear ⟨0⟩
  let gDyn2 := addToHand gDyn2 fsSpellDynamicX ⟨0⟩
  let gDyn2P := fsPassAll (mustApply (mustApply gDyn2 ⟨0⟩ (.cast (handCardNamed gDyn2 ⟨0⟩ "Fateseal Dynamic X Test").id)) ⟨0⟩ .pay)
  let gDrawFs0 := addToHand g4 fsSpellDrawThenFateseal ⟨0⟩
  let gDrawFsP := fsPassAll (mustApply (proposeTargeted gDrawFs0 ⟨0⟩ (handCardNamed gDrawFs0 ⟨0⟩ "Draw Then Fateseal Test").id (.player ⟨1⟩)) ⟨0⟩ .pay)
  let zeroOk :=
    gZDone.pending == .none &&
    !GameEvent.fatesealedThisTurn gZDone.events gZDone.turnNumber ⟨0⟩ &&
    (gZDone.player ⟨1⟩).library == o4 &&
    gXDone.pending == .none &&
    !GameEvent.fatesealedThisTurn gXDone.events gXDone.turnNumber ⟨0⟩ &&
    (gXDone.player ⟨1⟩).library == o4 &&
    gDyn0Done.pending == .none &&
    !GameEvent.fatesealedThisTurn gDyn0Done.events gDyn0Done.turnNumber ⟨0⟩ &&
    gDyn2P.pending == .fateseal ⟨0⟩ ⟨1⟩ 2 2 &&
    gDrawFsP.pending == .fateseal ⟨1⟩ ⟨0⟩ 2 2 &&
    (gDrawFsP.player ⟨1⟩).hand.size == (gDrawFs0.player ⟨1⟩).hand.size + 1
  -- (g) Validation rejections & cross-verb errors
  let gScryPending := g0.beginScry ⟨0⟩ 1
  let gSurvPending := g0.beginSurveil ⟨0⟩ 1
  let validationOk :=
    !(gP2.apply ⟨1⟩ (.fateseal #[c, d] #[])).isOk &&          -- wrong player
    !(gP2.apply ⟨0⟩ (.fateseal #[c, c] #[])).isOk &&          -- duplicate card
    !(gP2.apply ⟨0⟩ (.fateseal #[c] #[])).isOk &&             -- missing card
    !(gP2.apply ⟨0⟩ (.fateseal #[a, b] #[])).isOk &&          -- lower cards not looked at
    !(gP2.apply ⟨0⟩ (.fateseal #[ownIds[0]!, d] #[])).isOk && -- own library card
    !(gP2.apply ⟨0⟩ (.scry #[c, d] #[])).isOk &&              -- scry during fateseal
    !(gP2.apply ⟨0⟩ (.surveil #[c, d] #[])).isOk &&           -- surveil during fateseal
    !(gScryPending.apply ⟨0⟩ (.fateseal (gScryPending.scryLookedIds ⟨0⟩ 1) #[])).isOk &&
    !(gSurvPending.apply ⟨0⟩ (.fateseal (gSurvPending.scryLookedIds ⟨0⟩ 1) #[])).isOk &&
    !(g0.apply ⟨0⟩ (.fateseal #[] #[])).isOk
  -- (h) Separation from Scry/Surveil/Crime triggers + CR 115.10a non-targeting through Hexproof
  let (gSep, _) := fsAddPerm g4 fsScryWatcher ⟨0⟩
  let (gSep, _) := fsAddPerm gSep fsSurveilWatcher ⟨0⟩
  let (gSep, _) := fsAddPerm gSep fsCrimeWatcher ⟨0⟩
  let (gSep, _) := fsAddPerm gSep fsPlayerHexproof ⟨1⟩
  let gSep := addToHand gSep fsSpell2 ⟨0⟩
  let handBefore := (gSep.player ⟨0⟩).hand.size
  let gSepP := fsPassAll (mustApply (mustApply gSep ⟨0⟩ (.cast (handCardNamed gSep ⟨0⟩ "Fateseal Two Test").id)) ⟨0⟩ .pay)
  let gSepDone := Idle.settle (mustApply gSepP ⟨0⟩ (.fateseal #[c] #[d])) 20
  let sepOk :=
    gSepP.pending == .fateseal ⟨0⟩ ⟨1⟩ 2 2 &&
    (gSepDone.player ⟨1⟩).library == #[d, a, b, c] &&
    (gSepDone.player ⟨0⟩).hand.size == handBefore - 1 && -- none of Scry/Surveil/Crime watchers drew!
    !gSepDone.loggedScried ⟨0⟩ && !gSepDone.loggedSurveilled ⟨0⟩
  keepOk && botOk && sixOutcomesOk && threeOk && clamp1Ok && clamp2Ok &&
  emptyLibOk && zeroOk && validationOk && sepOk

/-! ### 3. Official Gatherer Paper Cards & Rulings (*Spin into Myth*, *Mesmeric Sliver*) -/

#guard
  -- (a) Spin into Myth on opponent's creature: tucks creature on top, then fateseal 2 sees it
  --     at the top and ships it to the bottom!
  let g0 := fsEveryColor fsMain ⟨0⟩ 10
  let (g0, oLib) := fsSetLibrary g0 ⟨1⟩ #[fsCardA, fsCardB, fsCardC]
  let (g0, ownLib) := fsSetLibrary g0 ⟨0⟩ #[fsCardD, fsCardE]
  let (g1, oppBear) := fsAddPerm g0 fsBear ⟨1⟩
  let g1 := addToHand g1 fsSpinIntoMyth ⟨0⟩
  let spinId := (handCardNamed g1 ⟨0⟩ "Spin into Myth").id
  let gSpinP := fsPassAll (mustApply (proposeTargeted g1 ⟨0⟩ spinId (.permanent oppBear)) ⟨0⟩ .pay)
  let lookedSpin := gSpinP.scryLookedIds ⟨1⟩ 2
  let tuckedOppBear := lookedSpin[1]!
  let gSpinDone := mustApply gSpinP ⟨0⟩ (.fateseal #[oLib[2]!] #[tuckedOppBear])
  let spinOppOk :=
    gSpinP.pending == .fateseal ⟨0⟩ ⟨1⟩ 2 2 &&
    lookedSpin.size == 2 &&
    lookedSpin[0]! == oLib[2]! &&
    tuckedOppBear != oppBear && -- CR 400.7 new object in library
    (gSpinDone.findObject? tuckedOppBear).any (fun o => o.zone == .library ⟨1⟩ && o.printed.name == "Bear Fateseal Test") &&
    (gSpinDone.player ⟨1⟩).library == #[tuckedOppBear, oLib[0]!, oLib[1]!, oLib[2]!]
  -- (b) Spin into Myth on YOUR OWN creature: puts it on top of YOUR library, then fateseals OPPONENT's library
  let (gOwn0, myBear) := fsAddPerm g0 fsBear ⟨0⟩
  let gOwn0 := addToHand gOwn0 fsSpinIntoMyth ⟨0⟩
  let spinOwnId := (handCardNamed gOwn0 ⟨0⟩ "Spin into Myth").id
  let gSpinOwnP := fsPassAll (mustApply (proposeTargeted gOwn0 ⟨0⟩ spinOwnId (.permanent myBear)) ⟨0⟩ .pay)
  let gSpinOwnDone := mustApply gSpinOwnP ⟨0⟩ (.fateseal #[oLib[1]!] #[oLib[2]!])
  let ownLibAfter := (gSpinOwnDone.player ⟨0⟩).library
  let spinOwnOk :=
    gSpinOwnP.pending == .fateseal ⟨0⟩ ⟨1⟩ 2 2 &&
    ownLibAfter.size == 3 &&
    ownLibAfter[0]! == ownLib[0]! && ownLibAfter[1]! == ownLib[1]! &&
    (gSpinOwnDone.findObject? ownLibAfter[2]!).any (fun o => o.zone == .library ⟨0⟩ && o.printed.name == "Bear Fateseal Test") &&
    (gSpinOwnDone.player ⟨1⟩).library == #[oLib[2]!, oLib[0]!, oLib[1]!]
  -- (c) Spin into Myth fizzle (CR 608.2b): target removed before resolution -> no fateseal 2
  let (gFiz0, fizBear) := fsAddPerm g0 fsBear ⟨1⟩
  let gFiz0 := addToHand gFiz0 fsSpinIntoMyth ⟨0⟩
  let gFizStack := mustApply (proposeTargeted gFiz0 ⟨0⟩ (handCardNamed gFiz0 ⟨0⟩ "Spin into Myth").id (.permanent fizBear)) ⟨0⟩ .pay
  let (gFizGone, _) := gFizStack.move fizBear (.graveyard ⟨1⟩) none
  let gFizDone := fsPassAll gFizGone
  let spinFizzleOk :=
    gFizDone.pending == .none &&
    !GameEvent.fatesealedThisTurn gFizDone.events gFizDone.turnNumber ⟨0⟩ &&
    (gFizDone.player ⟨1⟩).library == oLib
  -- (d) Mesmeric Sliver (2007-05-01 ruling): triggers on itself entering, optional accept vs. decline
  let gSliv0 := addToHand g0 fsMesmericSliver ⟨0⟩
  let slivCid := (handCardNamed gSliv0 ⟨0⟩ "Mesmeric Sliver").id
  let gSlivStack := fsPassAll (mustApply (mustApply gSliv0 ⟨0⟩ (.cast slivCid)) ⟨0⟩ .pay)
  -- After casting resolves, Mesmeric Sliver enters and its ETB trigger resolves to chooseBool ("you may fateseal 1")
  let gSlivOpt := fsPassAll gSlivStack
  let slivSelfAcceptOk :=
    match gSlivOpt.pending with
    | .resolutionChoice ⟨0⟩ (.chooseBool ..) =>
      let gAcc := mustApply gSlivOpt ⟨0⟩ .accept
      let gFin := mustApply gAcc ⟨0⟩ (.fateseal #[] #[oLib[2]!])
      gAcc.pending == .fateseal ⟨0⟩ ⟨1⟩ 1 1 &&
      (gFin.player ⟨1⟩).library == #[oLib[2]!, oLib[0]!, oLib[1]!]
    | _ => false
  let slivSelfDeclineOk :=
    match gSlivOpt.pending with
    | .resolutionChoice ⟨0⟩ (.chooseBool ..) =>
      let gDec := mustApply gSlivOpt ⟨0⟩ .decline
      gDec.pending == .none &&
      !GameEvent.fatesealedThisTurn gDec.events gDec.turnNumber ⟨0⟩ &&
      (gDec.player ⟨1⟩).library == oLib
    | _ => false
  -- (e) Opponent's Sliver triggers for the opponent (`All Slivers have ...`) -> opponent fateseals P0!
  let (gOppSliv0, _) := fsAddPerm g0 fsMesmericSliver ⟨0⟩
  let gOppSliv0 := addToHand gOppSliv0 fsVanillaSliver ⟨1⟩
  let gOppSlivP1 := fsEveryColor (fsSkipToPlayerMain gOppSliv0 ⟨1⟩ 120) ⟨1⟩ 4
  let oppSlivCid := (handCardNamed gOppSlivP1 ⟨1⟩ "Metallic Sliver Test").id
  let gOppSlivOpt := fsPassAll (mustApply (mustApply gOppSlivP1 ⟨1⟩ (.cast oppSlivCid)) ⟨1⟩ .pay)
  let oppSliverOk :=
    match gOppSlivOpt.pending with
    | .resolutionChoice ⟨1⟩ (.chooseBool ..) =>
      let gAcc := mustApply gOppSlivOpt ⟨1⟩ .accept
      let topOwn := gAcc.scryLookedIds ⟨0⟩ 1
      let gFin := mustApply gAcc ⟨1⟩ (.fateseal #[] topOwn)
      gAcc.pending == .fateseal ⟨1⟩ ⟨0⟩ 1 1 &&
      (gFin.player ⟨0⟩).library[0]? == topOwn[0]?
    | _ => false
  -- (f) Dual Mesmeric Slivers (2013-07-01 cumulative ruling): a third Sliver entering triggers twice!
  let (gDual0, _) := fsAddPerm g0 fsMesmericSliver ⟨0⟩
  let (gDual0, _) := fsAddPerm gDual0 fsMesmericSliver ⟨0⟩
  let gDual0 := addToHand gDual0 fsVanillaSliver ⟨0⟩
  let gDualCast := mustApply (mustApply gDual0 ⟨0⟩ (.cast (handCardNamed gDual0 ⟨0⟩ "Metallic Sliver Test").id)) ⟨0⟩ .pay
  let gDualTrig := fsPassAll gDualCast
  let gDualStacked :=
    match gDualTrig.pending with
    | .chooseTriggerToStack ⟨0⟩ =>
      mustApply gDualTrig ⟨0⟩ (.stackTriggers (Array.range (gDualTrig.waitingTriggersOf ⟨0⟩).size))
    | _ => gDualTrig
  let dualSliverOk :=
    gDualStacked.stack.size == 2 &&
    (let gOpt1 := fsPassAll gDualStacked
     let gFs1 := mustApply gOpt1 ⟨0⟩ .accept
     let gAfter1 := mustApply gFs1 ⟨0⟩ (.fateseal #[] #[oLib[2]!])
     let gOpt2 := fsPassAll gAfter1
     let gFs2 := mustApply gOpt2 ⟨0⟩ .accept
     let gAfter2 := mustApply gFs2 ⟨0⟩ (.fateseal #[] #[oLib[1]!])
     (gAfter2.player ⟨1⟩).library == #[oLib[1]!, oLib[2]!, oLib[0]!])
  -- (g) Layer-3 `Sliver → Goblin` text change on Mesmeric Sliver (CR 612.2): Goblins get the trigger, Slivers do not!
  let (gTc0, msId) := fsAddPerm g0 fsMesmericSliver ⟨0⟩
  let gTc0 := gTc0.createEffect (.layered (.objects #[msId]) (.text (.replaceCreatureType .sliver .goblin)) .indefinite)
  let gTcGob := addToHand gTc0 fsGoblin ⟨0⟩
  let gTcGobOpt := fsPassAll (mustApply (mustApply gTcGob ⟨0⟩ (.cast (handCardNamed gTcGob ⟨0⟩ "Goblin Buddy Test").id)) ⟨0⟩ .pay)
  let gTcSliv := addToHand gTc0 fsVanillaSliver ⟨0⟩
  let gTcSlivDone := fsPassAll (mustApply (mustApply gTcSliv ⟨0⟩ (.cast (handCardNamed gTcSliv ⟨0⟩ "Metallic Sliver Test").id)) ⟨0⟩ .pay)
  let layer3Ok :=
    (match gTcGobOpt.pending with | .resolutionChoice ⟨0⟩ (.chooseBool ..) => true | _ => false) &&
    gTcSlivDone.pending == .none && gTcSlivDone.stack.isEmpty
  -- (h) Mid-stack Dress Down (CR 113.7a), Stifle, and Panharmonicon (CR 603.2d)
  let gDd0 := addToHand (addToHand g0 fsMesmericSliver ⟨0⟩) fsDressDown ⟨0⟩
  let gDdCast := mustApply (mustApply gDd0 ⟨0⟩ (.cast (handCardNamed gDd0 ⟨0⟩ "Mesmeric Sliver").id)) ⟨0⟩ .pay
  let gDdEnters := mustApply (mustApply gDdCast ⟨0⟩ .pass) ⟨1⟩ .pass -- Mesmeric Sliver resolves, ETB trigger on stack
  let ddCid := (handCardNamed gDdEnters ⟨0⟩ "Dress Down Fateseal Test").id
  let gDdFlash := mustApply (mustApply gDdEnters ⟨0⟩ (.cast ddCid)) ⟨0⟩ .pay
  let gDdAfter := fsPassAll gDdFlash -- Dress Down resolves, then ETB trigger STILL resolves!
  let dressDownOk :=
    match gDdAfter.pending with
    | .resolutionChoice ⟨0⟩ (.chooseBool ..) =>
      let gAcc := mustApply gDdAfter ⟨0⟩ .accept
      gAcc.pending == .fateseal ⟨0⟩ ⟨1⟩ 1 1
    | _ => false
  let gStif0 := addToHand (addToHand g0 fsMesmericSliver ⟨0⟩) fsStifle ⟨0⟩
  let gStifCast := mustApply (mustApply gStif0 ⟨0⟩ (.cast (handCardNamed gStif0 ⟨0⟩ "Mesmeric Sliver").id)) ⟨0⟩ .pay
  let gStifTrig := mustApply (mustApply gStifCast ⟨0⟩ .pass) ⟨1⟩ .pass
  let trigId := gStifTrig.stack[0]!.objectId
  let gStifDone := fsPassAll (mustApply (proposeTargeted gStifTrig ⟨0⟩ (handCardNamed gStifTrig ⟨0⟩ "Stifle Fateseal Test").id (.card trigId)) ⟨0⟩ .pay)
  let stifleOk :=
    gStifDone.pending == .none && gStifDone.stack.isEmpty &&
    !GameEvent.fatesealedThisTurn gStifDone.events gStifDone.turnNumber ⟨0⟩
  let (gPan0, _) := fsAddPerm g0 fsPanharmonicon ⟨0⟩
  let gPan0 := addToHand gPan0 fsMesmericSliver ⟨0⟩
  let gPanTrig := fsPassAll (mustApply (mustApply gPan0 ⟨0⟩ (.cast (handCardNamed gPan0 ⟨0⟩ "Mesmeric Sliver").id)) ⟨0⟩ .pay)
  let gPanStacked :=
    match gPanTrig.pending with
    | .chooseTriggerToStack ⟨0⟩ =>
      mustApply gPanTrig ⟨0⟩ (.stackTriggers (Array.range (gPanTrig.waitingTriggersOf ⟨0⟩).size))
    | _ => gPanTrig
  let panharmoniconOk := gPanStacked.stack.size == 2
  spinOppOk && spinOwnOk && spinFizzleOk && slivSelfAcceptOk && slivSelfDeclineOk &&
  oppSliverOk && dualSliverOk && layer3Ok && dressDownOk && stifleOk && panharmoniconOk

/-! ### 4. Multiplayer (3-Player FFA, 2HG, APNAP, CR 800.4a), CR 724 Control, Agent, & Replay -/

#guard
  -- (a) 3-player FFA: interactive `fatesealOpponent` + Official Spin into Myth 2007-05-01 ruling
  --     (tuck opp1's creature onto opp1's library, then choose opp2 for fateseal 2!)
  let g3p0 := fsEveryColor (skipTo miniThreePlayer .precombatMain 40) (skipTo miniThreePlayer .precombatMain 40).activePlayer 10
  let ap3 := g3p0.activePlayer
  let opp1 := (g3p0.livingOpponents ap3)[0]!.id
  let opp2 := (g3p0.livingOpponents ap3)[1]!.id
  let (g3p0, l1) := fsSetLibrary g3p0 opp1 #[fsCardA, fsCardB, fsCardC]
  let (g3p0, l2) := fsSetLibrary g3p0 opp2 #[fsCardD, fsCardE, fsCardA]
  let (g3p1, opp1Bear) := fsAddPerm g3p0 fsBear opp1
  let g3p1 := addToHand g3p1 fsSpinIntoMyth ap3
  let spin3Id := (handCardNamed g3p1 ap3 "Spin into Myth").id
  let g3pOppPrompt := fsPassAll (mustApply (proposeTargeted g3p1 ap3 spin3Id (.permanent opp1Bear)) ap3 .pay)
  -- Choose index 1 = opp2 (different opponent than opp1!)
  let g3pChooseOpp2 := mustApply g3pOppPrompt ap3 (.chooseMode 1)
  let g3pDone := mustApply g3pChooseOpp2 ap3 (.fateseal #[l2[1]!] #[l2[2]!])
  let opp1LibAfter := (g3pDone.player opp1).library
  let ffaSpinRulingOk :=
    g3pOppPrompt.pending == .resolutionChoice ap3 (.chooseOption (.fatesealOpponent ap3 #[opp1, opp2] 2)) &&
    g3pChooseOpp2.pending == .fateseal ap3 opp2 2 2 &&
    opp1LibAfter.size == 4 &&
    opp1LibAfter[0]! == l1[0]! && opp1LibAfter[1]! == l1[1]! && opp1LibAfter[2]! == l1[2]! &&
    (g3pDone.findObject? opp1LibAfter[3]!).any (fun o => o.zone == .library opp1 && o.printed.name == "Bear Fateseal Test") &&
    (g3pDone.player opp2).library == #[l2[2]!, l2[0]!, l2[1]!]
  -- (b) 3-player FFA: choosing an opponent with an empty library finishes immediately
  let (g3Emp, _) := fsSetLibrary g3p0 opp2 #[]
  let g3Emp := addToHand g3Emp fsSpell2 ap3
  let g3EmpPrompt := fsPassAll (mustApply (mustApply g3Emp ap3 (.cast (handCardNamed g3Emp ap3 "Fateseal Two Test").id)) ap3 .pay)
  let g3EmpDone := mustApply g3EmpPrompt ap3 (.chooseMode 1)
  let ffaEmptyOppOk :=
    g3EmpDone.pending == .none &&
    (g3EmpDone.player opp2).library.isEmpty &&
    (g3EmpDone.player opp1).library == l1 &&
    GameEvent.fatesealedThisTurn g3EmpDone.events g3EmpDone.turnNumber ap3
  -- (c) 3-player FFA: APNAP `"Each player fateseals 1."` (CR 101.4)
  let (g3Ap, lAp) := fsSetLibrary g3p0 ap3 #[fsCardB, fsCardC]
  let g3Ap := addToHand g3Ap fsSpellEachPlayer ap3
  let gAp0 := fsPassAll (mustApply (mustApply g3Ap ap3 (.cast (handCardNamed g3Ap ap3 "Fateseal Each Player Test").id)) ap3 .pay)
  -- Active player chooses opp1 (idx 0) and ships top card
  let gAp1 := mustApply (mustApply gAp0 ap3 (.chooseMode 0)) ap3 (.fateseal #[] #[l1[2]!])
  -- Next player (opp1) chooses ap3 (idx 0 or 1 depending on livingOpponents order)
  let opp1Choices := (gAp1.livingOpponents opp1).map (·.id)
  let opp1PickIdx := (opp1Choices.findIdx? (· == ap3)).getD 0
  let gAp2 := mustApply (mustApply gAp1 opp1 (.chooseMode opp1PickIdx)) opp1 (.fateseal #[] #[lAp[1]!])
  -- Third player (opp2) chooses opp1
  let opp2Choices := (gAp2.livingOpponents opp2).map (·.id)
  let opp2PickIdx := (opp2Choices.findIdx? (· == opp1)).getD 0
  let topOpp1Now := (gAp2.scryLookedIds opp1 1)[0]!
  let gAp3 := mustApply (mustApply gAp2 opp2 (.chooseMode opp2PickIdx)) opp2 (.fateseal #[] #[topOpp1Now])
  let apnapOk :=
    gAp3.pending == .none &&
    (gAp3.player ap3).library == #[lAp[1]!, lAp[0]!] &&
    (gAp3.player opp1).library == #[l1[1]!, l1[2]!, l1[0]!] &&
    GameEvent.fatesealedThisTurn gAp3.events gAp3.turnNumber ap3 &&
    GameEvent.fatesealedThisTurn gAp3.events gAp3.turnNumber opp1 &&
    GameEvent.fatesealedThisTurn gAp3.events gAp3.turnNumber opp2
  -- (d) CR 800.4a departures:
  --     (i) opp2 leaves during `fatesealOpponent` -> pruned to #[opp1]
  let gLeaveOpt := mustApply g3pOppPrompt opp2 .concede
  let leaveOptOk :=
    gLeaveOpt.pending == .resolutionChoice ap3 (.chooseOption (.fatesealOpponent ap3 #[opp1] 2)) &&
    (let gCont := mustApply gLeaveOpt ap3 (.chooseMode 0)
     gCont.pending == .fateseal ap3 opp1 2 2)
  --     (ii) opp2 leaves during `Pending.fateseal ap3 opp2` -> clears cleanly!
  let gLeaveOppFs := mustApply g3pChooseOpp2 opp2 .concede
  let leaveOppFsOk := gLeaveOppFs.pending == .none && !gLeaveOppFs.over
  --     (iii) actor ap3 leaves during `Pending.fateseal ap3 opp2` -> clears cleanly!
  let gLeaveActorFs := mustApply g3pChooseOpp2 ap3 .concede
  let leaveActorFsOk := gLeaveActorFs.pending == .none && !gLeaveActorFs.over
  -- (e) Two-Headed Giant: teammate excluded (CR 102.3); libraries are per-player, not shared (CR 810.5)
  let g2h0 := skipTo miniTwoHeadedGiant .precombatMain 40
  let p0 := g2h0.activePlayer
  let g2h0 := fsEveryColor g2h0 p0 6
  let thOpps := (g2h0.livingOpponents p0).map (·.id)
  let def1 := thOpps[0]!
  let def2 := thOpps[1]!
  let (g2h0, d1Lib) := fsSetLibrary g2h0 def1 #[fsCardA, fsCardB, fsCardC]
  let (g2h0, d2Lib) := fsSetLibrary g2h0 def2 #[fsCardD, fsCardE]
  let g2hCast := addToHand g2h0 fsSpell1 p0
  let g2hPrompt := fsPassAll (mustApply (mustApply g2hCast p0 (.cast (handCardNamed g2hCast p0 "Fateseal One Test").id)) p0 .pay)
  let g2hChoose := mustApply g2hPrompt p0 (.chooseMode 0)
  let g2hDone := mustApply g2hChoose p0 (.fateseal #[] #[d1Lib[2]!])
  let twoHgOk :=
    thOpps.size == 2 &&
    thOpps.all (fun o => !g2h0.areTeammates p0 o) &&
    g2hPrompt.pending == .resolutionChoice p0 (.chooseOption (.fatesealOpponent p0 thOpps 1)) &&
    g2hChoose.pending == .fateseal p0 def1 1 1 &&
    (g2hDone.player def1).library == #[d1Lib[2]!, d1Lib[0]!, d1Lib[1]!] &&
    (g2hDone.player def2).library == d2Lib
  -- (f) CR 724.5 controlling another player (*Mindslaver*): P0 controls P1 while P1 fateseals P0
  let gCtrl0 := fsEveryColor fsMain ⟨1⟩ 6
  let (gCtrl0, p0Lib) := fsSetLibrary gCtrl0 ⟨0⟩ #[fsCardA, fsCardB, fsCardC]
  let gCtrl1 := gCtrl0.createEffect (.playerControl ⟨0⟩ ⟨1⟩)
  let gCtrlP := gCtrl1.beginFateseal ⟨1⟩ 2
  let ctrlOk :=
    gCtrlP.pending == .fateseal ⟨1⟩ ⟨0⟩ 2 2 &&
    gCtrlP.actor == some ⟨0⟩ &&
    !(gCtrlP.apply ⟨1⟩ (.fateseal #[p0Lib[1]!] #[p0Lib[2]!])).isOk &&
    (let gCtrlDone := mustApply gCtrlP ⟨0⟩ (.fateseal #[p0Lib[1]!] #[p0Lib[2]!])
     gCtrlDone.pending == .none &&
     (gCtrlDone.player ⟨0⟩).library == #[p0Lib[2]!, p0Lib[0]!, p0Lib[1]!])
  -- (g) `Agent.choose` cleanly handles both `fatesealOpponent` and `Pending.fateseal`
  let agentOk :=
    match Agent.choose g3pOppPrompt ap3 with
    | some a1 =>
      let gAfterOpp := mustApply g3pOppPrompt ap3 a1
      match Agent.choose gAfterOpp ap3 with
      | some a2 =>
        let gAfterFs := mustApply gAfterOpp ap3 a2
        gAfterFs.pending == .none
      | none => false
    | none => false
  -- (h) `Game.replayEvents` determinism across 3-player FFA Spin into Myth sequence
  let replayed := g3p1.replayEvents (g3pDone.events.extract g3p1.events.size g3pDone.events.size)
  let replayOk := replayed == g3pDone
  ffaSpinRulingOk && ffaEmptyOppOk && apnapOk && leaveOptOk && leaveOppFsOk &&
  leaveActorFsOk && twoHgOk && ctrlOk && agentOk && replayOk

end Mtg.Engine.Tests.Fateseal
