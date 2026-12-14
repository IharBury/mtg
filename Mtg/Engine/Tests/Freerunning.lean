import Mtg.Engine.Catalog
import Mtg.Engine.Game
import Mtg.Engine.Tests.Common

/-!
# Freerunning (CR 702.173)

End-to-end parser, canonical `ToOracle` round-trip, and runtime gameplay tests
covering every aspect of CR 702.173 (`702.173a`) and its cross-CR interactions:
- Parser, AST (`KeywordAbility.freerunning`, `ParamKeywordTag.freerunning`, `Keyword.freerunning`,
  `KeywordAbility.freerunningCosts` / `hasFreerunning`, `CardDef.freerunningCosts` / `hasFreerunning`,
  `CastContextPred.freerunningPaid`, `KeywordAbility.expand`, `KeywordAbility.matchesTag`),
  CR 903.4 Commander color identity (`Deck.keywordColors` / `faceFullColorIdentity`),
  CR 612.2 `HasTextChange` (rewriting color/subtype words inside non-mana costs while keeping
  the keyword's own Assassin/commander rule immune), negative parse guards, and canonical
  `renderFullOracle` structural `BEq CardDef` round-trips across verbatim *Assassin's Creed*
  fixtures (*Brotherhood Ambushers*, *Merciless Harlequin*, *Achilles Davenport*,
  *Distract the Guards*, *Eagle Vision*, *Chain Assassination*, *Restart Sequence*,
  *Escape Detection*, *Monastery Raid*) plus a synthetic *Ezio Auditore da Firenze* static-grant
  fixture and synthetic cost variants
- CR 702.173a combat-damage condition matrix:
  - Unmet before combat damage; met by printed Assassin, Changeling (CR 702.73a / Layer 4 CDA),
    Layer-4-granted Assassin (before vs. after combat damage), non-Assassin commander (CR 903.3),
    stolen opponent's commander under your control, face-down Morph commander (CR 903.3) vs.
    excluded face-down Morph Assassin (CR 708.2a), Clone of Assassin vs. excluded token copy
    of non-Assassin commander (CR 903.3 / 707.2)
  - Excludes non-Assassin non-commander creatures, noncombat ping damage, combat damage dealt
    only to blocking creatures / planeswalkers / battles, fully prevented combat damage (CR 120.8),
    opponent's Assassin/commander damage, and next-turn resets
  - Retains condition across partial prevention (CR 615.7), Infect (0 life lost),
    `lifeTotalCantChange`, later life gain, and post-damage death of the damage-dealing creature
    ("at the time it dealt that damage")
  - First-strike combat damage step immediately unlocks Instant Freerunning (*Chain Assassination*)
    before regular combat damage; timing invariance keeps Sorceries (*Eagle Vision*) restricted to
    main phase + empty stack
- Iconic card replays:
  - *Monastery Raid* (`Freerunning {X}{R}` + `"If this spell's freerunning cost was paid, ..."`):
    normal cast (exiles 2), Freerunning `X = 4` (late `.chooseX`, exiles 4, CR 202.3 stack MV
    remains 3, `GameEvent.castForFreerunning`), Freerunning `X = 0` (`hasGameStatePriorityAction`
    with only `{R}`), CR 707.10 stack copy preserving both `X` and `freerunningPaid`, and CR 107.3b
    resetting printed `{X}` to `0` when casting for a non-`{X}` Freerunning cost
  - *Escape Detection* (`Freerunning—Return a blue creature you control to its owner's hand.`):
    0-mana priority affordability & cost bounce at CR 601.2h, unpayable when no blue creature
    controlled, and legal self-target + CR 608.2b fizzle when bouncing the targeted creature
  - Static Freerunning grant (*Ezio Auditore da Firenze* pattern:
    `"Assassin spells you cast have freerunning {B}{B}."`) + *Achilles Davenport*
    (`Freerunning {U}{B}`): static grant to Assassin spells (not non-Assassins), multiple distinct
    Freerunning costs (`OptionChoiceKind.freerunningCost`), duplicate dedup, and CR 903.8
    Command-Zone casting with `{2}` commander tax on top of Freerunning `{U}{B}`
- Complete non-mana, mixed, `{X}`, & fail-closed CR 118.3 cost coverage:
  pay life, mixed mana+life, pay `X` life, sacrifice, discard, discard entire hand (incl. empty
  hand CR 701.9c), tap creature, exile graveyard, blight, behold, have opponent gain life, poison
  counters, waterbend, CR 601.2h phase-2 mill (plus short-library guard CR 701.17b), `{0}`,
  Phyrexian `{B/P}`, and fail-closed `{T}` / `{Q}`
- Non-hand zones (clean exile impulse, clean graveyard static, clean library-top vs. CR 118.9a
  blocking under `without paying its mana cost`, Flashback, and Bolas's Citadel), CR 601.2f cost
  increases/reductions (Thalia, Goblin Electromancer), CR 118.9d additional costs (Kicker),
  Adventure subface isolation & subface static grant, and CR 118.6a no-mana-cost Suspend card
  casting via Freerunning
- Layers 1a/3/6 (`cantHaveKeywords`, `Max speed —` CR 702.178b non-battlefield zone scope,
  CR 612.2 text changes on *Escape Detection* vs. static Assassin-spell grant,
  `"with"`/`"without freerunning"` predicates), CR 734.1 illegal-cast reversal, 3-player FFA
  (CR 800.4a/i lethal-combat-damage departure & mid-`.freerunningCost` departure), Two-Headed
  Giant per-head control isolation (CR 810.5 / 102.3), and `Game.replayEvents` determinism
-/

namespace Mtg.Engine.Tests

open Mtg.Engine
open Mtg.Engine.Catalog

private def frMain : Game :=
  emptyHand (emptyHand (skipTo started .precombatMain 40) ⟨0⟩) ⟨1⟩

private def frEveryColor (g : Game) (p : PlayerId) (n : Nat) : Game :=
  [Color.white, .blue, .black, .red, .green].foldl (fun acc c => withMana acc p c n) g

private def frRoundtripOk (c : CardDef) : Bool :=
  c.modellingError?.isNone &&
    match parseOracleCard c.renderFullOracle with
    | .ok c2 => c2 == c
    | .error _ => false

private def frIsErr {ε α : Type} : Except ε α → Bool
  | .error _ => true
  | .ok _ => false

private def frPassTo (g : Game) (p : PlayerId) : Game :=
  let rec go (g : Game) : Nat → Game
    | 0 => g
    | n + 1 =>
      if g.priority == p || g.over then g
      else go (mustApply g g.priority .pass) n
  go g 8

private def frDealUnblockedCombat (g : Game) (attacker : PlayerId) (defender : PlayerId)
    (attackerIds : Array ObjectId) : Game :=
  let gAtk := skipToPending g .declareAttackers 40
  let gDecl := mustApply gAtk attacker (.declareAttackers attackerIds (some defender))
  let gBlk := skipToPending gDecl .declareBlockers 40
  let gNoBlk := mustApply gBlk defender (.declareBlockers #[])
  skipTo gNoBlk .postcombatMain 60

private def frInHand (g : Game) (p : PlayerId) (name : String) : Bool :=
  (g.handObjects p).any (·.name == name)

private def frInGraveyard (g : Game) (p : PlayerId) (name : String) : Bool :=
  ((g.findPlayer? p).map (·.graveyard) |>.getD #[]).any fun id =>
    (g.findObject? id).any (·.name == name)

private def frInExile (g : Game) (name : String) : Bool :=
  (g.zoneObjects .exile).any (·.name == name)

private def frWithSpeed (g : Game) (p : PlayerId) (s : Nat) : Game :=
  { g with players := g.players.map fun pl => if pl.id == p then { pl with speed := some s } else pl }

private def frCastInHand (g : Game) (p : PlayerId) (card : CardDef) (manaN : Nat := 10) :
    Game × ObjectId :=
  let g0 := frPassTo g p
  let g1 := addToHand (if manaN > 0 then frEveryColor g0 p manaN else g0) card p
  let cid := (handCardNamed g1 p card.name).id
  let g2 := mustApply g1 p (.cast cid)
  (g2, (g2.proposedSpell.map (·.spellId)).getD cid)

-- Verbatim official Gatherer *Assassin's Creed* (ACR) Freerunning fixtures

private def frBrotherhoodAmbushers : CardDef :=
  fromOracle [
    "Brotherhood Ambushers",
    "{4}{B}",
    "Creature — Human Assassin",
    "6/3",
    "Freerunning {3}{B} (You may cast this spell for its freerunning cost if you dealt combat damage to a player this turn with an Assassin or commander.)"
  ]

private def frMercilessHarlequin : CardDef :=
  fromOracle [
    "Merciless Harlequin",
    "{2}{B}",
    "Creature — Human Assassin",
    "2/1",
    "Freerunning {1}{B} (You may cast this spell for its freerunning cost if you dealt combat damage to a player this turn with an Assassin or commander.)",
    "When this creature enters, you draw a card and you lose 1 life."
  ]

private def frAchillesDavenport : CardDef :=
  fromOracle [
    "Achilles Davenport",
    "{2}{U}{B}",
    "Legendary Creature — Human Assassin",
    "3/3",
    "Freerunning {U}{B} (You may cast this spell for its freerunning cost if you dealt combat damage to a player this turn with an Assassin or commander.)",
    "Menace",
    "Other Assassins you control get +1/+1."
  ]

private def frDistractTheGuards : CardDef :=
  fromOracle [
    "Distract the Guards",
    "{1}{W}{W}",
    "Sorcery",
    "Freerunning {1}{W} (You may cast this spell for its freerunning cost if you dealt combat damage to a player this turn with an Assassin or commander.)",
    "Create three 1/1 white Human Rogue creature tokens."
  ]

private def frEagleVision : CardDef :=
  fromOracle [
    "Eagle Vision",
    "{4}{U}",
    "Sorcery",
    "Freerunning {1}{U} (You may cast this spell for its freerunning cost if you dealt combat damage to a player this turn with an Assassin or commander.)",
    "Draw three cards."
  ]

private def frChainAssassination : CardDef :=
  fromOracle [
    "Chain Assassination",
    "{2}{B}{B}",
    "Instant",
    "Freerunning {1}{B} (You may cast this spell for its freerunning cost if you dealt combat damage to a player this turn with an Assassin or commander.)",
    "Destroy target creature. If another creature died this turn, draw a card."
  ]

private def frRestartSequence : CardDef :=
  fromOracle [
    "Restart Sequence",
    "{3}{B}",
    "Sorcery",
    "Freerunning {1}{B} (You may cast this spell for its freerunning cost if you dealt combat damage to a player this turn with an Assassin or commander.)",
    "Return target creature card from your graveyard to the battlefield."
  ]

private def frEscapeDetection : CardDef :=
  fromOracle [
    "Escape Detection",
    "{1}{U}{U}",
    "Instant",
    "Freerunning—Return a blue creature you control to its owner's hand. (You may cast this spell for its freerunning cost if you dealt combat damage to a player this turn with an Assassin or commander.)",
    "Return target creature to its owner's hand. Draw a card."
  ]

private def frMonasteryRaid : CardDef :=
  fromOracle [
    "Monastery Raid",
    "{2}{R}",
    "Sorcery",
    "Freerunning {X}{R} (You may cast this spell for its freerunning cost if you dealt combat damage to a player this turn with an Assassin or commander.)",
    "Exile the top two cards of your library. If this spell's freerunning cost was paid, exile the top X cards of your library instead. You may play the exiled cards until the end of your next turn."
  ]

-- Synthetic *Ezio Auditore da Firenze* Freerunning-grant pattern fixture
private def frEzioAuditore : CardDef :=
  fromOracle [
    "Ezio Freerunning Pattern",
    "{1}{B}",
    "Legendary Creature — Human Assassin",
    "3/2",
    "Menace",
    "Assassin spells you cast have freerunning {B}{B}. (You may cast a spell for its freerunning cost if you dealt combat damage to a player this turn with an Assassin or commander.)"
  ]

-- Helper fixtures for combat, subtypes, commanders, and edge cases

private def frBasicAssassin : CardDef :=
  fromOracle [
    "Hidden Blade Scout",
    "{1}{B}",
    "Creature — Human Assassin",
    "2/2"
  ]

private def frBlueAssassin : CardDef :=
  fromOracle [
    "Venetian Assassin",
    "{1}{U}",
    "Creature — Human Assassin",
    "2/2"
  ]

private def frFirstStrikeAssassin : CardDef :=
  fromOracle [
    "Swift Blade Assassin",
    "{1}{B}",
    "Creature — Human Assassin",
    "2/2",
    "First strike"
  ]

private def frInfectAssassin : CardDef :=
  fromOracle [
    "Venom Blade Assassin",
    "{1}{B}",
    "Creature — Human Assassin",
    "2/2",
    "Infect"
  ]

private def frChangeling : CardDef :=
  fromOracle [
    "Shifting Recruit",
    "{1}{U}",
    "Creature — Shapeshifter",
    "2/2",
    "Changeling"
  ]

private def frBear : CardDef :=
  fromOracle [
    "Plain Bear",
    "{1}{G}",
    "Creature — Bear",
    "2/2"
  ]

private def frMorphAssassin : CardDef :=
  fromOracle [
    "Hooded Morph Assassin",
    "{2}{B}",
    "Creature — Human Assassin",
    "2/2",
    "Morph {1}{B}"
  ]

private def frPingAssassin : CardDef :=
  fromOracle [
    "Dart Thrower Assassin",
    "{1}{R}",
    "Creature — Human Assassin",
    "1/1",
    "{T}: This creature deals 1 damage to target player."
  ]

private def frNonAssassinCmdr : CardDef :=
  fromOracle [
    "Valiant Captain",
    "{2}{W}",
    "Legendary Creature — Human Soldier",
    "3/3"
  ]

private def frOffColorFreerunning : CardDef :=
  fromOracle [
    "Off-Color Blade",
    "{3}{U}",
    "Instant",
    "Freerunning {B}{R}",
    "Draw a card."
  ]

/-! ### Section 1: Parser, AST, `HasTextChange`, Commander Color Identity, & Canonical Round-Trips -/

#guard
  let allAcr := #[
    frBrotherhoodAmbushers, frMercilessHarlequin, frAchillesDavenport,
    frDistractTheGuards, frEagleVision, frChainAssassination,
    frRestartSequence, frEscapeDetection, frMonasteryRaid, frEzioAuditore
  ]
  let parseAndRt := allAcr.all frRoundtripOk
  let tagOk :=
    ParamKeywordTag.freerunning.oracleName == "freerunning" &&
    ParamKeywordTag.ofOracle? "freerunning" == some .freerunning &&
    ParamKeywordTag.ofOracle? "Freerunning" == some .freerunning &&
    KeywordTag.ofOracle? "freerunning" == some (.param .freerunning) &&
    frEagleVision.hasFreerunning &&
    frEagleVision.freerunningCosts.size == 1 &&
    !frBear.hasFreerunning &&
    frBear.freerunningCosts.isEmpty &&
    (Keyword.freerunning (CostSpec.ofMana { symbols := #[.colored .blue] })).matchesTag (.param .freerunning) &&
    (KeywordAbility.expand (Keyword.freerunning (CostSpec.ofMana { symbols := #[.colored .blue] }))).alternativeCosts.size == 1
  -- CR 903.4: Freerunning mana symbols contribute to Commander color identity (`Deck.keywordColors`).
  let colorId := faceFullColorIdentity frOffColorFreerunning
  let colorIdOk :=
    colorId.blue && colorId.black && colorId.red && !colorId.white && !colorId.green &&
    -- Static `"Assassin spells you cast have freerunning {B}{B}."` keeps `{B}` identity.
    let ezioId := faceFullColorIdentity frEzioAuditore
    ezioId.black && !ezioId.white && !ezioId.blue && !ezioId.red && !ezioId.green
  -- CR 612.2: Layer-3 `HasTextChange` rewrites color/subtype words inside Freerunning non-mana
  -- costs while leaving the keyword itself intact.
  let tcBlueRed : Array TextChange := #[.replaceColorWord .blue .red]
  let escapeKw := frEscapeDetection.keywords[0]!
  let escapeRewritten := HasTextChange.applyTextChanges tcBlueRed escapeKw
  let textChangeOk :=
    escapeRewritten != escapeKw &&
    escapeRewritten.matchesTag (.param .freerunning) &&
    (ToOracle.toOracle {} escapeRewritten).contains "red" &&
    !(ToOracle.toOracle {} escapeRewritten).contains "blue"
  -- Negative parse guard: bare `"Freerunning"` without a cost does not parse as a keyword ability.
  let bareRejected := (Parser.parseKeywordAbility "Freerunning").isNone
  -- Synthetic costs round-trip cleanly (`{0}`, hybrid, Phyrexian, non-mana, mixed, `{X}`).
  let synthCosts := #[
    ("Synth Fr Zero", "Freerunning {0}"),
    ("Synth Fr Hybrid", "Freerunning {U/B}"),
    ("Synth Fr Phyrexian", "Freerunning {B/P}"),
    ("Synth Fr Life", "Freerunning—Pay 2 life."),
    ("Synth Fr Mixed", "Freerunning—{B}, Pay 2 life."),
    ("Synth Fr Sac", "Freerunning—Sacrifice a creature."),
    ("Synth Fr Disc", "Freerunning—Discard a card."),
    ("Synth Fr Mill", "Freerunning—Mill two cards."),
    ("Synth Fr Waterbend", "Freerunning—Waterbend {2}.")
  ]
  let synthOk := synthCosts.all fun (nm, line) =>
    let c := fromOracle [nm, "{3}{B}", "Sorcery", line, "Draw a card."]
    frRoundtripOk c && c.hasFreerunning
  parseAndRt && tagOk && colorIdOk && textChangeOk && bareRejected && synthOk

/-! ### Section 2: Core CR 702.173a Combat-Damage Condition Matrix -/

#guard
  -- (a) Before combat damage: `freerunningConditionMet == false`, no `.freerunning` prompt.
  let g0 := frMain
  let unmetBefore := !g0.freerunningConditionMet ⟨0⟩
  let (gCastBefore, _) := frCastInHand g0 ⟨0⟩ frEagleVision 5
  let noPromptBefore := gCastBefore.pending == .activateManaAbilities ⟨0⟩
  -- (b) Printed Assassin deals combat damage to opponent -> `freerunningConditionMet == true`.
  let g1 := addPermanent g0 frBasicAssassin ⟨0⟩ ⟨0⟩
  let assId := (namedPermanent g1 "Hidden Blade Scout").id
  let gAfterAss := frDealUnblockedCombat g1 ⟨0⟩ ⟨1⟩ #[assId]
  let metAfterAss := gAfterAss.freerunningConditionMet ⟨0⟩ && !gAfterAss.freerunningConditionMet ⟨1⟩
  -- Accept Freerunning on *Eagle Vision* (`{4}{U}` -> `{1}{U}`): pays 2 mana, draws 3 cards.
  let gEv0 := addToHand (withMana gAfterAss ⟨0⟩ .blue 2) frEagleVision ⟨0⟩
  let evId := (handCardNamed gEv0 ⟨0⟩ "Eagle Vision").id
  let prioEv := gEv0.hasGameStatePriorityAction ⟨0⟩
  let gEv1 := mustApply gEv0 ⟨0⟩ (.cast evId)
  let offeredEv := gEv1.pending == .chooseAlternativeCast ⟨0⟩ .freerunning
  let gEv2 := mustApply gEv1 ⟨0⟩ (.announceAlternativeCast true)
  let gEv3 := mustApply gEv2 ⟨0⟩ .pay
  let evStackId := gEv3.stack.back!.objectId
  let evCastFlag := GameEvent.castForFreerunning gEv3.events evStackId
  let gEvDone := Idle.settle (passBoth gEv3) 40
  let evOk :=
    prioEv && offeredEv && evCastFlag &&
    (gEvDone.player ⟨0⟩).manaPool.blue == 0 &&
    (gEvDone.player ⟨0⟩).hand.size == 3
  -- Decline Freerunning -> pays printed `{4}{U}`, `castForFreerunning == false`.
  let gDec0 := addToHand (withMana gAfterAss ⟨0⟩ .blue 5) frEagleVision ⟨0⟩
  let decId := (handCardNamed gDec0 ⟨0⟩ "Eagle Vision").id
  let gDec1 := mustApply gDec0 ⟨0⟩ (.cast decId)
  let gDec2 := mustApply gDec1 ⟨0⟩ (.announceAlternativeCast false)
  let gDec3 := mustApply gDec2 ⟨0⟩ .pay
  let decStackId := gDec3.stack.back!.objectId
  let decOk :=
    !GameEvent.castForFreerunning gDec3.events decStackId &&
    (gDec3.player ⟨0⟩).manaPool.blue == 0
  -- (c) Non-Assassin, non-commander creature deals combat damage -> `false`.
  let gBear0 := addPermanent g0 frBear ⟨0⟩ ⟨0⟩
  let bearId := (namedPermanent gBear0 "Plain Bear").id
  let gAfterBear := frDealUnblockedCombat gBear0 ⟨0⟩ ⟨1⟩ #[bearId]
  let bearNotMet := !gAfterBear.freerunningConditionMet ⟨0⟩
  -- (d) Changeling creature deals combat damage -> `true` (Layer 4 CDA expands `.assassin`).
  let gCh0 := addPermanent g0 frChangeling ⟨0⟩ ⟨0⟩
  let chId := (namedPermanent gCh0 "Shifting Recruit").id
  let gAfterCh := frDealUnblockedCombat gCh0 ⟨0⟩ ⟨1⟩ #[chId]
  let changelingMet := gAfterCh.freerunningConditionMet ⟨0⟩
  -- (e) Layer-4-granted Assassin BEFORE combat damage -> `true`; AFTER combat damage -> `false`.
  let grantAss : CardDef := fromOracle [
    "Assassin Mask", "{1}", "Artifact",
    "Creatures you control are Assassins in addition to their other types."
  ]
  let gL4Pre := addPermanent (addPermanent g0 frBear ⟨0⟩ ⟨0⟩) grantAss ⟨0⟩ ⟨0⟩
  let gL4PreDone := frDealUnblockedCombat gL4Pre ⟨0⟩ ⟨1⟩ #[(namedPermanent gL4Pre "Plain Bear").id]
  let l4PreMet := gL4PreDone.freerunningConditionMet ⟨0⟩
  let gL4Post := addPermanent gAfterBear grantAss ⟨0⟩ ⟨0⟩
  let l4PostNotMet := !gL4Post.freerunningConditionMet ⟨0⟩
  -- (f) Non-Assassin commander (`isCommander := true`) deals combat damage -> `true`.
  let (gCmd0, cmdObj) := g0.allocObject frNonAssassinCmdr ⟨0⟩ .battlefield (some ⟨0⟩)
    { summoningSick := false } (isCommander := true)
  let gAfterCmd := frDealUnblockedCombat gCmd0 ⟨0⟩ ⟨1⟩ #[cmdObj.id]
  let cmdMet := gAfterCmd.freerunningConditionMet ⟨0⟩
  -- (g) Stolen OPPONENT's commander controlled by P0 deals combat damage -> `true` for P0, `false` for P1!
  let (gStolen0, stolenCmdObj) := g0.allocObject frNonAssassinCmdr ⟨1⟩ .battlefield (some ⟨0⟩)
    { summoningSick := false } (isCommander := true)
  let gAfterStolen := frDealUnblockedCombat gStolen0 ⟨0⟩ ⟨1⟩ #[stolenCmdObj.id]
  let stolenCmdMet := gAfterStolen.freerunningConditionMet ⟨0⟩ && !gAfterStolen.freerunningConditionMet ⟨1⟩
  -- (h) Face-down Morph commander (`isCommander := true`) -> `true` (CR 903.3);
  --     face-down Morph Assassin (`isCommander := false`) -> `false` (CR 708.2a)!
  let (gFdCmd0, fdCmdObj) := g0.allocObject frNonAssassinCmdr ⟨0⟩ .battlefield (some ⟨0⟩)
    { summoningSick := false, faceDown := true } (isCommander := true)
  let gAfterFdCmd := frDealUnblockedCombat gFdCmd0 ⟨0⟩ ⟨1⟩ #[fdCmdObj.id]
  let fdCmdMet := gAfterFdCmd.freerunningConditionMet ⟨0⟩
  let (gFdAss0, fdAssObj) := g0.allocObject frMorphAssassin ⟨0⟩ .battlefield (some ⟨0⟩)
    { summoningSick := false, faceDown := true } (isCommander := false)
  let gAfterFdAss := frDealUnblockedCombat gFdAss0 ⟨0⟩ ⟨1⟩ #[fdAssObj.id]
  let fdAssNotMet := !gAfterFdAss.freerunningConditionMet ⟨0⟩
  -- (i) Token copy / Clone of non-Assassin commander (`isCommander := false`) -> `false` (CR 903.3 / 707.2);
  --     Clone of Assassin -> `true`!
  let (gTokCmd0, tokCmdObj) := g0.allocObject { frNonAssassinCmdr with isToken := true } ⟨0⟩ .battlefield
    (some ⟨0⟩) { summoningSick := false } (isCommander := false)
  let gAfterTokCmd := frDealUnblockedCombat gTokCmd0 ⟨0⟩ ⟨1⟩ #[tokCmdObj.id]
  let tokCmdNotMet := !gAfterTokCmd.freerunningConditionMet ⟨0⟩
  let cloneCard : CardDef := fromOracle [
    "Clone Copy Test", "{3}{U}", "Creature — Shapeshifter", "0/0",
    "You may have this creature enter as a copy of any creature on the battlefield."
  ]
  let gCl0 := addPermanent g0 frBasicAssassin ⟨1⟩ ⟨1⟩
  let gCl1 := addToHand (frEveryColor gCl0 ⟨0⟩ 6) cloneCard ⟨0⟩
  let gClCast := mustApply (mustApply gCl1 ⟨0⟩ (.cast (handCardNamed gCl1 ⟨0⟩ "Clone Copy Test").id)) ⟨0⟩ .pay
  let gClRes := passBoth gClCast
  let gClChosen := match gClRes.pending with
    | .chooseReplacement p choices =>
      match choices.find? (fun (c : ReplacementId) => c.kind == ReplacementEffectKind.entersAsCopy) with
      | some c => Idle.settle (mustApply gClRes p (.chooseReplacement c)) 60
      | none => Idle.settle gClRes 60
    | _ => Idle.settle gClRes 60
  let clonePermId := ((gClChosen.permanentsOf ⟨0⟩).find? (fun o => gClChosen.hasSubtype o .assassin)).get!.id
  let gClReady := gClChosen.createEffect (.keywordsUntilEot clonePermId #[Keyword.haste])
  let gAfterClone := frDealUnblockedCombat gClReady ⟨0⟩ ⟨1⟩ #[clonePermId]
  let cloneAssMet := gAfterClone.freerunningConditionMet ⟨0⟩
  unmetBefore && noPromptBefore && metAfterAss && evOk && decOk &&
    bearNotMet && changelingMet && l4PreMet && l4PostNotMet &&
    cmdMet && stolenCmdMet && fdCmdMet && fdAssNotMet && tokCmdNotMet && cloneAssMet

/-! ### Section 3: Non-Qualifying Damage, Prevention, Infect, Post-Damage Persistence, First Strike, & Timing -/

#guard
  let g0 := frMain
  -- (a) Noncombat damage by an Assassin to a player does NOT unlock Freerunning.
  let gPing0 := addPermanent g0 frPingAssassin ⟨0⟩ ⟨0⟩
  let pingId := (namedPermanent gPing0 "Dart Thrower Assassin").id
  let gPing1 := mustApply gPing0 ⟨0⟩ (.activate pingId 0)
  let gPing2 := mustApply gPing1 ⟨0⟩ (.target (.player ⟨1⟩))
  let gPingDone := Idle.settle (passBoth gPing2) 40
  (gPingDone.player ⟨1⟩).life == 19 && !gPingDone.freerunningConditionMet ⟨0⟩

#guard
  let g0 := frMain
  -- (b) Combat damage dealt ONLY to a blocking creature does NOT unlock Freerunning.
  let gBlk0 := addPermanent (addPermanent g0 frBasicAssassin ⟨0⟩ ⟨0⟩) frBear ⟨1⟩ ⟨1⟩
  let blkAss := (namedPermanent gBlk0 "Hidden Blade Scout").id
  let blkBear := (namedPermanent gBlk0 "Plain Bear").id
  let gBlk1 := mustApply (skipToPending gBlk0 .declareAttackers 40) ⟨0⟩ (.declareAttackers #[blkAss] (some ⟨1⟩))
  let gBlk2 := mustApply (skipToPending gBlk1 .declareBlockers 40) ⟨1⟩ (.declareBlockers #[(blkBear, blkAss)])
  let gBlkDone := skipTo gBlk2 .postcombatMain 60
  !gBlkDone.freerunningConditionMet ⟨0⟩

#guard
  let g0 := frMain
  -- (c) Combat damage dealt ONLY to a Planeswalker or Battle does NOT unlock Freerunning.
  let pwCard : CardDef := fromOracle [
    "Test Walker", "{3}{U}", "Legendary Planeswalker — Jace", "Loyalty: 4",
    "+1: Draw a card."
  ]
  let (gPw0, pwObj) := (addPermanent g0 frBasicAssassin ⟨0⟩ ⟨0⟩).allocObject pwCard ⟨1⟩ .battlefield
    (some ⟨1⟩) { counters := CounterBag.add #[] .loyalty 4 }
  let pwAss := (namedPermanent gPw0 "Hidden Blade Scout").id
  let pwId := pwObj.id
  let gPw1 := mustApply (skipToPending gPw0 .declareAttackers 40) ⟨0⟩ (.declareAttackers #[pwAss] (some ⟨1⟩) #[] #[some pwId])
  let gPw2 := mustApply (skipToPending gPw1 .declareBlockers 40) ⟨1⟩ (.declareBlockers #[])
  let gPwDone := skipTo gPw2 .postcombatMain 60
  let pwNotMet :=
    (gPwDone.object! pwId).status.loyaltyCounters == 2 && !gPwDone.freerunningConditionMet ⟨0⟩
  let battleCard : CardDef := fromOracle [
    "Invasion of Test", "{2}{R}", "Battle — Siege", "Defense: 4"
  ]
  let (gBat0, batObj) := (addPermanent g0 frBasicAssassin ⟨0⟩ ⟨0⟩).allocObject battleCard ⟨0⟩ .battlefield
    (some ⟨0⟩) { counters := CounterBag.add #[] .defense 4, protector := some ⟨1⟩ }
  let batAss := (namedPermanent gBat0 "Hidden Blade Scout").id
  let gBat1 := mustApply (skipToPending gBat0 .declareAttackers 40) ⟨0⟩ (.declareAttackers #[batAss] (some ⟨1⟩) #[] #[some batObj.id])
  let gBat2 := mustApply (skipToPending gBat1 .declareBlockers 40) ⟨1⟩ (.declareBlockers #[])
  let gBatDone := skipTo gBat2 .postcombatMain 60
  let battleNotMet :=
    (gBatDone.object! batObj.id).status.defenseCounters == 2 && !gBatDone.freerunningConditionMet ⟨0⟩
  pwNotMet && battleNotMet

#guard
  let g0 := frMain
  -- (d1) Fully prevented combat damage (Fog -> 0 dealt, CR 120.8) -> `false`!
  let fogCard : CardDef := fromOracle [
    "Fog Test", "{G}", "Instant", "Prevent all combat damage that would be dealt this turn."
  ]
  let gFog0 := addPermanent g0 frBasicAssassin ⟨0⟩ ⟨0⟩
  let gFogH := addToHand (withMana gFog0 ⟨0⟩ .green 2) fogCard ⟨0⟩
  let gFog1 := Idle.settle (passBoth (mustApply (mustApply gFogH ⟨0⟩
    (.cast (handCardNamed gFogH ⟨0⟩ "Fog Test").id)) ⟨0⟩ .pay)) 40
  let gFogDone := frDealUnblockedCombat gFog1 ⟨0⟩ ⟨1⟩ #[(namedPermanent gFog1 "Hidden Blade Scout").id]
  (gFogDone.player ⟨1⟩).life == 20 && !gFogDone.freerunningConditionMet ⟨0⟩

#guard
  let g0 := frMain
  -- (d2) Partially prevented combat damage (CR 615.7) -> 1 damage still dealt -> `true`!
  let gPart0 := addPermanent g0 frBasicAssassin ⟨0⟩ ⟨0⟩
  let gPart1 := gPart0.createEffect
    (.prevention {
      id := { kind := .preventDamageGrantedBy, object := none }
      affectedPlayer := ⟨1⟩
      kind := .preventNextDamageToPlayer ⟨1⟩ 1 } .untilEndOfTurn)
  let gPartDone := frDealUnblockedCombat gPart1 ⟨0⟩ ⟨1⟩ #[(namedPermanent gPart1 "Hidden Blade Scout").id]
  (gPartDone.player ⟨1⟩).life == 19 && gPartDone.freerunningConditionMet ⟨0⟩

#guard
  let g0 := frMain
  -- (e) Infect Assassin & (f) `lifeTotalCantChange` -> 0 life lost, combat damage WAS dealt -> `true`!
  let gInf0 := addPermanent g0 frInfectAssassin ⟨0⟩ ⟨0⟩
  let gInfDone := frDealUnblockedCombat gInf0 ⟨0⟩ ⟨1⟩ #[(namedPermanent gInf0 "Venom Blade Assassin").id]
  let infectMet :=
    (gInfDone.player ⟨1⟩).life == 20 && (gInfDone.player ⟨1⟩).poison == 2 &&
    gInfDone.freerunningConditionMet ⟨0⟩
  let platEmp : CardDef := fromOracle [
    "Platinum Emp Test", "{8}", "Artifact Creature — Golem", "8/8",
    "Your life total can't change."
  ]
  let gEmp0 := addPermanent (addPermanent g0 frBasicAssassin ⟨0⟩ ⟨0⟩) platEmp ⟨1⟩ ⟨1⟩
  let gEmpDone := frDealUnblockedCombat gEmp0 ⟨0⟩ ⟨1⟩ #[(namedPermanent gEmp0 "Hidden Blade Scout").id]
  let empMet := (gEmpDone.player ⟨1⟩).life == 20 && gEmpDone.freerunningConditionMet ⟨0⟩
  infectMet && empMet

#guard
  let g0 := frMain
  -- (g) Post-damage persistence & (h) next-turn reset
  let gPost0 := addPermanent g0 frBasicAssassin ⟨0⟩ ⟨0⟩
  let postAssId := (namedPermanent gPost0 "Hidden Blade Scout").id
  let gPost1 := frDealUnblockedCombat gPost0 ⟨0⟩ ⟨1⟩ #[postAssId]
  let gPost2 := (gPost1.move postAssId (.graveyard ⟨0⟩) none).1.gainLife ⟨1⟩ 5
  let postDeathPersist := !onBattlefield gPost2 "Hidden Blade Scout" && gPost2.freerunningConditionMet ⟨0⟩
  let gNextTurn := skipTo gPost1 .precombatMain 80
  let nextTurnReset := gNextTurn.turnNumber > gPost1.turnNumber && !gNextTurn.freerunningConditionMet ⟨0⟩
  postDeathPersist && nextTurnReset

#guard
  let g0 := frMain
  -- (i) First-strike Assassin deals combat damage in First-Strike Combat Damage Step ->
  --     Instant *Chain Assassination* can be cast for Freerunning IMMEDIATELY before regular damage,
  --     while Sorcery *Eagle Vision* CANNOT be cast during combat (timing invariance)!
  let gFs0 := addPermanent (addPermanent g0 frFirstStrikeAssassin ⟨0⟩ ⟨0⟩) frBear ⟨1⟩ ⟨1⟩
  let gFs1 := addToHand (addToHand gFs0 frChainAssassination ⟨0⟩) frEagleVision ⟨0⟩
  let fsAssId := (namedPermanent gFs1 "Swift Blade Assassin").id
  let gFsAtk := mustApply (skipToPending gFs1 .declareAttackers 40) ⟨0⟩ (.declareAttackers #[fsAssId] (some ⟨1⟩))
  let gFsBlk := mustApply (skipToPending gFsAtk .declareBlockers 40) ⟨1⟩ (.declareBlockers #[])
  let gFsDmg0 := skipTo gFsBlk .combatDamage 40
  -- Add mana during the first-strike combat damage step (mana pools empty between steps per CR 500.4).
  let gFsDmg := withMana (withMana gFsDmg0 ⟨0⟩ .black 2) ⟨0⟩ .blue 2
  let fsCondMet := gFsDmg.step == .combatDamage && gFsDmg.freerunningConditionMet ⟨0⟩
  let chainId := (handCardNamed gFsDmg ⟨0⟩ "Chain Assassination").id
  let eagleId := (handCardNamed gFsDmg ⟨0⟩ "Eagle Vision").id
  let sorcBlockedInCombat := frIsErr (gFsDmg.apply ⟨0⟩ (.cast eagleId))
  let gFsCast1 := mustApply gFsDmg ⟨0⟩ (.cast chainId)
  let fsOffered := gFsCast1.pending == .chooseAlternativeCast ⟨0⟩ .freerunning
  let gFsCast2 := mustApply gFsCast1 ⟨0⟩ (.announceAlternativeCast true)
  let gFsCast3 := mustApply gFsCast2 ⟨0⟩ (.target (.permanent (namedPermanent gFsCast2 "Plain Bear").id))
  let gFsCast4 := mustApply gFsCast3 ⟨0⟩ .pay
  let gFsDone := Idle.settle (passBoth gFsCast4) 40
  fsCondMet && sorcBlockedInCombat && fsOffered && !onBattlefield gFsDone "Plain Bear"

/-! ### Section 4: Iconic ACR Cards (*Monastery Raid*, *Escape Detection*, *Ezio* + *Achilles*, Command Zone) -/

#guard
  let g0 := addPermanent frMain frBlueAssassin ⟨0⟩ ⟨0⟩
  let gHit := frDealUnblockedCombat g0 ⟨0⟩ ⟨1⟩ #[(namedPermanent g0 "Venetian Assassin").id]
  -- (a) *Monastery Raid* (`{2}{R}`, `Freerunning {X}{R}`):
  --     1. Normal cast -> exiles top 2 cards, `castForFreerunning == false`.
  let gMrN0 := addToHand (withMana gHit ⟨0⟩ .red 3) frMonasteryRaid ⟨0⟩
  let mrNId := (handCardNamed gMrN0 ⟨0⟩ "Monastery Raid").id
  let gMrN1 := mustApply (mustApply (mustApply gMrN0 ⟨0⟩ (.cast mrNId)) ⟨0⟩ (.announceAlternativeCast false)) ⟨0⟩ .pay
  let mrNStack := gMrN1.stack.back!.objectId
  let gMrNDone := Idle.settle (passBoth gMrN1) 40
  let mrNormalOk :=
    !GameEvent.castForFreerunning gMrN1.events mrNStack &&
    (gMrNDone.zoneObjects .exile).size == 2
  --     2. Freerunning with `X = 4` -> late `.chooseX`, pays `{4}{R}`, stack MV stays 3 (CR 202.3!),
  --        exiles top 4 cards, `castForFreerunning == true`!
  let gMrF0 := addToHand (withMana gHit ⟨0⟩ .red 5) frMonasteryRaid ⟨0⟩
  let mrFId := (handCardNamed gMrF0 ⟨0⟩ "Monastery Raid").id
  let gMrF1 := mustApply gMrF0 ⟨0⟩ (.cast mrFId)
  let gMrF2 := mustApply gMrF1 ⟨0⟩ (.announceAlternativeCast true)
  let mrLateXPrompt := gMrF2.pending == .chooseX ⟨0⟩
  let gMrF3 := mustApply gMrF2 ⟨0⟩ (.chooseX 4)
  let gMrF4 := mustApply gMrF3 ⟨0⟩ .pay
  let mrFStackObj := (gMrF4.findObject? gMrF4.stack.back!.objectId).get!
  let mrFStackMv := gMrF4.objectManaValue mrFStackObj
  let mrFFlag := GameEvent.castForFreerunning gMrF4.events mrFStackObj.id
  let gMrFDone := Idle.settle (passBoth gMrF4) 40
  let mrFreerunningOk :=
    mrLateXPrompt && mrFStackMv == 3 && mrFFlag &&
    (gMrFDone.player ⟨0⟩).manaPool.red == 0 &&
    (gMrFDone.zoneObjects .exile).size == 4
  --     3. Freerunning with `X = 0` -> `hasGameStatePriorityAction` is `true` with only `{R}`, exiles 0 cards!
  let gMrZ0 := addToHand (withMana gHit ⟨0⟩ .red 1) frMonasteryRaid ⟨0⟩
  let mrZPrio := gMrZ0.hasGameStatePriorityAction ⟨0⟩
  let gMrZ1 := mustApply (mustApply (mustApply (mustApply gMrZ0 ⟨0⟩
    (.cast (handCardNamed gMrZ0 ⟨0⟩ "Monastery Raid").id)) ⟨0⟩ (.announceAlternativeCast true))
    ⟨0⟩ (.chooseX 0)) ⟨0⟩ .pay
  let gMrZDone := Idle.settle (passBoth gMrZ1) 40
  let mrZeroOk := mrZPrio && (gMrZDone.zoneObjects .exile).size == 0
  --     4. CR 707.10 stack copy of Freerunning *Monastery Raid* (`X = 3`) preserves `X = 3` and `freerunningPaid`!
  let copySpell : CardDef := fromOracle [
    "Fork Copy Test", "{R}{R}", "Instant", "Copy target sorcery spell."
  ]
  let gCp0 := addToHand (addToHand (withMana gHit ⟨0⟩ .red 8) frMonasteryRaid ⟨0⟩) copySpell ⟨0⟩
  let gCp1 := mustApply (mustApply (mustApply (mustApply gCp0 ⟨0⟩
    (.cast (handCardNamed gCp0 ⟨0⟩ "Monastery Raid").id)) ⟨0⟩ (.announceAlternativeCast true))
    ⟨0⟩ (.chooseX 3)) ⟨0⟩ .pay
  let origRaidId := gCp1.stack.back!.objectId
  let gCp2 := mustApply (mustApply (mustApply gCp1 ⟨0⟩
    (.cast (handCardNamed gCp1 ⟨0⟩ "Fork Copy Test").id)) ⟨0⟩ (.target (.card origRaidId))) ⟨0⟩ .pay
  let gCpDone := Idle.settle (passBoth (passBoth (passBoth gCp2))) 60
  let mrCopyOk := (gCpDone.zoneObjects .exile).size == 6
  --     5. CR 107.3b: Spell with printed `{X}{R}{R}` and non-`{X}` `Freerunning {1}{R}` forces `X = 0`!
  let printedXSpell : CardDef := fromOracle [
    "X Bolt Test", "{X}{R}{R}", "Sorcery",
    "Freerunning {1}{R}",
    "This spell deals X damage to target opponent."
  ]
  let gXr0 := addToHand (withMana gHit ⟨0⟩ .red 5) printedXSpell ⟨0⟩
  let gXr1 := mustApply gXr0 ⟨0⟩ (.cast (handCardNamed gXr0 ⟨0⟩ "X Bolt Test").id)
  let gXr2 := mustApply gXr1 ⟨0⟩ (.chooseX 4)
  let gXr3 := mustApply gXr2 ⟨0⟩ (.announceAlternativeCast true)
  let gXr4 := mustApply gXr3 ⟨0⟩ (.target (.player ⟨1⟩))
  let gXr5 := mustApply gXr4 ⟨0⟩ .pay
  let gXrDone := Idle.settle (passBoth gXr5) 40
  let cr1073bOk :=
    (gXrDone.player ⟨0⟩).manaPool.red == 3 &&
    (gXrDone.player ⟨1⟩).life == (gHit.player ⟨1⟩).life
  -- (b) *Escape Detection* (`Freerunning—Return a blue creature you control to its owner's hand.`):
  --     1. Zero mana + blue creature controlled -> `hasPriorityAction == true`, bounces opponent Bear & own Assassin!
  let gEsc0 := addPermanent (addToHand gHit frEscapeDetection ⟨0⟩) frBear ⟨1⟩ ⟨1⟩
  let escPrio := gEsc0.hasGameStatePriorityAction ⟨0⟩
  let escId := (handCardNamed gEsc0 ⟨0⟩ "Escape Detection").id
  let gEsc1 := mustApply gEsc0 ⟨0⟩ (.cast escId)
  let escOffered := gEsc1.pending == .chooseAlternativeCast ⟨0⟩ .freerunning
  let gEsc2 := mustApply gEsc1 ⟨0⟩ (.announceAlternativeCast true)
  let gEsc3 := mustApply gEsc2 ⟨0⟩ (.target (.permanent (namedPermanent gEsc2 "Plain Bear").id))
  -- Single blue creature controlled -> cost pick returns it to hand (or prompts when multiple).
  let gEscPaid := match gEsc3.pending with
    | .resolutionChoice ⟨0⟩ _ =>
      mustApply gEsc3 ⟨0⟩ (.choosePermanents #[(namedPermanent gEsc3 "Venetian Assassin").id])
    | _ => gEsc3
  let gEscDone := Idle.settle (passBoth gEscPaid) 40
  let escOk :=
    escPrio && escOffered &&
    !onBattlefield gEscDone "Venetian Assassin" && frInHand gEscDone ⟨0⟩ "Venetian Assassin" &&
    !onBattlefield gEscDone "Plain Bear" && frInHand gEscDone ⟨1⟩ "Plain Bear" &&
    (gEscDone.player ⟨0⟩).hand.size == 2
  --     2. No blue creature controlled -> Freerunning NOT offered!
  let gNoBlue0 := addPermanent frMain frBasicAssassin ⟨0⟩ ⟨0⟩
  let gNoBlueHit := frDealUnblockedCombat gNoBlue0 ⟨0⟩ ⟨1⟩ #[(namedPermanent gNoBlue0 "Hidden Blade Scout").id]
  let gNoBlue1 := addPermanent (addToHand (withMana gNoBlueHit ⟨0⟩ .blue 3) frEscapeDetection ⟨0⟩) frBear ⟨1⟩ ⟨1⟩
  let gNoBlueCast := mustApply gNoBlue1 ⟨0⟩ (.cast (handCardNamed gNoBlue1 ⟨0⟩ "Escape Detection").id)
  let escNoBlueOk := gNoBlueCast.pending != .chooseAlternativeCast ⟨0⟩ .freerunning
  --     3. Self-targeting your own blue Assassin and bouncing it to pay Freerunning -> legal cast, then CR 608.2b fizzle!
  let gSelfEsc0 := addToHand gHit frEscapeDetection ⟨0⟩
  let gSelfEsc1 := mustApply (mustApply gSelfEsc0 ⟨0⟩ (.cast (handCardNamed gSelfEsc0 ⟨0⟩ "Escape Detection").id))
    ⟨0⟩ (.announceAlternativeCast true)
  let gSelfEsc2 := mustApply gSelfEsc1 ⟨0⟩ (.target (.permanent (namedPermanent gSelfEsc1 "Venetian Assassin").id))
  let gSelfEscPaid := match gSelfEsc2.pending with
    | .resolutionChoice ⟨0⟩ _ =>
      mustApply gSelfEsc2 ⟨0⟩ (.choosePermanents #[(namedPermanent gSelfEsc2 "Venetian Assassin").id])
    | _ => gSelfEsc2
  let gSelfEscDone := Idle.settle (passBoth gSelfEscPaid) 40
  let escSelfFizzleOk :=
    frInHand gSelfEscDone ⟨0⟩ "Venetian Assassin" && (gSelfEscDone.player ⟨0⟩).hand.size == 1
  -- (c) *Ezio Auditore da Firenze* (`Assassin spells you cast have freerunning {B}{B}.`) + *Achilles Davenport*:
  --     1. Grants `Freerunning {B}{B}` to vanilla Assassin (not to Bear!), visible to `hasGameStatePriorityAction` with `{B}{B}`.
  let gEz0 := addPermanent frMain frEzioAuditore ⟨0⟩ ⟨0⟩
  let gEzHit := frDealUnblockedCombat gEz0 ⟨0⟩ ⟨1⟩ #[(namedPermanent gEz0 "Ezio Freerunning Pattern").id]
  let vanillaAss : CardDef := fromOracle ["Expensive Assassin", "{5}{B}", "Creature — Human Assassin", "4/4"]
  let gEz1 := addToHand (withMana gEzHit ⟨0⟩ .black 2) vanillaAss ⟨0⟩
  let ezPrio := gEz1.hasGameStatePriorityAction ⟨0⟩
  let gEz2 := mustApply (mustApply (mustApply gEz1 ⟨0⟩
    (.cast (handCardNamed gEz1 ⟨0⟩ "Expensive Assassin").id)) ⟨0⟩ (.announceAlternativeCast true)) ⟨0⟩ .pay
  let gEzDone := Idle.settle (passBoth gEz2) 40
  let gEzBear := addToHand (withMana gEzHit ⟨0⟩ .green 2) frBear ⟨0⟩
  let gEzBearCast := mustApply gEzBear ⟨0⟩ (.cast (handCardNamed gEzBear ⟨0⟩ "Plain Bear").id)
  let ezGrantOk :=
    ezPrio && onBattlefield gEzDone "Expensive Assassin" && (gEzDone.player ⟨0⟩).manaPool.black == 0 &&
    gEzBearCast.pending != .chooseAlternativeCast ⟨0⟩ .freerunning
  --     2. *Achilles Davenport* (`Freerunning {U}{B}`) + Ezio (`Freerunning {B}{B}`) prompts `.freerunningCost`
  --        with 2 distinct options and lets caster choose `{B}{B}` (mode 1)!
  let gDual0 := addToHand (withMana gEzHit ⟨0⟩ .black 2) frAchillesDavenport ⟨0⟩
  let dualPrio := gDual0.hasGameStatePriorityAction ⟨0⟩
  let gDual1 := mustApply gDual0 ⟨0⟩ (.cast (handCardNamed gDual0 ⟨0⟩ "Achilles Davenport").id)
  let gDual2 := mustApply gDual1 ⟨0⟩ (.announceAlternativeCast true)
  let dualOptsPrompt := match gDual2.pending with
    | .resolutionChoice ⟨0⟩ (.chooseOption (.freerunningCost opts)) => opts.size == 2
    | _ => false
  let gDual3 := mustApply gDual2 ⟨0⟩ (.chooseMode 1)
  let gDual4 := mustApply gDual3 ⟨0⟩ .pay
  let gDualDone := Idle.settle (passBoth gDual4) 40
  let dualOk := dualPrio && dualOptsPrompt && onBattlefield gDualDone "Achilles Davenport" &&
    (gDualDone.player ⟨0⟩).manaPool.black == 0
  --     3. Identical duplicate Freerunning costs deduplicate (no `.freerunningCost` prompt).
  let dupCard : CardDef := { frBasicAssassin with
    name := "Dup Freerunner"
    manaCost := { symbols := #[.generic 4, .colored .black] }
    keywords := #[
      Keyword.freerunning (CostSpec.ofMana { symbols := #[.colored .black, .colored .black] }),
      Keyword.freerunning (CostSpec.ofMana { symbols := #[.colored .black, .colored .black] })
    ] }
  let gDup0 := addToHand (withMana gEzHit ⟨0⟩ .black 2) dupCard ⟨0⟩
  let gDup1 := mustApply (mustApply gDup0 ⟨0⟩ (.cast (handCardNamed gDup0 ⟨0⟩ "Dup Freerunner").id))
    ⟨0⟩ (.announceAlternativeCast true)
  let dupDedupOk := gDup1.pending == .activateManaAbilities ⟨0⟩
  --     4. CR 903.8 Command-Zone casting of *Achilles Davenport* as commander:
  --        1st cast via Freerunning pays `{U}{B}`; 2nd cast via Freerunning pays `{2}{U}{B}`!
  let (gCmdC0, achObj1) := gHit.allocObject frAchillesDavenport ⟨0⟩ .command (some ⟨0⟩)
    (isCommander := true)
  let gCmdC1 := withMana (withMana gCmdC0 ⟨0⟩ .blue 1) ⟨0⟩ .black 1
  let gCmdC2 := mustApply (mustApply (mustApply gCmdC1 ⟨0⟩ (.cast achObj1.id)) ⟨0⟩ (.announceAlternativeCast true)) ⟨0⟩ .pay
  let gCmdC3 := Idle.settle (passBoth gCmdC2) 40
  let cmdFirstOk := onBattlefield gCmdC3 "Achilles Davenport" &&
    (gCmdC3.player ⟨0⟩).manaPool.blue == 0 && (gCmdC3.player ⟨0⟩).manaPool.black == 0
  let achBfId := (namedPermanent gCmdC3 "Achilles Davenport").id
  let (gCmdC4, achId2) := gCmdC3.move achBfId .command none
  let gCmdC5 := withMana (withMana gCmdC4 ⟨0⟩ .blue 3) ⟨0⟩ .black 1
  let gCmdC6 := mustApply (mustApply (mustApply gCmdC5 ⟨0⟩ (.cast achId2)) ⟨0⟩ (.announceAlternativeCast true)) ⟨0⟩ .pay
  let gCmdC7 := Idle.settle (passBoth gCmdC6) 40
  let cmdTaxOk :=
    cmdFirstOk && onBattlefield gCmdC7 "Achilles Davenport" &&
    (gCmdC7.player ⟨0⟩).manaPool.blue == 0 && (gCmdC7.player ⟨0⟩).manaPool.black == 0
  mrNormalOk && mrFreerunningOk && mrZeroOk && mrCopyOk && cr1073bOk &&
    escOk && escNoBlueOk && escSelfFizzleOk &&
    ezGrantOk && dualOk && dupDedupOk && cmdTaxOk

/-! ### Section 5: Complete Non-Mana, Mixed, `{X}`, & Fail-Closed Cost Coverage -/

#guard
  let g0 := addPermanent frMain frBasicAssassin ⟨0⟩ ⟨0⟩
  let gHit := frDealUnblockedCombat g0 ⟨0⟩ ⟨1⟩ #[(namedPermanent g0 "Hidden Blade Scout").id]
  let makeCard (name : String) (costLine : String) : CardDef :=
    fromOracle [name, "{4}{B}", "Sorcery", costLine, "Draw a card."]
  -- (a) Pay life (`Freerunning—Pay 2 life.`) & mixed (`Freerunning—{B}, Pay 2 life.`)
  let lifeCard := makeCard "Fr Life" "Freerunning—Pay 2 life."
  let gL0 := addToHand gHit lifeCard ⟨0⟩
  let gL1 := mustApply (mustApply (mustApply gL0 ⟨0⟩ (.cast (handCardNamed gL0 ⟨0⟩ "Fr Life").id))
    ⟨0⟩ (.announceAlternativeCast true)) ⟨0⟩ .pay
  let gLDone := Idle.settle (passBoth gL1) 40
  let lifeOk := (gLDone.player ⟨0⟩).life == 18 && (gLDone.player ⟨0⟩).hand.size == 1
  let mixedCard := makeCard "Fr Mixed" "Freerunning—{B}, Pay 2 life."
  let gMx0 := addToHand (withMana gHit ⟨0⟩ .black 1) mixedCard ⟨0⟩
  let gMx1 := mustApply (mustApply (mustApply gMx0 ⟨0⟩ (.cast (handCardNamed gMx0 ⟨0⟩ "Fr Mixed").id))
    ⟨0⟩ (.announceAlternativeCast true)) ⟨0⟩ .pay
  let gMxDone := Idle.settle (passBoth gMx1) 40
  let mixedOk := (gMxDone.player ⟨0⟩).life == 18 && (gMxDone.player ⟨0⟩).manaPool.black == 0 &&
    (gMxDone.player ⟨0⟩).hand.size == 1
  -- (b) Non-mana `{X}` cost (`Freerunning—Pay X life.`)
  let payXCard := fromOracle [
    "Fr Pay X Life", "{4}{B}", "Sorcery",
    "Freerunning—Pay X life.",
    "You gain X life."
  ]
  let gPx0 := addToHand gHit payXCard ⟨0⟩
  let gPx1 := mustApply (mustApply gPx0 ⟨0⟩ (.cast (handCardNamed gPx0 ⟨0⟩ "Fr Pay X Life").id))
    ⟨0⟩ (.announceAlternativeCast true)
  let pxLateX := gPx1.pending == .chooseX ⟨0⟩
  let gPx2 := mustApply gPx1 ⟨0⟩ (.chooseX 3)
  let gPx3 := mustApply gPx2 ⟨0⟩ .pay
  let gPxDone := Idle.settle (passBoth gPx3) 40
  let payXOk := pxLateX && (gPx3.player ⟨0⟩).life == 17 && (gPxDone.player ⟨0⟩).life == 20
  -- (c) Sacrifice a creature
  let sacCard := makeCard "Fr Sac" "Freerunning—Sacrifice a creature."
  let gSac0 := addToHand gHit sacCard ⟨0⟩
  let gSac1 := mustApply (mustApply gSac0 ⟨0⟩ (.cast (handCardNamed gSac0 ⟨0⟩ "Fr Sac").id))
    ⟨0⟩ (.announceAlternativeCast true)
  let gSacPaid := match gSac1.pending with
    | .resolutionChoice ⟨0⟩ _ =>
      mustApply gSac1 ⟨0⟩ (.choosePermanents #[(namedPermanent gSac1 "Hidden Blade Scout").id])
    | _ => gSac1
  let gSacDone := Idle.settle (passBoth gSacPaid) 40
  let sacOk := !onBattlefield gSacDone "Hidden Blade Scout" && (gSacDone.player ⟨0⟩).hand.size == 1
  -- (d) Discard a card & Discard your hand (including empty hand CR 701.9c)
  let discCard := makeCard "Fr Disc" "Freerunning—Discard a card."
  let gD0 := addToHand (addToHand gHit discCard ⟨0⟩) frBear ⟨0⟩
  let gD1 := mustApply (mustApply gD0 ⟨0⟩ (.cast (handCardNamed gD0 ⟨0⟩ "Fr Disc").id))
    ⟨0⟩ (.announceAlternativeCast true)
  let gDPaid := match gD1.pending with
    | .resolutionChoice ⟨0⟩ _ =>
      mustApply gD1 ⟨0⟩ (.choosePermanents #[(handCardNamed gD1 ⟨0⟩ "Plain Bear").id])
    | _ => gD1
  let gDDone := Idle.settle (passBoth gDPaid) 40
  let discOk := frInGraveyard gDDone ⟨0⟩ "Plain Bear" && (gDDone.player ⟨0⟩).hand.size == 1
  let discHandCard := makeCard "Fr Disc Hand" "Freerunning—Discard your hand."
  let gDh0 := addToHand gHit discHandCard ⟨0⟩
  let gDh1 := mustApply (mustApply gDh0 ⟨0⟩ (.cast (handCardNamed gDh0 ⟨0⟩ "Fr Disc Hand").id))
    ⟨0⟩ (.announceAlternativeCast true)
  let gDhDone := Idle.settle (passBoth gDh1) 40
  let discHandOk := (gDhDone.player ⟨0⟩).hand.size == 1
  -- (e) Tap an untapped creature, Exile a card from graveyard, Remove a +1/+1 counter, Blight 1, Behold an Assassin
  let tapCard := makeCard "Fr Tap" "Freerunning—Tap an untapped creature you control."
  let gTap0 := addToHand (addPermanent gHit frBear ⟨0⟩ ⟨0⟩) tapCard ⟨0⟩
  let gTap1 := mustApply (mustApply gTap0 ⟨0⟩ (.cast (handCardNamed gTap0 ⟨0⟩ "Fr Tap").id))
    ⟨0⟩ (.announceAlternativeCast true)
  let gTapPaid := match gTap1.pending with
    | .resolutionChoice ⟨0⟩ _ =>
      mustApply gTap1 ⟨0⟩ (.choosePermanents #[(namedPermanent gTap1 "Plain Bear").id])
    | _ => gTap1
  let gTapDone := Idle.settle (passBoth gTapPaid) 40
  let tapOk := (namedPermanent gTapDone "Plain Bear").status.tapped && (gTapDone.player ⟨0⟩).hand.size == 1
  let exGyCard := makeCard "Fr ExGy" "Freerunning—Exile a card from your graveyard."
  let gEx0 := addToHand (addToGraveyard gHit frBear ⟨0⟩) exGyCard ⟨0⟩
  let gEx1 := mustApply (mustApply gEx0 ⟨0⟩ (.cast (handCardNamed gEx0 ⟨0⟩ "Fr ExGy").id))
    ⟨0⟩ (.announceAlternativeCast true)
  let gExPaid := match gEx1.pending with
    | .resolutionChoice ⟨0⟩ _ =>
      mustApply gEx1 ⟨0⟩ (.choosePermanents #[(namedGraveyardCard gEx1 ⟨0⟩ "Plain Bear").id])
    | _ => gEx1
  let gExDone := Idle.settle (passBoth gExPaid) 40
  let exGyOk := frInExile gExDone "Plain Bear" && (gExDone.player ⟨0⟩).hand.size == 1
  let blightCard := makeCard "Fr Blight" "Freerunning—Blight 1."
  let gBl0 := addToHand gHit blightCard ⟨0⟩
  let gBl1 := mustApply (mustApply gBl0 ⟨0⟩ (.cast (handCardNamed gBl0 ⟨0⟩ "Fr Blight").id))
    ⟨0⟩ (.announceAlternativeCast true)
  let gBlPaid := match gBl1.pending with
    | .resolutionChoice ⟨0⟩ _ =>
      mustApply gBl1 ⟨0⟩ (.choosePermanents #[(namedPermanent gBl1 "Hidden Blade Scout").id])
    | _ => gBl1
  let gBlDone := Idle.settle (passBoth gBlPaid) 40
  let blightOk := (namedPermanent gBlDone "Hidden Blade Scout").status.minusOneMinusOne == 1 &&
    (gBlDone.player ⟨0⟩).hand.size == 1
  let beholdCard := makeCard "Fr Behold" "Freerunning—Behold an Assassin."
  let gBh0 := addToHand gHit beholdCard ⟨0⟩
  let gBh1 := mustApply (mustApply gBh0 ⟨0⟩ (.cast (handCardNamed gBh0 ⟨0⟩ "Fr Behold").id))
    ⟨0⟩ (.announceAlternativeCast true)
  let gBhDone := Idle.settle (passBoth gBh1) 40
  let beholdOk := (gBhDone.player ⟨0⟩).hand.size == 1
  lifeOk && mixedOk && payXOk && sacOk && discOk && discHandOk &&
    tapOk && exGyOk && blightOk && beholdOk

#guard
  let g0 := addPermanent frMain frBasicAssassin ⟨0⟩ ⟨0⟩
  let gHit := frDealUnblockedCombat g0 ⟨0⟩ ⟨1⟩ #[(namedPermanent g0 "Hidden Blade Scout").id]
  let makeCard (name : String) (costLine : String) : CardDef :=
    fromOracle [name, "{4}{B}", "Sorcery", costLine, "Draw a card."]
  -- (f1) Have an opponent gain 3 life & poison counter cost
  let oppGainCard := makeCard "Fr OppGain" "Freerunning—Have an opponent gain 3 life."
  let gOg0 := addToHand gHit oppGainCard ⟨0⟩
  let gOg1 := mustApply (mustApply gOg0 ⟨0⟩ (.cast (handCardNamed gOg0 ⟨0⟩ "Fr OppGain").id))
    ⟨0⟩ (.announceAlternativeCast true)
  let gOgDone := Idle.settle (passBoth gOg1) 40
  let oppGainOk := (gOgDone.player ⟨1⟩).life == (gHit.player ⟨1⟩).life + 3 && (gOgDone.player ⟨0⟩).hand.size == 1
  let poisCard : CardDef := { frEagleVision with
    name := "Fr Poison"
    keywords := #[Keyword.freerunning (CostSpec.ofItem (.putCounters (.const 2) .poison .payer))] }
  let gPo0 := addToHand gHit poisCard ⟨0⟩
  let gPo1 := mustApply (mustApply gPo0 ⟨0⟩ (.cast (handCardNamed gPo0 ⟨0⟩ "Fr Poison").id))
    ⟨0⟩ (.announceAlternativeCast true)
  let gPoDone := Idle.settle (passBoth gPo1) 40
  let poisOk := (gPoDone.player ⟨0⟩).poison == 2 && (gPoDone.player ⟨0⟩).hand.size == 3
  oppGainOk && poisOk

#guard
  let g0 := addPermanent frMain frBasicAssassin ⟨0⟩ ⟨0⟩
  let gHit := frDealUnblockedCombat g0 ⟨0⟩ ⟨1⟩ #[(namedPermanent g0 "Hidden Blade Scout").id]
  let makeCard (name : String) (costLine : String) : CardDef :=
    fromOracle [name, "{4}{B}", "Sorcery", costLine, "Draw a card."]
  -- (f2) Waterbend {2}: tap 2 untapped creatures via `.convoke` during `.activateManaAbilities`, then `.pay`!
  let wbCard := makeCard "Fr Waterbend" "Freerunning—Waterbend {2}."
  let gWb0 := addToHand (addPermanent (addPermanent gHit frBear ⟨0⟩ ⟨0⟩) frBlueAssassin ⟨0⟩ ⟨0⟩) wbCard ⟨0⟩
  let gWb1 := mustApply (mustApply gWb0 ⟨0⟩ (.cast (handCardNamed gWb0 ⟨0⟩ "Fr Waterbend").id))
    ⟨0⟩ (.announceAlternativeCast true)
  let gWbTap := mustApply gWb1 ⟨0⟩ (.choosePermanents #[
    (namedPermanent gWb1 "Plain Bear").id, (namedPermanent gWb1 "Venetian Assassin").id])
  let gWbPaid := mustApply gWbTap ⟨0⟩ .pay
  let gWbDone := Idle.settle (passBoth gWbPaid) 40
  (namedPermanent gWbDone "Plain Bear").status.tapped && (gWbDone.player ⟨0⟩).hand.size == 1

#guard
  let g0 := addPermanent frMain frBasicAssassin ⟨0⟩ ⟨0⟩
  let gHit := frDealUnblockedCombat g0 ⟨0⟩ ⟨1⟩ #[(namedPermanent g0 "Hidden Blade Scout").id]
  let makeCard (name : String) (costLine : String) : CardDef :=
    fromOracle [name, "{4}{B}", "Sorcery", costLine, "Draw a card."]
  -- (f3) Mill 2 (CR 601.2h phase 2 + short-lib guard) & (g) `{0}`, Phyrexian `{B/P}`, fail-closed `{T}`/`{Q}`
  let millCard := makeCard "Fr Mill" "Freerunning—Mill two cards."
  let gMil0 := addToHand gHit millCard ⟨0⟩
  let preLib := (gMil0.player ⟨0⟩).library.size
  let gMil1 := mustApply (mustApply gMil0 ⟨0⟩ (.cast (handCardNamed gMil0 ⟨0⟩ "Fr Mill").id))
    ⟨0⟩ (.announceAlternativeCast true)
  let gMilDone := Idle.settle (passBoth gMil1) 40
  let millOk := (gMilDone.player ⟨0⟩).library.size == preLib - 3 && (gMilDone.player ⟨0⟩).graveyard.size >= 3
  -- Short library guard (CR 701.17b): with 1 card in library, `Mill two cards` is unpayable!
  let gShort0 := (gHit.player ⟨0⟩).library.foldl (fun acc id =>
    if (acc.player ⟨0⟩).library.size > 1 then (acc.move id .exile none).1 else acc) gHit
  let gShort1 := addToHand (withMana gShort0 ⟨0⟩ .black 5) millCard ⟨0⟩
  let gShortCast := mustApply gShort1 ⟨0⟩ (.cast (handCardNamed gShort1 ⟨0⟩ "Fr Mill").id)
  let shortLibOk := gShortCast.pending != .chooseAlternativeCast ⟨0⟩ .freerunning
  let zeroCard := makeCard "Fr Zero" "Freerunning {0}"
  let gZ0 := addToHand gHit zeroCard ⟨0⟩
  let gZ1 := mustApply (mustApply gZ0 ⟨0⟩ (.cast (handCardNamed gZ0 ⟨0⟩ "Fr Zero").id))
    ⟨0⟩ (.announceAlternativeCast true)
  let gZDone := Idle.settle (passBoth gZ1) 40
  let zeroOk := (gZDone.player ⟨0⟩).hand.size == 1
  let phyCard := makeCard "Fr Phyrexian" "Freerunning {B/P}"
  let gPh0 := addToHand gHit phyCard ⟨0⟩
  let gPh1 := mustApply (mustApply gPh0 ⟨0⟩ (.cast (handCardNamed gPh0 ⟨0⟩ "Fr Phyrexian").id))
    ⟨0⟩ (.announceAlternativeCast true)
  let gPh2 := match gPh1.pending with
    | .resolutionChoice ⟨0⟩ _ => mustApply gPh1 ⟨0⟩ .accept
    | _ => gPh1
  let gPh3 := if gPh2.pending == .activateManaAbilities ⟨0⟩ then mustApply gPh2 ⟨0⟩ .pay else gPh2
  let gPhDone := Idle.settle (passBoth gPh3) 40
  let phyOk := (gPhDone.player ⟨0⟩).life == 18 && (gPhDone.player ⟨0⟩).hand.size == 1
  let badTapCard : CardDef := { frEagleVision with
    name := "Bad Tap Fr", keywords := #[Keyword.freerunning (CostSpec.ofItem .tapSelf)] }
  let badUntapCard : CardDef := { frEagleVision with
    name := "Bad Untap Fr", keywords := #[Keyword.freerunning (CostSpec.ofItem .untapSelf)] }
  let gBt := mustApply (addToHand (withMana gHit ⟨0⟩ .blue 5) badTapCard ⟨0⟩) ⟨0⟩
    (.cast (handCardNamed (addToHand (withMana gHit ⟨0⟩ .blue 5) badTapCard ⟨0⟩) ⟨0⟩ "Bad Tap Fr").id)
  let gBu := mustApply (addToHand (withMana gHit ⟨0⟩ .blue 5) badUntapCard ⟨0⟩) ⟨0⟩
    (.cast (handCardNamed (addToHand (withMana gHit ⟨0⟩ .blue 5) badUntapCard ⟨0⟩) ⟨0⟩ "Bad Untap Fr").id)
  let failClosedOk :=
    gBt.pending != .chooseAlternativeCast ⟨0⟩ .freerunning &&
    gBu.pending != .chooseAlternativeCast ⟨0⟩ .freerunning
  millOk && shortLibOk && zeroOk && phyOk && failClosedOk

/-! ### Section 6: Non-Hand Zones, CR 118.9a Exclusivity, CR 601.2f/118.9d Costs, & Subfaces -/

#guard
  let g0 := addPermanent frMain frBasicAssassin ⟨0⟩ ⟨0⟩
  let gHit := frDealUnblockedCombat g0 ⟨0⟩ ⟨1⟩ #[(namedPermanent g0 "Hidden Blade Scout").id]
  -- (a) Clean exile impulse permission -> Freerunning ALLOWED!
  let (gEx0, exEvObj) := gHit.allocObject frEagleVision ⟨0⟩ .exile (some ⟨0⟩)
  let gEx1 := gEx0.createEffect
    (.permission (some ⟨0⟩) (.playFromExile exEvObj.id { player := ⟨0⟩ }) .untilEndOfTurn)
  let gEx2 := withMana gEx1 ⟨0⟩ .blue 2
  let exCleanPrio := gEx2.hasGameStatePriorityAction ⟨0⟩
  let gEx3 := mustApply gEx2 ⟨0⟩ (.cast exEvObj.id)
  let exCleanOffered := gEx3.pending == .chooseAlternativeCast ⟨0⟩ .freerunning
  let gExDone := Idle.settle (passBoth (mustApply (mustApply gEx3 ⟨0⟩ (.announceAlternativeCast true)) ⟨0⟩ .pay)) 40
  let exCleanOk := exCleanPrio && exCleanOffered && (gExDone.player ⟨0⟩).hand.size == 3
  -- (b) Exile permission `"without paying its mana cost"` -> Freerunning BLOCKED (CR 118.9a)!
  let (gFree0, freeEvObj) := gHit.allocObject frEagleVision ⟨0⟩ .exile (some ⟨0⟩)
  let gFree1 := gFree0.createEffect
    (.permission (some ⟨0⟩) (.playFromExile freeEvObj.id { player := ⟨0⟩, withoutManaCost := true }) .untilEndOfTurn)
  let gFreeCast := mustApply gFree1 ⟨0⟩ (.cast freeEvObj.id)
  let freeBlocksFr := gFreeCast.pending != .chooseAlternativeCast ⟨0⟩ .freerunning
  -- (c) Clean graveyard static permission -> Freerunning ALLOWED; Flashback -> Freerunning BLOCKED (CR 118.9a)!
  let yawgWill : CardDef := fromOracle [
    "Clean GY Perm", "{2}{B}", "Enchantment",
    "You may play cards from your graveyard."
  ]
  let gGy0 := addToGraveyard (addPermanent (withMana gHit ⟨0⟩ .blue 2) yawgWill ⟨0⟩ ⟨0⟩) frEagleVision ⟨0⟩
  let gyEvId := (namedGraveyardCard gGy0 ⟨0⟩ "Eagle Vision").id
  let gyCleanPrio := gGy0.hasGameStatePriorityAction ⟨0⟩
  let gGy1 := mustApply gGy0 ⟨0⟩ (.cast gyEvId)
  let gyCleanOffered := gGy1.pending == .chooseAlternativeCast ⟨0⟩ .freerunning
  let gGyDone := Idle.settle (passBoth (mustApply (mustApply gGy1 ⟨0⟩ (.announceAlternativeCast true)) ⟨0⟩ .pay)) 40
  let gyCleanOk := gyCleanPrio && gyCleanOffered && (gGyDone.player ⟨0⟩).hand.size == 3
  let fbEagle : CardDef := { frEagleVision with
    name := "FB Eagle",
    keywords := frEagleVision.keywords.push (.flashback (CostSpec.ofMana { symbols := #[.generic 2, .colored .blue] })) }
  let gFb0 := addToGraveyard (withMana gHit ⟨0⟩ .blue 3) fbEagle ⟨0⟩
  let gFbCast := mustApply gFb0 ⟨0⟩ (.cast (namedGraveyardCard gFb0 ⟨0⟩ "FB Eagle").id)
  let fbBlocksFr := gFbCast.pending != .chooseAlternativeCast ⟨0⟩ .freerunning
  -- (d) Clean library-top permission -> Freerunning ALLOWED; Bolas's Citadel (pay life alt) -> BLOCKED (CR 118.9a)!
  let futureSight : CardDef := fromOracle [
    "Future Sight Test", "{2}{U}{U}{U}", "Enchantment",
    "You may play lands and cast spells from the top of your library."
  ]
  let gLib0 := addToLibraryTop (addPermanent (withMana gHit ⟨0⟩ .blue 2) futureSight ⟨0⟩ ⟨0⟩) frEagleVision ⟨0⟩
  let topEvId := (gLib0.player ⟨0⟩).library.back!
  let gLib1 := mustApply gLib0 ⟨0⟩ (.cast topEvId)
  let libCleanOk := gLib1.pending == .chooseAlternativeCast ⟨0⟩ .freerunning
  let citadel : CardDef := fromOracle [
    "Citadel Test", "{3}{B}{B}{B}", "Artifact",
    "You may look at the top card of your library any time.",
    "You may play lands and cast spells from the top of your library. If you cast a spell this way, pay life equal to its mana value rather than pay its mana cost."
  ]
  let gCit0 := addToLibraryTop (addPermanent (withMana gHit ⟨0⟩ .blue 2) citadel ⟨0⟩ ⟨0⟩) frEagleVision ⟨0⟩
  let gCit1 := mustApply gCit0 ⟨0⟩ (.cast (gCit0.player ⟨0⟩).library.back!)
  let citadelBlocksFr := gCit1.pending != .chooseAlternativeCast ⟨0⟩ .freerunning
  -- (e) CR 601.2f cost increase (Thalia +{1}), cost reduction (Electromancer -{1}), and CR 118.9d Kicker + Entwine!
  let thalia : CardDef := fromOracle [
    "Thalia Tax Test", "{1}{W}", "Legendary Creature — Human Soldier", "2/1",
    "Noncreature spells your opponents cast cost {1} more to cast."
  ]
  let gTax0 := addToHand (addPermanent (withMana gHit ⟨0⟩ .blue 3) thalia ⟨1⟩ ⟨1⟩) frEagleVision ⟨0⟩
  let gTax1 := mustApply (mustApply (mustApply gTax0 ⟨0⟩
    (.cast (handCardNamed gTax0 ⟨0⟩ "Eagle Vision").id)) ⟨0⟩ (.announceAlternativeCast true)) ⟨0⟩ .pay
  let gTaxDone := Idle.settle (passBoth gTax1) 40
  let taxOk := (gTaxDone.player ⟨0⟩).manaPool.blue == 0 && (gTaxDone.player ⟨0⟩).hand.size == 3
  let elect : CardDef := fromOracle [
    "Electromancer Test", "{U}{R}", "Creature — Goblin Wizard", "2/2",
    "Instant and sorcery spells you cast cost {1} less to cast."
  ]
  let gRed0 := addToHand (addPermanent (withMana gHit ⟨0⟩ .blue 1) elect ⟨0⟩ ⟨0⟩) frEagleVision ⟨0⟩
  let gRed1 := mustApply (mustApply (mustApply gRed0 ⟨0⟩
    (.cast (handCardNamed gRed0 ⟨0⟩ "Eagle Vision").id)) ⟨0⟩ (.announceAlternativeCast true)) ⟨0⟩ .pay
  let gRedDone := Idle.settle (passBoth gRed1) 40
  let redOk := (gRedDone.player ⟨0⟩).manaPool.blue == 0 && (gRedDone.player ⟨0⟩).hand.size == 3
  let kickFr : CardDef := fromOracle [
    "Kicked Freerunner", "{4}{U}", "Sorcery",
    "Kicker {1}",
    "Freerunning {1}{U}",
    "Draw a card. If this spell was kicked, draw two cards."
  ]
  let gK0 := addToHand (withMana gHit ⟨0⟩ .blue 3) kickFr ⟨0⟩
  let gK1 := mustApply (mustApply (mustApply (mustApply gK0 ⟨0⟩
    (.cast (handCardNamed gK0 ⟨0⟩ "Kicked Freerunner").id)) ⟨0⟩ (.announceAlternativeCast true))
    ⟨0⟩ (.announceKicker true)) ⟨0⟩ .pay
  let gKDone := Idle.settle (passBoth gK1) 40
  let kickOk := (gKDone.player ⟨0⟩).manaPool.blue == 0 && (gKDone.player ⟨0⟩).hand.size == 3
  -- (f) Adventure subface isolation: main creature's Freerunning does NOT leak onto its Adventure half;
  --     granted Freerunning on Instant spells DOES apply to the Adventure Instant!
  let advCard : CardDef := fromOracle [
    "Freerunning Adventurer", "{4}{B}", "Creature — Human Assassin", "3/3",
    "Freerunning {1}{B}",
    "//ADV//",
    "Quick Peek", "{2}{U}", "Instant — Adventure",
    "Draw a card."
  ]
  let gAdv0 := addToHand (withMana gHit ⟨0⟩ .blue 3) advCard ⟨0⟩
  let gAdvCast := mustApply gAdv0 ⟨0⟩ (.castAdventure (handCardNamed gAdv0 ⟨0⟩ "Freerunning Adventurer").id)
  let advNoLeak := gAdvCast.pending != .chooseAlternativeCast ⟨0⟩ .freerunning
  let instGrant : CardDef := fromOracle [
    "Instant Freerunner Grant", "{2}{U}", "Enchantment",
    "Instant spells you cast have freerunning {U}."
  ]
  let gAdvG0 := addToHand (addPermanent (withMana gHit ⟨0⟩ .blue 1) instGrant ⟨0⟩ ⟨0⟩) advCard ⟨0⟩
  let advGrantPrio := gAdvG0.hasGameStatePriorityAction ⟨0⟩
  let gAdvG1 := mustApply gAdvG0 ⟨0⟩ (.castAdventure (handCardNamed gAdvG0 ⟨0⟩ "Freerunning Adventurer").id)
  let advGrantOffered := gAdvG1.pending == .chooseAlternativeCast ⟨0⟩ .freerunning
  let gAdvGDone := Idle.settle (passBoth (mustApply (mustApply gAdvG1 ⟨0⟩ (.announceAlternativeCast true)) ⟨0⟩ .pay)) 40
  let advGrantOk := advNoLeak && advGrantPrio && advGrantOffered &&
    (gAdvGDone.player ⟨0⟩).manaPool.blue == 0 && (gAdvGDone.player ⟨0⟩).hand.size == 1
  -- (g) CR 118.6a: No-mana-cost Suspend card with Freerunning (or granted Freerunning) cannot be
  --     cast before qualifying combat damage, CAN be cast via Freerunning after combat damage,
  --     and cannot decline Freerunning (CR 118.6)!
  let noCostFr : CardDef := fromOracle [
    "Suspended Blade", "", "Sorcery",
    "Suspend 3—{U}",
    "Freerunning {U}",
    "Draw two cards."
  ]
  let gNcBefore := addToHand (withMana g0 ⟨0⟩ .blue 3) noCostFr ⟨0⟩
  let ncBlockedBefore := frIsErr (gNcBefore.apply ⟨0⟩ (.cast (handCardNamed gNcBefore ⟨0⟩ "Suspended Blade").id))
  let gNc0 := addToHand (withMana gHit ⟨0⟩ .blue 1) noCostFr ⟨0⟩
  let gNc1 := mustApply gNc0 ⟨0⟩ (.cast (handCardNamed gNc0 ⟨0⟩ "Suspended Blade").id)
  let ncDeclineBlocked := frIsErr (gNc1.apply ⟨0⟩ (.announceAlternativeCast false))
  let gNcDone := Idle.settle (passBoth (mustApply (mustApply gNc1 ⟨0⟩ (.announceAlternativeCast true)) ⟨0⟩ .pay)) 40
  let noManaCostOk := ncBlockedBefore && ncDeclineBlocked &&
    (gNcDone.player ⟨0⟩).manaPool.blue == 0 && (gNcDone.player ⟨0⟩).hand.size == 2
  exCleanOk && freeBlocksFr && gyCleanOk && fbBlocksFr && libCleanOk && citadelBlocksFr &&
    taxOk && redOk && kickOk && advGrantOk && noManaCostOk

/-! ### Section 7: Layers 1a/3/6, `Max speed —`, Reversal, 3-Player FFA, 2HG, & `replayEvents` -/

#guard
  let g0 := addPermanent frMain frBasicAssassin ⟨0⟩ ⟨0⟩
  let gHit := frDealUnblockedCombat g0 ⟨0⟩ ⟨1⟩ #[(namedPermanent g0 "Hidden Blade Scout").id]
  -- (a) Layer 6 `cantHaveKeywords` removes Freerunning on battlefield; `"with freerunning"` / `"without freerunning"` predicates!
  let gPred := addPermanent (addPermanent gHit frBrotherhoodAmbushers ⟨0⟩ ⟨0⟩) frBear ⟨0⟩ ⟨0⟩
  let gCant := gPred.createEffect
    (.gameRule (.cantHaveKeywords ⟨1⟩ { zones := .battlefield, pred := .anyObject } #[Keyword.freerunning {}]) .untilEndOfTurn)
  let cantHaveOk :=
    gPred.hasFreerunning (namedPermanent gPred "Brotherhood Ambushers") &&
    !gCant.hasFreerunning (namedPermanent gCant "Brotherhood Ambushers")
  let withFr := EvalExpr.evalObjectPred gPred { controller := ⟨0⟩ } (.live (namedPermanent gPred "Brotherhood Ambushers"))
    (.hasKeyword (.param .freerunning))
  let withoutFr := !EvalExpr.evalObjectPred gPred { controller := ⟨0⟩ } (.live (namedPermanent gPred "Plain Bear"))
    (.hasKeyword (.param .freerunning))
  -- (b) `Max speed —` (CR 702.178b) grants Freerunning in hand/stack ONLY when speed is 4!
  let maxSpeedFr : CardDef := fromOracle [
    "Max Speed Racer", "{4}{U}", "Sorcery",
    "Max speed — Freerunning {U}",
    "Draw two cards."
  ]
  let gMsLow := addToHand (withMana gHit ⟨0⟩ .blue 5) maxSpeedFr ⟨0⟩
  let gMsLowCast := mustApply gMsLow ⟨0⟩ (.cast (handCardNamed gMsLow ⟨0⟩ "Max Speed Racer").id)
  let msLowBlocked := gMsLowCast.pending != .chooseAlternativeCast ⟨0⟩ .freerunning
  let gMs4 := frWithSpeed gHit ⟨0⟩ 4
  let gMsHigh := addToHand (withMana gMs4 ⟨0⟩ .blue 1) maxSpeedFr ⟨0⟩
  let gMsHigh1 := mustApply gMsHigh ⟨0⟩ (.cast (handCardNamed gMsHigh ⟨0⟩ "Max Speed Racer").id)
  let msHighOffered := gMsHigh1.pending == .chooseAlternativeCast ⟨0⟩ .freerunning
  let gMsDone := Idle.settle (passBoth (mustApply (mustApply gMsHigh1 ⟨0⟩ (.announceAlternativeCast true)) ⟨0⟩ .pay)) 40
  let maxSpeedOk := msLowBlocked && msHighOffered && (gMsDone.player ⟨0⟩).hand.size == 2
  -- (c) Layer 3 text change on *Ezio* (`Assassin → Goblin`): Ezio now grants Freerunning to Goblin spells
  --     (not Assassins!), while Freerunning itself STILL checks Assassin/commander combat damage (CR 612.2)!
  let gTc0 := addPermanent gHit frEzioAuditore ⟨0⟩ ⟨0⟩
  let ezId := (namedPermanent gTc0 "Ezio Freerunning Pattern").id
  let gTc1 := gTc0.createEffect
    (.layered (.objects #[ezId]) (.text (.replaceCreatureType .assassin .goblin)) .untilEndOfTurn)
  let goblinCard : CardDef := fromOracle ["Test Goblin", "{4}{R}", "Creature — Goblin", "3/3"]
  let gTc2 := addToHand (withMana gTc1 ⟨0⟩ .black 2) goblinCard ⟨0⟩
  let gTc3 := mustApply gTc2 ⟨0⟩ (.cast (handCardNamed gTc2 ⟨0⟩ "Test Goblin").id)
  let gTc4 := mustApply (mustApply gTc3 ⟨0⟩ (.announceAlternativeCast true)) ⟨0⟩ .pay
  let gTcDone := Idle.settle (passBoth gTc4) 40
  let layer3EzioOk := gTc3.pending == .chooseAlternativeCast ⟨0⟩ .freerunning && onBattlefield gTcDone "Test Goblin"
  -- (d) CR 734.1 illegal-cast reversal when choosing Freerunning `{1}{U}` with only `{U}` available.
  let gRev0 := addToHand (withMana gHit ⟨0⟩ .blue 1) frEagleVision ⟨0⟩
  let gRev1 := mustApply gRev0 ⟨0⟩ (.cast (handCardNamed gRev0 ⟨0⟩ "Eagle Vision").id)
  let gRev2 := mustApply gRev1 ⟨0⟩ (.announceAlternativeCast true)
  let gRev3 := mustApply gRev2 ⟨0⟩ .pay
  let reversalOk :=
    gRev3.pending == .none && gRev3.stack.isEmpty &&
    frInHand gRev3 ⟨0⟩ "Eagle Vision" && (gRev3.player ⟨0⟩).manaPool.blue == 1
  -- (e) 3-player FFA (CR 800.4a / 800.4i):
  --     1. P0's Assassin deals lethal combat damage to P1 -> P1 loses and leaves the game ->
  --        P0 STILL has `freerunningConditionMet == true` and casts *Eagle Vision* for `{1}{U}`!
  let g3pBase := skipTo miniThreePlayer .precombatMain 40
  let p0 := g3pBase.activePlayer
  let others := g3pBase.apnapOrder.filter (· != p0)
  let p1 := others[0]!
  let p2 := others[1]!
  let g3p0 := addPermanent g3pBase frBasicAssassin p0 p0
  let g3p1 := g3p0.loseLife p1 ((g3p0.player p1).life.toNat - 2)
  let g3pHit := frDealUnblockedCombat g3p1 p0 p1 #[(namedPermanent g3p1 "Hidden Blade Scout").id]
  let p1Dead := (g3pHit.findPlayer? p1).any (·.leftTheGame)
  let p0MetAfterKill := g3pHit.freerunningConditionMet p0 && !g3pHit.freerunningConditionMet p2
  let g3p2 := addToHand (withMana g3pHit p0 .blue 2) frEagleVision p0
  let g3p3 := mustApply (mustApply (mustApply g3p2 p0
    (.cast (handCardNamed g3p2 p0 "Eagle Vision").id)) p0 (.announceAlternativeCast true)) p0 .pay
  let g3pDone := Idle.settle (mustApply (mustApply g3p3 p0 .pass) p2 .pass) 40
  let ffaKillOk := p1Dead && p0MetAfterKill && (g3pDone.player p0).manaPool.blue == 0
  --     2. Mid-`.freerunningCost` departure clears pending cleanly (CR 800.4a).
  let g3pEz := addToHand (addPermanent (withMana g3pHit p0 .black 2) frEzioAuditore p0 p0) frAchillesDavenport p0
  let g3pOpt := mustApply (mustApply g3pEz p0
    (.cast (handCardNamed g3pEz p0 "Achilles Davenport").id)) p0 (.announceAlternativeCast true)
  let g3pConc := mustApply g3pOpt p0 .concede
  let ffaLeaveOk :=
    (match g3pOpt.pending with | .resolutionChoice q (.chooseOption (.freerunningCost _)) => q == p0 | _ => false) &&
    g3pConc.pending == .none
  -- (f) Two-Headed Giant (CR 810.5 / 102.3): Head 0's Assassin deals combat damage ->
  --     Head 0 has `freerunningConditionMet == true`, teammate Head 1 has `freerunningConditionMet == false`!
  let g2h0 := skipTo miniTwoHeadedGiant .precombatMain 40
  let h0 := g2h0.activePlayer
  let mate := (g2h0.livingPlayers.find? fun pl => pl.id != h0 && g2h0.areTeammates h0 pl.id).get!.id
  let oppH := (g2h0.livingPlayers.find? fun pl => pl.id != h0 && !g2h0.areTeammates h0 pl.id).get!.id
  let g2h1 := addPermanent g2h0 frBasicAssassin h0 h0
  let g2hHit := frDealUnblockedCombat g2h1 h0 oppH #[(namedPermanent g2h1 "Hidden Blade Scout").id]
  let twoHgOk := g2hHit.freerunningConditionMet h0 && !g2hHit.freerunningConditionMet mate &&
    !g2hHit.freerunningConditionMet oppH
  -- (g) `Game.replayEvents` determinism across combat damage + Freerunning cast + resolution!
  let gRep0 := addToHand (withMana gHit ⟨0⟩ .red 5) frMonasteryRaid ⟨0⟩
  let gRep1 := mustApply (mustApply (mustApply (mustApply gRep0 ⟨0⟩
    (.cast (handCardNamed gRep0 ⟨0⟩ "Monastery Raid").id)) ⟨0⟩ (.announceAlternativeCast true))
    ⟨0⟩ (.chooseX 3)) ⟨0⟩ .pay
  let gRepDone := Idle.settle (passBoth gRep1) 40
  let replayed := g0.replayEvents (gRepDone.events.extract g0.events.size gRepDone.events.size)
  let replayOk :=
    replayed.freerunningConditionMet ⟨0⟩ &&
    (replayed.zoneObjects .exile).size == (gRepDone.zoneObjects .exile).size &&
    (replayed.player ⟨0⟩).manaPool.red == (gRepDone.player ⟨0⟩).manaPool.red &&
    replayed.events.size == gRepDone.events.size
  cantHaveOk && withFr && withoutFr && maxSpeedOk && layer3EzioOk && reversalOk &&
    ffaKillOk && ffaLeaveOk && twoHgOk && replayOk

end Mtg.Engine.Tests
