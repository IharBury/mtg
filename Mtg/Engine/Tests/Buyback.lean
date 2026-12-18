import Mtg.Engine.Catalog
import Mtg.Engine.Catalog.FoundationsCommander
import Mtg.Engine.Game
import Mtg.Engine.Agent
import Mtg.Engine.Tests.Common

/-!
# Buyback (CR 702.27)

End-to-end parser, canonical `ToOracle` round-trip, and runtime gameplay tests
covering **CR 702.27** (**CR 702.27a**) and related rules interactions:

1. **Parser, AST, `HasTextChange`, Commander Color Identity (CR 903.4), Negative Parse Guards,
   & Canonical `ToOracle` Round-Trips**:
   - Official Gatherer Buyback cards verified verbatim (including reminder-text stripping and
     canonical `renderFullOracle` round-trips):
     *Allay*, *Brush with Death*, *Capsize*, *Constant Mists*, *Disturbed Burial*, *Elvish Fury*,
     *Evincar's Justice*, *Fanning the Flames*, *Forbid*, *Haze of Rage*, *Lab Rats*, *Mind Games*,
     *Mystic Speculation*, *Reaping the Rewards*, *Reiterate*, *Searing Touch*, *Shattering Pulse*,
     *Slaughter*, *Sprout Swarm*, *Walk the Aeons*, *Whispers of the Muse*, and *Wurmcalling*
   - Synthetic non-mana, mixed, `{0}`, `{X}`, Phyrexian, hybrid, waterbend, mill, energy, poison,
     behold, opponent-life-gain, discard-hand, and multi-instance Buyback cards
   - `ParamKeywordTag.buyback`, `Keyword.buyback`, `KeywordAbility.{isBuyback,buybackCosts,
     hasBuyback,isCumulative,expand,matchesTag}`, `CardDef.{buybackCosts,hasBuyback}`,
     `Deck.keywordColors` (CR 903.4), Layer-3 `HasTextChange`, and negative parse guards
2. **Core CR 702.27a Lifecycle — Paid vs. Declined, Repeated Casts, Countered, Fizzle (CR 608.2b),
   Self-Exile During Resolution, Owner's Hand vs. Controller's Hand, & Stack MV (CR 202.3)**:
   - *Searing Touch* declined (`{R}` → graveyard) vs. paid (`{4}{R}` → returns to owner's hand as
     a new object per CR 400.7, immediately recastable)
   - *Capsize* paid (`{4}{U}{U}` → bounces permanent & returns to hand; stack MV remains `3`, CR 202.3)
   - Countered bought-back spell (*Counterspell*) → graveyard, NOT hand
   - Fizzled bought-back spell (CR 608.2b, all targets illegal) → graveyard, NOT hand
   - Spell exiling itself during resolution → stays exiled, NOT hand
   - Opponent casting owner's Buyback spell and paying Buyback → returns to **owner's** hand
3. **Complete Non-Mana, Mixed, `{0}`, Hybrid, Phyrexian, & `{X}` Buyback Costs + CR 601.2h Ordering**:
   - *Reaping the Rewards* (`Buyback—Sacrifice a land.`), *Constant Mists*, *Walk the Aeons*
     (`Buyback—Sacrifice three Islands.`), *Slaughter* (`Buyback—Pay 4 life.`), *Forbid*
     (`Buyback—Discard two cards.`)
   - Full non-mana & mixed cost matrix: discard hand (full & empty), exile graveyard, return land,
     tap creatures, mill, behold, have opponent gain life, poison counter, pay `{E}{E}`, waterbend,
     `{0}`, hybrid `{U/R}`, Phyrexian `{R/P}`, mixed `{1}, Pay 2 life, Discard a card`
   - `{X}` in base mana cost (*Fanning the Flames*, *Wurmcalling*), `{X}` only in Buyback cost
     (`Buyback {X}`, `Buyback—Pay X life`), shared `{X}` in both (CR 107.3a), and CR 107.3b zero-X
     lock when cast without paying mana cost
   - CR 601.2h two-phase ordering (sacrifice runs before mill and pauses across replacements)
4. **Multiple Cumulative Instances (CR 113.2c), CR 601.2f Modifiers, Convoke, Storm, Entwine/Escalate
   Composition, CR 118.9d Alternative Costs, & CR 707.10 Spell Copies**:
   - Two identical `Buyback {2}` instances (all 4 accept/decline subsets) and two distinct instances
   - *Sprout Swarm* (`Convoke` + `Buyback {3}`): Convoke helps pay combined `{4}{G}` total cost
   - *Haze of Rage* (`Buyback {2}` + `Storm`) and *Reiterate* (`Buyback {3}`): spell copies copy
     `wasBuybackPaid` (CR 707.10), move to their owner's hand on resolution via CR 702.27a
     (ignoring *Rest in Peace*'s "card or token" replacement per CR 108.2b / 111.1 / 111.13 while
     still competing at CR 616.1e against Omen per CR 721.3c–d), then cease to exist via
     CR 704.5e / CR 707.10a SBAs
   - CR 601.2f cost reduction (`-{1}`) & cost increase (`+{1}`) applying to combined cost
   - CR 118.9d alternative costs + Buyback: `"without paying its mana cost"`, Escape (returns to
     hand), Madness (returns to hand), Flashback (CR 702.34a), Jump-start (CR 702.133a),
     Harmonize (CR 702.180a), and Aftermath (CR 702.127a) — all four leave-stack exile replacements
     compete with Buyback at CR 616.1e and still exile via CR 616.1f if Buyback is chosen first
   - Modal Entwine + Buyback and Escalate + Buyback composition
5. **CR 616.1e Replacement Effect Interactions**:
   - Buyback vs. *Rest in Peace* (`exileInsteadOfGraveyard`): controller chooses hand vs. exile
   - Buyback vs. Rebound (CR 702.88a): controller chooses hand vs. exile-with-rebound (and on next
     upkeep's rebound cast from exile, paying Buyback returns it to hand)
   - Buyback vs. Adventure (CR 716.3d) and Buyback vs. Omen (CR 721.3d): controller chooses hand
     vs. Adventure exile (with `fromAdventure` permission) / Omen shuffle
   - Buyback vs. *Beam me up* (CR 702.196a): CR 616.1f re-applies stack-leave exile even if Buyback
     is chosen first
6. **Layers 3 & 6, CR 734.1 Reversal, Multiplayer (3-Player FFA & 2HG), `Agent.choose`, & Replay**:
   - Static battlefield grant (`gainAsYouCast := false` intact vs. destroyed mid-stack), static
     `gainAsYouCast := true` persisting after grantor leaves, one-shot `nextSpellHasKeyword` grant,
     Layer-6 `loseKeywords` / `loseAllAbilities` stripping Buyback mid-stack, `cantHaveKeywords`,
     `Max speed — Buyback {2}` (CR 702.178a–b), and Layer-3 `TextChange` (`Island → Mountain`)
   - CR 734.1 reversal on insufficient mana, life / `cantLoseLife`, cards to discard, lands to
     sacrifice, `cantSacrificeObject`, energy `{E}`, and short-library mill
   - 3-player FFA & Two-Headed Giant per-head isolation (CR 810.5)
   - `Agent.choose` and `Game.replayEvents` determinism
-/

namespace Mtg.Engine.Tests.Buyback

open Mtg.Engine
open Mtg.Engine.Catalog
open Mtg.Engine.Tests

private def bbMain : Game :=
  emptyHand (emptyHand (skipTo started .precombatMain 40) ⟨0⟩) ⟨1⟩

private def bbEveryColor (g : Game) (p : PlayerId) (n : Nat) : Game :=
  [Color.white, .blue, .black, .red, .green].foldl (fun acc c => withMana acc p c n) g

private def bbRoundtripOk (c : CardDef) : Bool :=
  c.modellingError?.isNone &&
    match parseOracleCard c.renderFullOracle with
    | .ok c2 => c2 == c
    | .error _ => false

private def bbIsErr {ε α : Type} : Except ε α → Bool
  | .error _ => true
  | .ok _ => false

private def bbWithSpeed (g : Game) (p : PlayerId) (s : Nat) : Game :=
  { g with players := g.players.map fun pl => if pl.id == p then { pl with speed := some s } else pl }

private def bbClearLibrary (g : Game) (p : PlayerId) : Game :=
  (g.player p).library.foldl (fun acc id => (acc.move id .exile none).1) g

private def bbPassTo (g : Game) (p : PlayerId) : Game :=
  let rec go (g : Game) : Nat → Game
    | 0 => g
    | n + 1 =>
      if g.priority == p || g.over then g
      else go (mustApply g g.priority .pass) n
  go g 8

private def bbCastInHand (g : Game) (p : PlayerId) (card : CardDef) (manaN : Nat := 10) :
    Game × ObjectId :=
  let g0 := bbPassTo g p
  let g1 := addToHand (if manaN > 0 then bbEveryColor g0 p manaN else g0) card p
  let cid := (handCardNamed g1 p card.name).id
  let g2 := mustApply g1 p (.cast cid)
  (g2, (g2.proposedSpell.map (·.spellId)).getD cid)

private def bbResolveStack (g : Game) (steps : Nat := 8) : Game :=
  match steps with
  | 0 => g
  | n + 1 =>
    if g.over || g.pending != .none || g.stack.isEmpty then g
    else bbResolveStack (mustApply g g.priority .pass) n

private def bbFinishCast (g : Game) (p : PlayerId) : Game :=
  if g.pending == .activateManaAbilities p then mustApply g p .pay else g

private def bbHandCountNamed (g : Game) (p : PlayerId) (nm : String) : Nat :=
  ((g.player p).hand.filter fun id => (g.findObject? id).any (·.name == nm)).size

private def bbGyCountNamed (g : Game) (p : PlayerId) (nm : String) : Nat :=
  ((g.player p).graveyard.filter fun id => (g.findObject? id).any (·.name == nm)).size

private def bbExileCountNamed (g : Game) (nm : String) : Nat :=
  (g.zoneObjects .exile |>.filter (·.name == nm)).size

private def bbHasChoiceKind (g : Game) (k : ReplacementEffectKind) : Bool :=
  match g.pending with
  | .chooseReplacement _ cs => cs.any (·.kind == k)
  | _ => false

private def bbChooseRepl (g : Game) (p : PlayerId) (k : ReplacementEffectKind) : Game :=
  match g.pending with
  | .chooseReplacement _ cs =>
    match cs.find? (·.kind == k) with
    | some rid => mustApply g p (.chooseReplacement rid)
    | none => g
  | _ => g

/-- Verify that a resolving spell copy named `name` moved from `.stack` to `dest` (preserving
`isCopy = true`) and subsequently ceased to exist from `dest` via CR 704.5e / 707.10a SBA. -/
private def bbCopyMovedAndCeased (g : Game) (name : String) (dest : Zone) : Bool :=
  let indexed := g.events.toList.zipIdx
  let movedCopies := indexed.filterMap fun (e, moveIdx) =>
    match e with
    | .rules _ (.zone (.moved before after .stack toZone _ _ _ _ _)) _ _ =>
      if before.isCopy && after.isCopy && before.name == name && toZone == dest then
        after.id.map (fun cid => (cid, moveIdx))
      else none
    | _ => none
  !movedCopies.isEmpty &&
    movedCopies.all fun (cid, moveIdx) =>
      indexed.any fun (e, ceaseIdx) =>
        ceaseIdx > moveIdx &&
          match e with
          | .rules _ (.zone (.ceasedToExist eo)) (.stateBased .copyOutsideStackOrBf) _ =>
            eo.id == some cid && eo.isCopy && eo.zone == dest
          | _ => false

-- ============================================================================
-- Official Gatherer Buyback Cards
-- ============================================================================

private def bbSearingTouch : CardDef :=
  fromOracle [
    "Searing Touch",
    "{R}",
    "Instant",
    "Buyback {4} (You may pay an additional {4} as you cast this spell. If you do, put this card into your hand as it resolves.)",
    "Searing Touch deals 1 damage to any target."
  ]

private def bbCapsize : CardDef :=
  fromOracle [
    "Capsize",
    "{1}{U}{U}",
    "Instant",
    "Buyback {3} (You may pay an additional {3} as you cast this spell. If you do, put this card into your hand as it resolves.)",
    "Return target permanent to its owner's hand."
  ]

private def bbWhispersOfTheMuse : CardDef :=
  fromOracle [
    "Whispers of the Muse",
    "{U}",
    "Instant",
    "Buyback {5} (You may pay an additional {5} as you cast this spell. If you do, put this card into your hand as it resolves.)",
    "Draw a card."
  ]

private def bbElvishFury : CardDef :=
  fromOracle [
    "Elvish Fury",
    "{G}",
    "Instant",
    "Buyback {4} (You may pay an additional {4} as you cast this spell. If you do, put this card into your hand as it resolves.)",
    "Target creature gets +2/+2 until end of turn."
  ]

private def bbAllay : CardDef :=
  fromOracle [
    "Allay",
    "{1}{W}",
    "Instant",
    "Buyback {3} (You may pay an additional {3} as you cast this spell. If you do, put this card into your hand as it resolves.)",
    "Destroy target enchantment."
  ]

private def bbShatteringPulse : CardDef :=
  fromOracle [
    "Shattering Pulse",
    "{1}{R}",
    "Instant",
    "Buyback {3} (You may pay an additional {3} as you cast this spell. If you do, put this card into your hand as it resolves.)",
    "Destroy target artifact."
  ]

private def bbMindGames : CardDef :=
  fromOracle [
    "Mind Games",
    "{U}",
    "Instant",
    "Buyback {2}{U} (You may pay an additional {2}{U} as you cast this spell. If you do, put this card into your hand as it resolves.)",
    "Tap target artifact, creature, or land."
  ]

private def bbMysticSpeculation : CardDef :=
  fromOracle [
    "Mystic Speculation",
    "{U}",
    "Sorcery",
    "Buyback {2} (You may pay an additional {2} as you cast this spell. If you do, put this card into your hand as it resolves.)",
    "Scry 3."
  ]

private def bbFanningTheFlames : CardDef :=
  fromOracle [
    "Fanning the Flames",
    "{X}{R}{R}",
    "Sorcery",
    "Buyback {3} (You may pay an additional {3} as you cast this spell. If you do, put this card into your hand as it resolves.)",
    "Fanning the Flames deals X damage to any target."
  ]

private def bbSproutSwarm : CardDef :=
  fromOracle [
    "Sprout Swarm",
    "{1}{G}",
    "Instant",
    "Convoke (Your creatures can help cast this spell. Each creature you tap while casting this spell pays for {1} or one mana of that creature's color.)",
    "Buyback {3} (You may pay an additional {3} as you cast this spell. If you do, put this card into your hand as it resolves.)",
    "Create a 1/1 green Saproling creature token."
  ]

private def bbHazeOfRage : CardDef :=
  fromOracle [
    "Haze of Rage",
    "{1}{R}",
    "Sorcery",
    "Buyback {2} (You may pay an additional {2} as you cast this spell. If you do, put this card into your hand as it resolves.)",
    "Storm (When you cast this spell, copy it for each spell cast before it this turn.)",
    "Creatures you control get +1/+0 until end of turn."
  ]

private def bbReiterate : CardDef :=
  fromOracle [
    "Reiterate",
    "{1}{R}{R}",
    "Instant",
    "Buyback {3} (You may pay an additional {3} as you cast this spell. If you do, put this card into your hand as it resolves.)",
    "Copy target instant or sorcery spell. You may choose new targets for the copy."
  ]

private def bbEvincarsJustice : CardDef :=
  fromOracle [
    "Evincar's Justice",
    "{2}{B}{B}",
    "Sorcery",
    "Buyback {3} (You may pay an additional {3} as you cast this spell. If you do, put this card into your hand as it resolves.)",
    "Evincar's Justice deals 2 damage to each creature and each player."
  ]

private def bbBrushWithDeath : CardDef :=
  fromOracle [
    "Brush with Death",
    "{2}{B}",
    "Sorcery",
    "Buyback {2}{B} (You may pay an additional {2}{B} as you cast this spell. If you do, put this card into your hand as it resolves.)",
    "Target opponent loses 2 life and you gain 2 life."
  ]

private def bbLabRats : CardDef :=
  fromOracle [
    "Lab Rats",
    "{B}",
    "Sorcery",
    "Buyback {4} (You may pay an additional {4} as you cast this spell. If you do, put this card into your hand as it resolves.)",
    "Create a 1/1 black Rat creature token."
  ]

private def bbDisturbedBurial : CardDef :=
  fromOracle [
    "Disturbed Burial",
    "{1}{B}",
    "Sorcery",
    "Buyback {3} (You may pay an additional {3} as you cast this spell. If you do, put this card into your hand as it resolves.)",
    "Return target creature card from your graveyard to your hand."
  ]

private def bbWurmcalling : CardDef :=
  fromOracle [
    "Wurmcalling",
    "{X}{G}",
    "Sorcery",
    "Buyback {2}{G} (You may pay an additional {2}{G} as you cast this spell. If you do, put this card into your hand as it resolves.)",
    "Create an X/X green Wurm creature token."
  ]

private def bbConstantMists : CardDef :=
  fromOracle [
    "Constant Mists",
    "{1}{G}",
    "Instant",
    "Buyback—Sacrifice a land. (You may sacrifice a land in addition to any other costs as you cast this spell. If you do, put this card into your hand as it resolves.)",
    "Prevent all combat damage that would be dealt this turn."
  ]

private def bbReapingTheRewards : CardDef :=
  fromOracle [
    "Reaping the Rewards",
    "{W}",
    "Instant",
    "Buyback—Sacrifice a land. (You may sacrifice a land in addition to any other costs as you cast this spell. If you do, put this card into your hand as it resolves.)",
    "You gain 2 life."
  ]

private def bbWalkTheAeons : CardDef :=
  fromOracle [
    "Walk the Aeons",
    "{4}{U}{U}",
    "Sorcery",
    "Buyback—Sacrifice three Islands. (You may sacrifice three Islands in addition to any other costs as you cast this spell. If you do, put this card into your hand as it resolves.)",
    "Target player takes an extra turn after this one."
  ]

private def bbSlaughter : CardDef :=
  fromOracle [
    "Slaughter",
    "{2}{B}{B}",
    "Instant",
    "Buyback—Pay 4 life. (You may pay 4 life in addition to any other costs as you cast this spell. If you do, put this card into your hand as it resolves.)",
    "Destroy target nonblack creature. It can't be regenerated."
  ]

private def bbForbid : CardDef :=
  fromOracle [
    "Forbid",
    "{1}{U}{U}",
    "Instant",
    "Buyback—Discard two cards. (You may discard two cards in addition to any other costs as you cast this spell. If you do, put this card into your hand as it resolves.)",
    "Counter target spell."
  ]

private def bbAllOfficialCards : Array CardDef := #[
  bbAllay, bbBrushWithDeath, bbCapsize, bbConstantMists, bbDisturbedBurial,
  bbElvishFury, bbEvincarsJustice, bbFanningTheFlames, bbForbid, bbHazeOfRage,
  bbLabRats, bbMindGames, bbMysticSpeculation, bbReapingTheRewards, bbReiterate,
  bbSearingTouch, bbShatteringPulse, bbSlaughter, bbSproutSwarm, bbWalkTheAeons,
  bbWhispersOfTheMuse, bbWurmcalling
]

-- ============================================================================
-- Helper Fixtures
-- ============================================================================

private def bbForest : CardDef :=
  { name := "Forest", supertypes := #[.basic], types := #[.land], subtypes := #[.forest] }

private def bbIsland : CardDef :=
  { name := "Island", supertypes := #[.basic], types := #[.land], subtypes := #[.island] }

private def bbMountain : CardDef :=
  { name := "Mountain", supertypes := #[.basic], types := #[.land], subtypes := #[.mountain] }

private def bbBear : CardDef :=
  fromOracle ["Grizzly Bears", "{1}{G}", "Creature — Bear", "2/2"]

private def bbDragon : CardDef :=
  fromOracle ["Shivan Dragon Test", "{4}{R}{R}", "Creature — Dragon", "5/5", "Flying"]

private def bbCounterspell : CardDef :=
  fromOracle ["Counterspell", "{U}{U}", "Instant", "Counter target spell."]

private def bbMurder : CardDef :=
  fromOracle ["Murder", "{1}{B}{B}", "Instant", "Destroy target creature."]

private def bbRestInPeace : CardDef :=
  fromOracle [
    "Rest in Peace Test",
    "{1}{W}",
    "Enchantment",
    "If a card or token would be put into a graveyard from anywhere, exile it instead."
  ]

private def bbFillerCard : CardDef :=
  fromOracle ["Plains Filler", "{W}", "Sorcery", "You gain 1 life."]

private def bbCantSacAura : CardDef :=
  { name := "Cant Sac Lands Test"
    manaCost := ManaCost.ofGeneric 1
    types := #[.enchantment]
    staticAbilities := #[.ruleModifying none (.player (.cantSacrifice .you (.hasType .land)))] }

private def bbCantLoseLifePerm : CardDef :=
  { name := "Cant Lose Life Test"
    manaCost := ManaCost.ofGeneric 1
    types := #[.artifact]
    staticAbilities := #[.ruleModifying none (.player (.cantLoseLife .you))] }

private def bbCostReducer : CardDef :=
  fromOracle [
    "Goblin Electromancer Test",
    "{U}{R}",
    "Creature — Goblin Wizard",
    "2/2",
    "Instant and sorcery spells you cast cost {1} less to cast."
  ]

private def bbCostIncreaser : CardDef :=
  fromOracle [
    "Thalia Tax Test",
    "{1}{W}",
    "Creature — Human Soldier",
    "2/1",
    "Noncreature spells your opponents cast cost {1} more to cast."
  ]

private def bbSelfExileBuyback : CardDef :=
  fromOracle [
    "Self-Exile Buyback Test",
    "{U}",
    "Instant",
    "Buyback {2}",
    "You gain 1 life. Exile Self-Exile Buyback Test."
  ]

private def bbDualIdentical : CardDef :=
  fromOracle [
    "Dual Identical Buyback Test",
    "{R}",
    "Instant",
    "Buyback {2}",
    "Buyback {2}",
    "You gain 1 life."
  ]

private def bbDualDistinct : CardDef :=
  fromOracle [
    "Dual Distinct Buyback Test",
    "{B}",
    "Instant",
    "Buyback {1}",
    "Buyback—Pay 2 life.",
    "You gain 1 life."
  ]

private def bbZeroCost : CardDef :=
  fromOracle [
    "Zero Buyback Test",
    "{W}",
    "Instant",
    "Buyback {0}",
    "You gain 1 life."
  ]

private def bbHybridBuyback : CardDef :=
  fromOracle [
    "Hybrid Buyback Test",
    "{R}",
    "Instant",
    "Buyback {U/R}",
    "You gain 1 life."
  ]

private def bbPhyrexianBuyback : CardDef :=
  fromOracle [
    "Phyrexian Buyback Test",
    "{R}",
    "Instant",
    "Buyback {R/P}",
    "You gain 1 life."
  ]

private def bbMixedBuyback : CardDef :=
  fromOracle [
    "Mixed Buyback Test",
    "{B}",
    "Instant",
    "Buyback—{1}, Pay 2 life, Discard a card.",
    "You gain 1 life."
  ]

private def bbXOnlyBuyback : CardDef :=
  fromOracle [
    "X-Only Buyback Test",
    "{R}",
    "Instant",
    "Buyback {X}",
    "X-Only Buyback Test deals X damage to any target."
  ]

private def bbPayXLifeBuyback : CardDef :=
  fromOracle [
    "Pay-X-Life Buyback Test",
    "{B}",
    "Instant",
    "Buyback—Pay X life.",
    "You gain 1 life."
  ]

private def bbSharedXBuyback : CardDef :=
  fromOracle [
    "Shared-X Buyback Test",
    "{X}{R}",
    "Instant",
    "Buyback {X}",
    "Shared-X Buyback Test deals X damage to any target."
  ]

private def bbDiscardHandBuyback : CardDef :=
  fromOracle [
    "Discard-Hand Buyback Test",
    "{B}",
    "Instant",
    "Buyback—Discard your hand.",
    "You gain 1 life."
  ]

private def bbExileGyBuyback : CardDef :=
  fromOracle [
    "Exile-GY Buyback Test",
    "{B}",
    "Instant",
    "Buyback—Exile two cards from your graveyard.",
    "You gain 1 life."
  ]

private def bbReturnLandBuyback : CardDef :=
  fromOracle [
    "Return-Land Buyback Test",
    "{U}",
    "Instant",
    "Buyback—Return a land you control to its owner's hand.",
    "You gain 1 life."
  ]

private def bbTapTwoBuyback : CardDef :=
  fromOracle [
    "Tap-Two Buyback Test",
    "{W}",
    "Instant",
    "Buyback—Tap two untapped creatures you control.",
    "You gain 1 life."
  ]

private def bbMillBuyback : CardDef :=
  fromOracle [
    "Mill Buyback Test",
    "{U}",
    "Instant",
    "Buyback—Mill two cards.",
    "You gain 1 life."
  ]

private def bbSacAndMillBuyback : CardDef :=
  fromOracle [
    "Sac-And-Mill Buyback Test",
    "{G}",
    "Instant",
    "Buyback—Mill two cards, Sacrifice a land.",
    "You gain 1 life."
  ]

private def bbBeholdBuyback : CardDef :=
  fromOracle [
    "Behold Buyback Test",
    "{R}",
    "Instant",
    "Buyback—Behold a Dragon.",
    "You gain 1 life."
  ]

private def bbOppGainLifeBuyback : CardDef :=
  fromOracle [
    "Opp-Gain-Life Buyback Test",
    "{W}",
    "Instant",
    "Buyback—Have an opponent gain 3 life.",
    "You gain 1 life."
  ]

private def bbPoisonBuyback : CardDef :=
  fromOracle [
    "Poison Buyback Test",
    "{B}",
    "Instant",
    "Buyback—Get a poison counter.",
    "You gain 1 life."
  ]

private def bbEnergyBuyback : CardDef :=
  fromOracle [
    "Energy Buyback Test",
    "{U}",
    "Instant",
    "Buyback—Pay {E}{E}.",
    "You gain 1 life."
  ]

private def bbWaterbendBuyback : CardDef :=
  fromOracle [
    "Waterbend Buyback Test",
    "{U}",
    "Instant",
    "Buyback—Waterbend {2}.",
    "You gain 1 life."
  ]

private def bbReboundBuyback : CardDef :=
  fromOracle [
    "Rebound Buyback Test",
    "{U}",
    "Instant",
    "Rebound",
    "Buyback {2}",
    "You gain 2 life."
  ]

private def bbFlashbackBuyback : CardDef :=
  fromOracle [
    "Flashback Buyback Test",
    "{R}",
    "Instant",
    "Buyback {2}",
    "Flashback {1}{R}",
    "You gain 1 life."
  ]

private def bbJumpStartBuyback : CardDef :=
  fromOracle [
    "Jump-Start Buyback Test",
    "{U}",
    "Instant",
    "Buyback {2}",
    "Jump-start",
    "You gain 1 life."
  ]

private def bbHarmonizeBuyback : CardDef :=
  fromOracle [
    "Harmonize Buyback Test",
    "{R}",
    "Sorcery",
    "Buyback {2}",
    "Harmonize {1}{R}",
    "You gain 1 life."
  ]

private def bbAftermathBuyback : CardDef :=
  fromOracle [
    "Before Test",
    "{W}",
    "Sorcery",
    "You gain 1 life.",
    "//SPLIT//",
    "After Buyback Test",
    "{R}",
    "Sorcery",
    "Aftermath",
    "Buyback {2}",
    "You gain 1 life."
  ]

private def bbEscapeBuyback : CardDef :=
  fromOracle [
    "Escape Buyback Test",
    "{R}",
    "Instant",
    "Buyback {2}",
    "Escape—{1}{R}, Exile two other cards from your graveyard.",
    "You gain 1 life."
  ]

private def bbMadnessBuyback : CardDef :=
  fromOracle [
    "Madness Buyback Test",
    "{1}{R}",
    "Instant",
    "Buyback {2}",
    "Madness {R}",
    "You gain 1 life."
  ]

private def bbBeamMeUpBuyback : CardDef :=
  { name := "Beam-Me-Up Buyback Test"
    manaCost := ManaCost.ofColor .blue
    types := #[.instant]
    keywords := #[Keyword.buyback (CostSpec.ofGeneric 2), .beamMeUp (CostSpec.ofMana (ManaCost.ofColor .blue))]
    spellAbility := some { effect := { body := .life (.gain .you (.const 1)) } } }

private def bbEntwineBuyback : CardDef :=
  fromOracle [
    "Entwine Buyback Test",
    "{W}",
    "Instant",
    "Choose one —",
    "• You gain 2 life.",
    "• Draw a card.",
    "Entwine {1}",
    "Buyback {2}"
  ]

private def bbEscalateBuyback : CardDef :=
  fromOracle [
    "Escalate Buyback Test",
    "{W}",
    "Instant",
    "Escalate {1}",
    "Buyback {2}",
    "Choose one or both —",
    "• You gain 2 life.",
    "• Draw a card."
  ]

private def bbMaxSpeedBuyback : CardDef :=
  fromOracle [
    "Max Speed Buyback Test",
    "{R}",
    "Instant",
    "Max speed — Buyback {2}",
    "You gain 1 life."
  ]

private def bbPlainInstant : CardDef :=
  fromOracle ["Plain Gain Test", "{W}", "Instant", "You gain 1 life."]

private def bbStaticGrantBuyback (persist : Bool) : CardDef :=
  { name := if persist then "Persist Buyback Granter" else "Continuous Buyback Granter"
    manaCost := ManaCost.ofGeneric 2
    types := #[.enchantment]
    staticAbilities := #[
      .ruleModifying none (.play (.grantKeywordToSpells .you
        (.any #[.hasType .instant, .hasType .sorcery])
        (Keyword.buyback (CostSpec.ofGeneric 2))
        (gainAsYouCast := persist)))] }

private def bbStripBuybackStack : CardDef :=
  { name := "Buyback Stripper Test"
    manaCost := ManaCost.ofGeneric 2
    types := #[.enchantment]
    staticAbilities := #[
      .continuous none
        { zones := .stack, pred := .anyObject }
        (.loseKeywords #[Keyword.buyback CostSpec.empty])] }

private def bbAdventureCard : CardDef :=
  fromOracle [
    "Adventure Host Test",
    "{2}{R}",
    "Creature — Giant",
    "4/3",
    "//ADV//",
    "Adventure Spell Test",
    "{1}{R}",
    "Instant — Adventure",
    "You gain 2 life. (Then exile this card. You may cast the creature later from exile.)"
  ]

private def bbOmenCard : CardDef :=
  fromOracle [
    "Omen Dragon Test",
    "{4}{U}",
    "Creature — Dragon",
    "4/4",
    "//OMEN//",
    "Omen Spell Test",
    "{1}{U}",
    "Instant — Omen",
    "You gain 2 life. (Then shuffle this card into its owner's library.)"
  ]

private def bbOmenBuybackCard : CardDef :=
  fromOracle [
    "Omen Buyback Dragon Test",
    "{4}{U}",
    "Creature — Dragon",
    "4/4",
    "//OMEN//",
    "Omen Buyback Spell Test",
    "{1}{U}",
    "Instant — Omen",
    "Buyback {2}",
    "You gain 2 life. (Then shuffle this card into its owner's library.)"
  ]

-- ============================================================================
-- Section 1: Parser, AST, HasTextChange, Color Identity, & Canonical Round-Trips
-- ============================================================================

#guard
  -- All 22 official Gatherer Buyback cards parse cleanly and round-trip canonically.
  bbAllOfficialCards.all (fun c => c.hasBuyback && bbRoundtripOk c) &&
  -- Verify specific parsed costs on official cards.
  bbSearingTouch.buybackCosts == #[CostSpec.ofGeneric 4] &&
  bbCapsize.buybackCosts == #[CostSpec.ofGeneric 3] &&
  bbForbid.buybackCosts == #[CostSpec.ofItem (.discard (.exact 2) .hand)] &&
  bbSlaughter.buybackCosts == #[CostSpec.ofItem (.payLife (.const 4))] &&
  bbReapingTheRewards.buybackCosts == #[CostSpec.ofItem (.sacrifice (.exact 1) (.filter (.hasType .land)))] &&
  bbWalkTheAeons.buybackCosts == #[CostSpec.ofItem (.sacrifice (.exact 3) (.filter (.hasSubtype (.literal .island))))] &&
  -- Synthetic cards round-trip cleanly.
  #[bbSelfExileBuyback, bbDualIdentical, bbDualDistinct, bbZeroCost, bbHybridBuyback,
    bbPhyrexianBuyback, bbMixedBuyback, bbXOnlyBuyback, bbPayXLifeBuyback, bbSharedXBuyback,
    bbDiscardHandBuyback, bbExileGyBuyback, bbReturnLandBuyback, bbTapTwoBuyback, bbMillBuyback,
    bbSacAndMillBuyback, bbBeholdBuyback, bbOppGainLifeBuyback, bbPoisonBuyback, bbEnergyBuyback,
    bbWaterbendBuyback, bbReboundBuyback, bbFlashbackBuyback, bbJumpStartBuyback,
    bbHarmonizeBuyback, bbAftermathBuyback, bbEscapeBuyback,
    bbMadnessBuyback, bbEntwineBuyback, bbEscalateBuyback, bbMaxSpeedBuyback].all bbRoundtripOk &&
  -- Dual identical Buyback preserves multiplicity (CR 113.2c).
  bbDualIdentical.buybackCosts.size == 2 &&
  bbDualDistinct.buybackCosts.size == 2 &&
  -- ParamKeywordTag / KeywordAbility helpers / expansion / Commander color identity (CR 903.4).
  ParamKeywordTag.ofOracle? "buyback" == some .buyback &&
  ParamKeywordTag.ofOracle? "Buyback" == some .buyback &&
  ParamKeywordTag.buyback.oracleName == "buyback" &&
  (Keyword.buyback (CostSpec.ofGeneric 3)).isCumulative &&
  (Keyword.buyback (CostSpec.ofGeneric 3)).matchesTag (.param .buyback) &&
  (KeywordAbility.expand (Keyword.buyback (CostSpec.ofGeneric 3))).additionalCosts ==
    #[AdditionalCostSpec.opt (CostSpec.ofGeneric 3) (some .buyback)] &&
  -- CR 903.4: red spell with Buyback {U/R} has {R, U} color identity.
  cardFullColorIdentity bbHybridBuyback == ColorSet.ofList [.blue, .red] &&
  -- Layer-3 HasTextChange rewrites subtype words inside Buyback costs (`Island → Mountain`).
  HasTextChange.applyTextChanges #[TextChange.replaceCreatureType .island .mountain]
    (Keyword.buyback (CostSpec.ofItem (.sacrifice (.exact 3) (.filter (.hasSubtype (.literal .island)))))) ==
    Keyword.buyback (CostSpec.ofItem (.sacrifice (.exact 3) (.filter (.hasSubtype (.literal .mountain))))) &&
  -- Negative parse guards.
  Parser.parseKeywordAbility "Buyback" == none &&
  Parser.parseKeywordAbility "Buyback—" == none &&
  Parser.parseKeywordAbility "Buyback nonsense" == none

-- ============================================================================
-- Section 2: Core CR 702.27a Lifecycle (Paid vs Declined, Recast, Countered,
--            CR 608.2b Fizzle, Self-Exile, Owner's Hand, & CR 202.3 MV)
-- ============================================================================

#guard
  -- 2a. Searing Touch declined -> graveyard; Searing Touch paid -> returns to owner's hand & recastable.
  let (gDec0, _) := bbCastInHand bbMain ⟨0⟩ bbSearingTouch
  let gDec1 := mustApply gDec0 ⟨0⟩ .decline
  let gDec2 := mustApply gDec1 ⟨0⟩ (.target (.player ⟨1⟩))
  let gDec3 := bbFinishCast gDec2 ⟨0⟩
  let gDec4 := bbResolveStack gDec3
  let decOk :=
    (gDec4.player ⟨1⟩).life == 19 &&
    bbHandCountNamed gDec4 ⟨0⟩ "Searing Touch" == 0 &&
    bbGyCountNamed gDec4 ⟨0⟩ "Searing Touch" == 1
  -- Paid Buyback {4} + {R} = 5 total mana -> deals 1 damage & returns to hand as a new object (CR 400.7).
  let gStart := withMana (bbMain.addMana ⟨0⟩ .colorless 4) ⟨0⟩ .red 1
  let (gPay0, spId1) := bbCastInHand gStart ⟨0⟩ bbSearingTouch (manaN := 0)
  let gPay1 := mustApply gPay0 ⟨0⟩ .accept
  let gPay2 := mustApply gPay1 ⟨0⟩ (.target (.player ⟨1⟩))
  let gPay3 := bbFinishCast gPay2 ⟨0⟩
  let stackMvOk := (gPay3.findObject? spId1).any (fun o => gPay3.objectManaValue o == 1)
  let paidQueryOk := GameEvent.wasBuybackPaid gPay3.events spId1
  let gPay4 := bbResolveStack gPay3
  let retCardId? := (gPay4.player ⟨0⟩).hand.find? fun id => (gPay4.findObject? id).any (·.name == "Searing Touch")
  let newObjOk := retCardId?.any (· != spId1)
  let pay1Ok :=
    stackMvOk && paidQueryOk && newObjOk &&
    (gPay4.player ⟨1⟩).life == 19 &&
    bbHandCountNamed gPay4 ⟨0⟩ "Searing Touch" == 1 &&
    bbGyCountNamed gPay4 ⟨0⟩ "Searing Touch" == 0 &&
    (gPay4.player ⟨0⟩).manaPool.isEmpty
  -- Immediately recast the returned Searing Touch without Buyback -> deals 2nd damage & goes to graveyard.
  let gRecast0 := withMana gPay4 ⟨0⟩ .red 1
  let gRecast1 := mustApply gRecast0 ⟨0⟩ (.cast (retCardId?.getD ⟨0⟩))
  let gRecast2 := mustApply gRecast1 ⟨0⟩ .decline
  let gRecast3 := mustApply gRecast2 ⟨0⟩ (.target (.player ⟨1⟩))
  let gRecast4 := bbResolveStack (bbFinishCast gRecast3 ⟨0⟩)
  let recastOk :=
    (gRecast4.player ⟨1⟩).life == 18 &&
    bbHandCountNamed gRecast4 ⟨0⟩ "Searing Touch" == 0 &&
    bbGyCountNamed gRecast4 ⟨0⟩ "Searing Touch" == 1
  decOk && pay1Ok && recastOk

#guard
  -- 2b. Capsize paid -> bounces permanent & returns to hand, stack MV stays 3 (CR 202.3).
  let g0 := addPermanent bbMain bbBear ⟨1⟩ ⟨1⟩
  let bearId := (g0.permanentsOf ⟨1⟩)[0]!.id
  let (g1, capId) := bbCastInHand g0 ⟨0⟩ bbCapsize
  let g2 := mustApply g1 ⟨0⟩ .accept
  let g3 := mustApply g2 ⟨0⟩ (.target (.permanent bearId))
  let g4 := bbFinishCast g3 ⟨0⟩
  let mvOk := (g4.findObject? capId).any (fun o => g4.objectManaValue o == 3)
  let g5 := bbResolveStack g4
  mvOk &&
    (g5.permanentsOf ⟨1⟩).isEmpty &&
    bbHandCountNamed g5 ⟨1⟩ "Grizzly Bears" == 1 &&
    bbHandCountNamed g5 ⟨0⟩ "Capsize" == 1 &&
    bbGyCountNamed g5 ⟨0⟩ "Capsize" == 0

#guard
  -- 2c. Countered bought-back spell goes to graveyard (NOT hand); fizzled spell (CR 608.2b) goes to graveyard (NOT hand).
  -- (i) Countered by Counterspell
  let g0 := addToHand (bbEveryColor bbMain ⟨1⟩ 4) bbCounterspell ⟨1⟩
  let (g1, stId) := bbCastInHand g0 ⟨0⟩ bbSearingTouch
  let g2 := mustApply g1 ⟨0⟩ .accept
  let g3 := mustApply g2 ⟨0⟩ (.target (.player ⟨1⟩))
  let g4 := bbFinishCast g3 ⟨0⟩
  let g5 := mustApply g4 ⟨0⟩ .pass
  let csId := (handCardNamed g5 ⟨1⟩ "Counterspell").id
  let g6 := mustApply g5 ⟨1⟩ (.cast csId)
  let g7 := mustApply g6 ⟨1⟩ (.target (.card stId))
  let g8 := bbResolveStack (bbFinishCast g7 ⟨1⟩)
  let counteredOk :=
    (g8.player ⟨1⟩).life == 20 &&
    bbHandCountNamed g8 ⟨0⟩ "Searing Touch" == 0 &&
    bbGyCountNamed g8 ⟨0⟩ "Searing Touch" == 1
  -- (ii) Fizzled because target creature is destroyed before resolution (CR 608.2b)
  let f0 := addToHand (bbEveryColor (addPermanent bbMain bbBear ⟨1⟩ ⟨1⟩) ⟨1⟩ 5) bbMurder ⟨1⟩
  let bearId := (f0.permanentsOf ⟨1⟩)[0]!.id
  let (f1, _) := bbCastInHand f0 ⟨0⟩ bbSearingTouch
  let f2 := mustApply f1 ⟨0⟩ .accept
  let f3 := mustApply f2 ⟨0⟩ (.target (.permanent bearId))
  let f4 := bbFinishCast f3 ⟨0⟩
  let f5 := mustApply f4 ⟨0⟩ .pass
  let mId := (handCardNamed f5 ⟨1⟩ "Murder").id
  let f6 := mustApply f5 ⟨1⟩ (.cast mId)
  let f7 := mustApply f6 ⟨1⟩ (.target (.permanent bearId))
  let f8 := bbResolveStack (bbFinishCast f7 ⟨1⟩)
  let fizzledOk :=
    bbHandCountNamed f8 ⟨0⟩ "Searing Touch" == 0 &&
    bbGyCountNamed f8 ⟨0⟩ "Searing Touch" == 1
  -- (iii) Spell exiling itself during resolution does not return to hand via Buyback
  let (e1, _) := bbCastInHand bbMain ⟨0⟩ bbSelfExileBuyback
  let e2 := mustApply e1 ⟨0⟩ .accept
  let e3 := bbResolveStack (bbFinishCast e2 ⟨0⟩)
  let selfExileOk :=
    (e3.player ⟨0⟩).life == 21 &&
    bbHandCountNamed e3 ⟨0⟩ "Self-Exile Buyback Test" == 0 &&
    bbExileCountNamed e3 "Self-Exile Buyback Test" == 1
  counteredOk && fizzledOk && selfExileOk

#guard
  -- 2d. CR 702.27a owner's hand: Player 1 casts Player 0's exiled Searing Touch with Buyback -> returns to Player 0's hand!
  let (g0, exObj) := bbMain.allocObject bbSearingTouch ⟨0⟩ .exile none
  let g1 := g0.createEffect (.playPermission exObj.id { player := ⟨1⟩, ignoreTiming := true })
  let g2 := bbEveryColor (bbPassTo g1 ⟨1⟩) ⟨1⟩ 6
  let g3 := mustApply g2 ⟨1⟩ (.cast exObj.id)
  let g4 := mustApply g3 ⟨1⟩ .accept
  let g5 := mustApply g4 ⟨1⟩ (.target (.player ⟨0⟩))
  let g6 := bbResolveStack (bbFinishCast g5 ⟨1⟩)
  (g6.player ⟨0⟩).life == 19 &&
    bbHandCountNamed g6 ⟨0⟩ "Searing Touch" == 1 &&
    bbHandCountNamed g6 ⟨1⟩ "Searing Touch" == 0 &&
    bbGyCountNamed g6 ⟨0⟩ "Searing Touch" == 0

-- ============================================================================
-- Section 3: Non-Mana, Mixed, {0}, Hybrid, Phyrexian, {X}, & CR 601.2h Ordering
-- ============================================================================

#guard
  -- 3a. Official non-mana Buyback cards: Reaping the Rewards, Walk the Aeons, Slaughter, Forbid.
  -- (i) Reaping the Rewards declined with 0 lands -> graveyard; paid with 1 Forest -> sacrifices Forest & returns to hand.
  let (r0, _) := bbCastInHand bbMain ⟨0⟩ bbReapingTheRewards
  let r1 := bbResolveStack (bbFinishCast (mustApply r0 ⟨0⟩ .decline) ⟨0⟩)
  let reapDecOk := (r1.player ⟨0⟩).life == 22 && bbGyCountNamed r1 ⟨0⟩ "Reaping the Rewards" == 1
  let rf0 := addPermanent bbMain bbForest ⟨0⟩ ⟨0⟩
  let forestId := (rf0.permanentsOf ⟨0⟩)[0]!.id
  let (rf1, _) := bbCastInHand rf0 ⟨0⟩ bbReapingTheRewards
  let rf2 := mustApply rf1 ⟨0⟩ .accept
  let rf3 := bbFinishCast rf2 ⟨0⟩
  let rf4 := mustApply rf3 ⟨0⟩ (.choosePermanents #[forestId])
  let rf5 := bbResolveStack rf4
  let reapPayOk :=
    (rf5.player ⟨0⟩).life == 22 &&
    (rf5.permanentsOf ⟨0⟩).isEmpty &&
    bbGyCountNamed rf5 ⟨0⟩ "Forest" == 1 &&
    bbHandCountNamed rf5 ⟨0⟩ "Reaping the Rewards" == 1
  -- (ii) Walk the Aeons: sacrifice 3 Islands -> extra turn & returns to hand.
  let w0 := addPermanent (addPermanent (addPermanent bbMain bbIsland ⟨0⟩ ⟨0⟩) bbIsland ⟨0⟩ ⟨0⟩) bbIsland ⟨0⟩ ⟨0⟩
  let islIds := (w0.permanentsOf ⟨0⟩).map (·.id)
  let (w1, _) := bbCastInHand w0 ⟨0⟩ bbWalkTheAeons
  let w2 := mustApply w1 ⟨0⟩ .accept
  let w3 := mustApply w2 ⟨0⟩ (.target (.player ⟨0⟩))
  let w4 := bbFinishCast w3 ⟨0⟩
  let w5 := mustApply w4 ⟨0⟩ (.choosePermanents islIds)
  let w6 := bbResolveStack w5
  let walkOk :=
    w6.extraTurns.any (·.player == ⟨0⟩) &&
    (w6.permanentsOf ⟨0⟩).isEmpty &&
    bbGyCountNamed w6 ⟨0⟩ "Island" == 3 &&
    bbHandCountNamed w6 ⟨0⟩ "Walk the Aeons" == 1
  -- (iii) Slaughter: Pay 4 life -> destroys creature & returns to hand.
  let s0 := addPermanent bbMain bbBear ⟨1⟩ ⟨1⟩
  let bearId := (s0.permanentsOf ⟨1⟩)[0]!.id
  let (s1, _) := bbCastInHand s0 ⟨0⟩ bbSlaughter
  let s2 := mustApply s1 ⟨0⟩ .accept
  let s3 := mustApply s2 ⟨0⟩ (.target (.permanent bearId))
  let s4 := bbResolveStack (bbFinishCast s3 ⟨0⟩)
  let slaughterOk :=
    (s4.player ⟨0⟩).life == 16 &&
    (s4.permanentsOf ⟨1⟩).isEmpty &&
    bbHandCountNamed s4 ⟨0⟩ "Slaughter" == 1
  -- (iv) Forbid: Discard two cards -> counters spell & returns to hand.
  let f0 := addToHand (addToHand (bbEveryColor bbMain ⟨1⟩ 6) bbFillerCard ⟨1⟩) bbFillerCard ⟨1⟩
  let (f1, spellId) := bbCastInHand f0 ⟨0⟩ bbPlainInstant
  let f2 := bbFinishCast f1 ⟨0⟩
  let f3 := mustApply f2 ⟨0⟩ .pass
  let f4 := addToHand f3 bbForbid ⟨1⟩
  let forbidId := (handCardNamed f4 ⟨1⟩ "Forbid").id
  let discIds := (f4.player ⟨1⟩).hand.filter (· != forbidId)
  let f5 := mustApply f4 ⟨1⟩ (.cast forbidId)
  let f6 := mustApply f5 ⟨1⟩ .accept
  let f7 := mustApply f6 ⟨1⟩ (.target (.card spellId))
  let f8 := bbFinishCast f7 ⟨1⟩
  let f9 := mustApply f8 ⟨1⟩ (.choosePermanents discIds)
  let f10 := bbResolveStack f9
  let forbidOk :=
    (f10.player ⟨0⟩).life == 20 &&
    bbGyCountNamed f10 ⟨0⟩ "Plain Gain Test" == 1 &&
    bbGyCountNamed f10 ⟨1⟩ "Plains Filler" == 2 &&
    bbHandCountNamed f10 ⟨1⟩ "Forbid" == 1
  reapDecOk && reapPayOk && walkOk && slaughterOk && forbidOk

#guard
  -- 3b. Synthetic non-mana/mixed/{0}/hybrid/Phyrexian/waterbend/energy/poison/behold/opp-life/discard-hand matrix.
  -- (i) Buyback {0}
  let (z1, _) := bbCastInHand (withMana bbMain ⟨0⟩ .white 1) ⟨0⟩ bbZeroCost (manaN := 0)
  let z2 := bbResolveStack (bbFinishCast (mustApply z1 ⟨0⟩ .accept) ⟨0⟩)
  let zeroOk := bbHandCountNamed z2 ⟨0⟩ "Zero Buyback Test" == 1
  -- (ii) Hybrid Buyback {U/R} paid with {U}
  let (h1, _) := bbCastInHand (withMana (withMana bbMain ⟨0⟩ .red 1) ⟨0⟩ .blue 1) ⟨0⟩ bbHybridBuyback (manaN := 0)
  let h2 := bbResolveStack (bbFinishCast (mustApply h1 ⟨0⟩ .accept) ⟨0⟩)
  let hybridOk := bbHandCountNamed h2 ⟨0⟩ "Hybrid Buyback Test" == 1 && (h2.player ⟨0⟩).manaPool.isEmpty
  -- (iii) Phyrexian Buyback {R/P} paid with 2 life
  let (ph1, _) := bbCastInHand (withMana bbMain ⟨0⟩ .red 1) ⟨0⟩ bbPhyrexianBuyback (manaN := 0)
  let ph2 := mustApply ph1 ⟨0⟩ .accept
  let ph3 := mustApply ph2 ⟨0⟩ .accept -- pay 2 life for {R/P}
  let ph4 := bbResolveStack (bbFinishCast ph3 ⟨0⟩)
  let phyrexOk := (ph4.player ⟨0⟩).life == 19 && bbHandCountNamed ph4 ⟨0⟩ "Phyrexian Buyback Test" == 1
  -- (iv) Mixed Buyback—{1}, Pay 2 life, Discard a card
  let m0 := addToHand (withMana (bbMain.addMana ⟨0⟩ .colorless 1) ⟨0⟩ .black 1) bbFillerCard ⟨0⟩
  let discId := (handCardNamed m0 ⟨0⟩ "Plains Filler").id
  let (m1, _) := bbCastInHand m0 ⟨0⟩ bbMixedBuyback (manaN := 0)
  let m2 := bbFinishCast (mustApply m1 ⟨0⟩ .accept) ⟨0⟩
  let m3 := bbResolveStack (mustApply m2 ⟨0⟩ (.choosePermanents #[discId]))
  let mixedOk :=
    (m3.player ⟨0⟩).life == 19 &&
    bbGyCountNamed m3 ⟨0⟩ "Plains Filler" == 1 &&
    bbHandCountNamed m3 ⟨0⟩ "Mixed Buyback Test" == 1
  -- (v) Discard your hand (full & empty)
  let dh0 := addToHand bbMain bbFillerCard ⟨0⟩
  let (dh1, _) := bbCastInHand dh0 ⟨0⟩ bbDiscardHandBuyback
  let dh2 := bbResolveStack (bbFinishCast (mustApply dh1 ⟨0⟩ .accept) ⟨0⟩)
  let dhFullOk := bbGyCountNamed dh2 ⟨0⟩ "Plains Filler" == 1 && bbHandCountNamed dh2 ⟨0⟩ "Discard-Hand Buyback Test" == 1
  let (dhe1, _) := bbCastInHand bbMain ⟨0⟩ bbDiscardHandBuyback
  let dhe2 := bbResolveStack (bbFinishCast (mustApply dhe1 ⟨0⟩ .accept) ⟨0⟩)
  let dhEmptyOk := bbHandCountNamed dhe2 ⟨0⟩ "Discard-Hand Buyback Test" == 1
  -- (vi) Exile two cards from graveyard
  let (eg0, gy1) := bbMain.allocObject bbFillerCard ⟨0⟩ (.graveyard ⟨0⟩) none
  let (eg1, gy2) := eg0.allocObject bbFillerCard ⟨0⟩ (.graveyard ⟨0⟩) none
  let (eg2, _) := bbCastInHand eg1 ⟨0⟩ bbExileGyBuyback
  let eg3 := bbFinishCast (mustApply eg2 ⟨0⟩ .accept) ⟨0⟩
  let eg4 := bbResolveStack (mustApply eg3 ⟨0⟩ (.choosePermanents #[gy1.id, gy2.id]))
  let exGyOk := bbExileCountNamed eg4 "Plains Filler" == 2 && bbHandCountNamed eg4 ⟨0⟩ "Exile-GY Buyback Test" == 1
  -- (vii) Return a land you control to its owner's hand
  let rl0 := addPermanent bbMain bbIsland ⟨0⟩ ⟨0⟩
  let islId := (rl0.permanentsOf ⟨0⟩)[0]!.id
  let (rl1, _) := bbCastInHand rl0 ⟨0⟩ bbReturnLandBuyback
  let rl2 := bbFinishCast (mustApply rl1 ⟨0⟩ .accept) ⟨0⟩
  let rl3 := bbResolveStack (mustApply rl2 ⟨0⟩ (.choosePermanents #[islId]))
  let retLandOk :=
    (rl3.permanentsOf ⟨0⟩).isEmpty &&
    bbHandCountNamed rl3 ⟨0⟩ "Island" == 1 &&
    bbHandCountNamed rl3 ⟨0⟩ "Return-Land Buyback Test" == 1
  -- (viii) Tap two untapped creatures you control
  let tt0 := addPermanent (addPermanent bbMain bbBear ⟨0⟩ ⟨0⟩) bbBear ⟨0⟩ ⟨0⟩
  let bearIds := (tt0.permanentsOf ⟨0⟩).map (·.id)
  let (tt1, _) := bbCastInHand tt0 ⟨0⟩ bbTapTwoBuyback
  let tt2 := bbFinishCast (mustApply tt1 ⟨0⟩ .accept) ⟨0⟩
  let tt3 := bbResolveStack (mustApply tt2 ⟨0⟩ (.choosePermanents bearIds))
  let tapTwoOk :=
    (tt3.permanentsOf ⟨0⟩).all (·.status.tapped) &&
    bbHandCountNamed tt3 ⟨0⟩ "Tap-Two Buyback Test" == 1
  -- (ix) Behold a Dragon, Opponent gains 3 life, Get a poison counter, Pay {E}{E}, Waterbend {2}
  let bh0 := addPermanent bbMain bbDragon ⟨0⟩ ⟨0⟩
  let dragId := (bh0.permanentsOf ⟨0⟩)[0]!.id
  let (bh1, _) := bbCastInHand bh0 ⟨0⟩ bbBeholdBuyback
  let bh2 := bbFinishCast (mustApply bh1 ⟨0⟩ .accept) ⟨0⟩
  let bh3 := bbResolveStack (if bh2.pending != .none then mustApply bh2 ⟨0⟩ (.choosePermanents #[dragId]) else bh2)
  let beholdOk := bbHandCountNamed bh3 ⟨0⟩ "Behold Buyback Test" == 1
  let (og1, _) := bbCastInHand bbMain ⟨0⟩ bbOppGainLifeBuyback
  let og2 := bbResolveStack (bbFinishCast (mustApply og1 ⟨0⟩ .accept) ⟨0⟩)
  let oppGainOk := (og2.player ⟨1⟩).life == 23 && bbHandCountNamed og2 ⟨0⟩ "Opp-Gain-Life Buyback Test" == 1
  let (ps1, _) := bbCastInHand bbMain ⟨0⟩ bbPoisonBuyback
  let ps2 := bbResolveStack (bbFinishCast (mustApply ps1 ⟨0⟩ .accept) ⟨0⟩)
  let poisonOk := (ps2.player ⟨0⟩).poison == 1 && bbHandCountNamed ps2 ⟨0⟩ "Poison Buyback Test" == 1
  let en0 := bbMain.addPlayerCounters ⟨0⟩ .energy 2
  let (en1, _) := bbCastInHand en0 ⟨0⟩ bbEnergyBuyback
  let en2 := bbResolveStack (bbFinishCast (mustApply en1 ⟨0⟩ .accept) ⟨0⟩)
  let energyOk :=
    (en2.player ⟨0⟩).counterCount .energy == 0 &&
    bbHandCountNamed en2 ⟨0⟩ "Energy Buyback Test" == 1
  let wb0 := addPermanent (addPermanent (withMana bbMain ⟨0⟩ .blue 1) bbBear ⟨0⟩ ⟨0⟩) bbBear ⟨0⟩ ⟨0⟩
  let wbBears := (wb0.permanentsOf ⟨0⟩).map (·.id)
  let (wb1, _) := bbCastInHand wb0 ⟨0⟩ bbWaterbendBuyback (manaN := 0)
  let wb2 := mustApply wb1 ⟨0⟩ .accept
  let wb3 := mustApply wb2 ⟨0⟩ (.choosePermanents wbBears)
  let wb4 := bbResolveStack (bbFinishCast wb3 ⟨0⟩)
  let wbOk :=
    (wb4.permanentsOf ⟨0⟩).all (·.status.tapped) &&
    bbHandCountNamed wb4 ⟨0⟩ "Waterbend Buyback Test" == 1
  zeroOk && hybridOk && phyrexOk && mixedOk && dhFullOk && dhEmptyOk && exGyOk &&
    retLandOk && tapTwoOk && beholdOk && oppGainOk && poisonOk && energyOk && wbOk

#guard
  -- 3c. {X} in base cost + Buyback (Fanning the Flames), {X} only in Buyback (Buyback {X} & Pay X life),
  --     shared {X} (CR 107.3a), CR 107.3b zero-X lock without paying mana cost, & CR 601.2h sacrifice-before-mill.
  -- (i) Fanning the Flames: {X}{R}{R} + Buyback {3} with X = 3 -> pays {6}{R}{R}, deals 3 damage, returns to hand.
  let ffStart := withMana (bbMain.addMana ⟨0⟩ .colorless 6) ⟨0⟩ .red 2
  let (ff1, _) := bbCastInHand ffStart ⟨0⟩ bbFanningTheFlames (manaN := 0)
  let ff2 := mustApply ff1 ⟨0⟩ (.chooseX 3)
  let ff3 := mustApply ff2 ⟨0⟩ .accept
  let ff4 := mustApply ff3 ⟨0⟩ (.target (.player ⟨1⟩))
  let ff5 := bbResolveStack (bbFinishCast ff4 ⟨0⟩)
  let fanOk :=
    (ff5.player ⟨1⟩).life == 17 &&
    bbHandCountNamed ff5 ⟨0⟩ "Fanning the Flames" == 1 &&
    (ff5.player ⟨0⟩).manaPool.isEmpty
  -- (ii) Buyback {X} without {X} in base cost: declining skips chooseX; accepting opens late chooseX!
  let (xo1, _) := bbCastInHand bbMain ⟨0⟩ bbXOnlyBuyback
  let xo2 := mustApply xo1 ⟨0⟩ .decline
  let xoNoChooseX := xo2.pending != .chooseX ⟨0⟩
  let xo3 := bbResolveStack (bbFinishCast (mustApply xo2 ⟨0⟩ (.target (.player ⟨1⟩))) ⟨0⟩)
  let xoDecOk := xoNoChooseX && (xo3.player ⟨1⟩).life == 20 && bbGyCountNamed xo3 ⟨0⟩ "X-Only Buyback Test" == 1
  let (xp1, _) := bbCastInHand bbMain ⟨0⟩ bbXOnlyBuyback
  let xp2 := mustApply xp1 ⟨0⟩ .accept
  let xpOpenedX := xp2.pending == .chooseX ⟨0⟩
  let xp3 := mustApply xp2 ⟨0⟩ (.chooseX 3)
  let xp4 := bbResolveStack (bbFinishCast (mustApply xp3 ⟨0⟩ (.target (.player ⟨1⟩))) ⟨0⟩)
  let xoPayOk := xpOpenedX && (xp4.player ⟨1⟩).life == 17 && bbHandCountNamed xp4 ⟨0⟩ "X-Only Buyback Test" == 1
  -- (iii) Buyback—Pay X life: accepting opens late chooseX and deducts X life!
  let (xl1, _) := bbCastInHand bbMain ⟨0⟩ bbPayXLifeBuyback
  let xl2 := mustApply xl1 ⟨0⟩ .accept
  let xl3 := mustApply xl2 ⟨0⟩ (.chooseX 3)
  let xl4 := bbResolveStack (bbFinishCast xl3 ⟨0⟩)
  let xLifeOk := (xl4.player ⟨0⟩).life == 18 && bbHandCountNamed xl4 ⟨0⟩ "Pay-X-Life Buyback Test" == 1
  -- (iv) Shared {X} in base cost + Buyback {X} (CR 107.3a): X = 2 costs {4}{R} total.
  let sxStart := withMana (bbMain.addMana ⟨0⟩ .colorless 4) ⟨0⟩ .red 1
  let (sx1, _) := bbCastInHand sxStart ⟨0⟩ bbSharedXBuyback (manaN := 0)
  let sx2 := mustApply sx1 ⟨0⟩ (.chooseX 2)
  let sx3 := mustApply sx2 ⟨0⟩ .accept
  let sx4 := mustApply sx3 ⟨0⟩ (.target (.player ⟨1⟩))
  let sx5 := bbResolveStack (bbFinishCast sx4 ⟨0⟩)
  let sharedXOk :=
    (sx5.player ⟨1⟩).life == 18 &&
    bbHandCountNamed sx5 ⟨0⟩ "Shared-X Buyback Test" == 1 &&
    (sx5.player ⟨0⟩).manaPool.isEmpty
  -- (v) CR 107.3b: Shared-X cast without paying mana cost locks X = 0 (no chooseX), still allows Buyback {0}!
  let (fr0, exCard) := bbMain.allocObject bbSharedXBuyback ⟨0⟩ .exile none
  let fr1 := fr0.createEffect (.playPermission exCard.id { player := ⟨0⟩, withoutManaCost := true, ignoreTiming := true })
  let fr2 := mustApply fr1 ⟨0⟩ (.cast exCard.id)
  let frLockedX := fr2.pending != .chooseX ⟨0⟩
  let fr3 := mustApply fr2 ⟨0⟩ .accept
  let fr4 := mustApply fr3 ⟨0⟩ (.target (.player ⟨1⟩))
  let fr5 := bbResolveStack (bbFinishCast fr4 ⟨0⟩)
  let cr1073bOk :=
    frLockedX &&
    (fr5.player ⟨1⟩).life == 20 &&
    bbHandCountNamed fr5 ⟨0⟩ "Shared-X Buyback Test" == 1
  -- (vi) CR 601.2h ordering: Buyback—Mill two cards, Sacrifice a land -> sacrifice happens before mill!
  let sm0 := addPermanent bbMain bbForest ⟨0⟩ ⟨0⟩
  let libBefore := (sm0.player ⟨0⟩).library.size
  let fId := (sm0.permanentsOf ⟨0⟩)[0]!.id
  let (sm1, _) := bbCastInHand sm0 ⟨0⟩ bbSacAndMillBuyback
  let sm2 := bbFinishCast (mustApply sm1 ⟨0⟩ .accept) ⟨0⟩
  let beforeSacLibSame := (sm2.player ⟨0⟩).library.size == libBefore
  let sm3 := bbResolveStack (mustApply sm2 ⟨0⟩ (.choosePermanents #[fId]))
  let sacBeforeMillOk :=
    beforeSacLibSame &&
    (sm3.permanentsOf ⟨0⟩).isEmpty &&
    (sm3.player ⟨0⟩).library.size == libBefore - 2 &&
    bbHandCountNamed sm3 ⟨0⟩ "Sac-And-Mill Buyback Test" == 1
  fanOk && xoDecOk && xoPayOk && xLifeOk && sharedXOk && cr1073bOk && sacBeforeMillOk

-- ============================================================================
-- Section 4: Cumulative Multi-Instance (CR 113.2c), CR 601.2f Modifiers,
--            Convoke, Storm, Spell Copies (CR 707.10), CR 118.9d Alt Costs,
--            & Entwine/Escalate Composition
-- ============================================================================

#guard
  -- 4a. Multiple cumulative Buyback instances (CR 113.2c): all 4 subsets on identical Buyback {2} + Buyback {2}.
  let runDual (a1 a2 : Action) (availColorless : Nat) : Game :=
    let g0 := withMana (bbMain.addMana ⟨0⟩ .colorless availColorless) ⟨0⟩ .red 1
    let (g1, _) := bbCastInHand g0 ⟨0⟩ bbDualIdentical (manaN := 0)
    let g2 := mustApply g1 ⟨0⟩ a1
    let g3 := mustApply g2 ⟨0⟩ a2
    bbResolveStack (bbFinishCast g3 ⟨0⟩)
  let gNN := runDual .decline .decline 0
  let gYN := runDual .accept .decline 2
  let gNY := runDual .decline .accept 2
  let gYY := runDual .accept .accept 4
  let subsetsOk :=
    bbGyCountNamed gNN ⟨0⟩ "Dual Identical Buyback Test" == 1 &&
    bbHandCountNamed gNN ⟨0⟩ "Dual Identical Buyback Test" == 0 &&
    bbHandCountNamed gYN ⟨0⟩ "Dual Identical Buyback Test" == 1 && (gYN.player ⟨0⟩).manaPool.isEmpty &&
    bbHandCountNamed gNY ⟨0⟩ "Dual Identical Buyback Test" == 1 && (gNY.player ⟨0⟩).manaPool.isEmpty &&
    bbHandCountNamed gYY ⟨0⟩ "Dual Identical Buyback Test" == 1 && (gYY.player ⟨0⟩).manaPool.isEmpty
  -- Distinct dual Buyback ({1} + Pay 2 life): pay both -> {1}{B} + 2 life, returns to hand.
  let ddStart := withMana (bbMain.addMana ⟨0⟩ .colorless 1) ⟨0⟩ .black 1
  let (dd1, _) := bbCastInHand ddStart ⟨0⟩ bbDualDistinct (manaN := 0)
  let dd2 := mustApply dd1 ⟨0⟩ .accept
  let dd3 := mustApply dd2 ⟨0⟩ .accept
  let dd4 := bbResolveStack (bbFinishCast dd3 ⟨0⟩)
  let distinctOk :=
    (dd4.player ⟨0⟩).life == 19 &&
    (dd4.player ⟨0⟩).manaPool.isEmpty &&
    bbHandCountNamed dd4 ⟨0⟩ "Dual Distinct Buyback Test" == 1
  subsetsOk && distinctOk

#guard
  -- 4b. Sprout Swarm (Convoke + Buyback {3}): Convoke taps 3 green creatures + {1}{G} to pay {4}{G}!
  let sw0 := addPermanent (addPermanent (addPermanent (withMana (bbMain.addMana ⟨0⟩ .colorless 1) ⟨0⟩ .green 1)
    bbBear ⟨0⟩ ⟨0⟩) bbBear ⟨0⟩ ⟨0⟩) bbBear ⟨0⟩ ⟨0⟩
  let bears := (sw0.permanentsOf ⟨0⟩).map (·.id)
  let (sw1, _) := bbCastInHand sw0 ⟨0⟩ bbSproutSwarm (manaN := 0)
  let sw2 := mustApply sw1 ⟨0⟩ .accept
  let sw3 := mustApply sw2 ⟨0⟩ (.choosePermanents bears)
  let sw4 := bbResolveStack (bbFinishCast sw3 ⟨0⟩)
  let sproutOk :=
    ((sw4.permanentsOf ⟨0⟩).filter (·.name == "Saproling")).size == 1 &&
    bbHandCountNamed sw4 ⟨0⟩ "Sprout Swarm" == 1 &&
    (sw4.player ⟨0⟩).manaPool.isEmpty
  -- 4c. Haze of Rage (Buyback {2} + Storm): 1 prior spell -> Storm copy copies wasBuybackPaid (CR 707.10),
  --     moves from stack to owner's hand via Buyback (CR 702.27a), then ceases to exist via CR 704.5e / 707.10a;
  --     original returns to hand, creature gets +2/+0 total!
  let hr0 := addPermanent bbMain bbBear ⟨0⟩ ⟨0⟩
  let (hr1, _) := bbCastInHand hr0 ⟨0⟩ bbPlainInstant
  let hr2 := bbResolveStack (bbFinishCast hr1 ⟨0⟩)
  let (hr3, _) := bbCastInHand hr2 ⟨0⟩ bbHazeOfRage
  let hr4 := bbResolveStack (bbFinishCast (mustApply hr3 ⟨0⟩ .accept) ⟨0⟩)
  let stormBearPow := ((hr4.permanentsOf ⟨0⟩)[0]?).map hr4.power
  let stormOk :=
    stormBearPow == some 4 &&
    bbCopyMovedAndCeased hr4 "Haze of Rage" (.hand ⟨0⟩) &&
    bbHandCountNamed hr4 ⟨0⟩ "Haze of Rage" == 1 &&
    bbGyCountNamed hr4 ⟨0⟩ "Haze of Rage" == 0
  -- 4d. Reiterate (Buyback {3}) copying a bought-back Searing Touch:
  --     CR 707.10 copy has wasBuybackPaid = true, resolves for 1 damage, moves to owner's hand via CR 702.27a,
  --     then ceases to exist from hand via CR 704.5e / 707.10a; both original Reiterate & Searing Touch return to hand!
  let (ri1, stId) := bbCastInHand bbMain ⟨0⟩ bbSearingTouch
  let ri2 := bbFinishCast (mustApply (mustApply ri1 ⟨0⟩ .accept) ⟨0⟩ (.target (.player ⟨1⟩))) ⟨0⟩
  let (ri3, _) := bbCastInHand ri2 ⟨0⟩ bbReiterate
  let ri4 := mustApply ri3 ⟨0⟩ .accept
  let ri5 := mustApply ri4 ⟨0⟩ (.target (.card stId))
  let ri6 := bbFinishCast ri5 ⟨0⟩
  -- Resolve Reiterate (copies Searing Touch and returns Reiterate to hand)
  let ri7 := mustApply (mustApply ri6 ⟨0⟩ .pass) ⟨1⟩ .pass
  let ri8 := if ri7.pending != .none then mustApply ri7 ⟨0⟩ .decline else ri7
  let copyPaidOk := ri8.stack.any fun se => se.objectId != stId && GameEvent.wasBuybackPaid ri8.events se.objectId
  let ri9 := bbResolveStack ri8
  let reiterateOk :=
    copyPaidOk &&
    bbCopyMovedAndCeased ri9 "Searing Touch" (.hand ⟨0⟩) &&
    (ri9.player ⟨1⟩).life == 18 &&
    bbHandCountNamed ri9 ⟨0⟩ "Reiterate" == 1 &&
    bbHandCountNamed ri9 ⟨0⟩ "Searing Touch" == 1 &&
    bbGyCountNamed ri9 ⟨0⟩ "Searing Touch" == 0
  -- 4d-ii. Bought-back spell copies with Rest in Peace (CR 108.2b / 111.1 / 111.13) & Omen (CR 721.3c–d):
  --     (a) Reiterate copy of bought-back Searing Touch with Rest in Peace on the battlefield:
  --         a non-token spell copy is neither a card nor a token, so Rest in Peace does NOT apply;
  --         Buyback puts the copy into its owner's hand with NO CR 616.1e prompt and CR 704.5e / 707.10a
  --         ceases it from hand (while the original Searing Touch card still pauses for CR 616.1e!).
  let rcp0 := addPermanent bbMain bbRestInPeace ⟨1⟩ ⟨1⟩
  let (rcp1, rcpStId) := bbCastInHand rcp0 ⟨0⟩ bbSearingTouch
  let rcp2 := bbFinishCast (mustApply (mustApply rcp1 ⟨0⟩ .accept) ⟨0⟩ (.target (.player ⟨1⟩))) ⟨0⟩
  let (rcp3, _) := bbCastInHand rcp2 ⟨0⟩ bbReiterate
  let rcp4 := bbFinishCast (mustApply (mustApply rcp3 ⟨0⟩ .decline) ⟨0⟩ (.target (.card rcpStId))) ⟨0⟩
  -- Resolve Reiterate (not bought back -> Rest in Peace exiles Reiterate; creates copy of bought-back Searing Touch)
  let rcp5 := mustApply (mustApply rcp4 ⟨0⟩ .pass) ⟨1⟩ .pass
  let rcp6 := if rcp5.pending != .none then mustApply rcp5 ⟨0⟩ .decline else rcp5
  -- Resolve the copy of bought-back Searing Touch -> NO prompt; moves to hand via Buyback & ceases via CR 704.5e!
  let rcpAfterCopy := mustApply (mustApply rcp6 ⟨0⟩ .pass) ⟨1⟩ .pass
  -- Resolve the original Searing Touch card -> DOES pause at CR 616.1e (.buybackReturnToHand vs .exileAllGraveyard)!
  let rcpOrigPause := mustApply (mustApply rcpAfterCopy ⟨0⟩ .pass) ⟨1⟩ .pass
  let copyRipOk :=
    rcpAfterCopy.pending == .none &&
    bbCopyMovedAndCeased rcpAfterCopy "Searing Touch" (.hand ⟨0⟩) &&
    bbHandCountNamed rcpAfterCopy ⟨0⟩ "Searing Touch" == 0 &&
    bbExileCountNamed rcpAfterCopy "Searing Touch" == 0 &&
    bbHasChoiceKind rcpOrigPause .buybackReturnToHand &&
    bbHasChoiceKind rcpOrigPause .exileAllGraveyard
  --     (b) Reiterate copy of bought-back Omen spell (CR 721.3c–d + CR 702.27a + CR 707.10):
  --         pauses at CR 616.1e for the copy with .buybackReturnToHand vs .omenShuffle!
  let ocp1 := addToHand (bbEveryColor bbMain ⟨0⟩ 10) bbOmenBuybackCard ⟨0⟩
  let ocpCardId := (handCardNamed ocp1 ⟨0⟩ "Omen Buyback Dragon Test").id
  let ocp2 := mustApply ocp1 ⟨0⟩ (.castOmen ocpCardId)
  let ocpSpellId := (ocp2.proposedSpell.map (·.spellId)).getD ocpCardId
  let ocp3 := bbFinishCast (mustApply ocp2 ⟨0⟩ .accept) ⟨0⟩
  let (ocp4, _) := bbCastInHand ocp3 ⟨0⟩ bbReiterate
  let ocp5 := bbFinishCast (mustApply (mustApply ocp4 ⟨0⟩ .decline) ⟨0⟩ (.target (.card ocpSpellId))) ⟨0⟩
  let ocp6 := mustApply (mustApply ocp5 ⟨0⟩ .pass) ⟨1⟩ .pass
  let ocp7 := if ocp6.pending != .none then mustApply ocp6 ⟨0⟩ .decline else ocp6
  let ocpCopyPause := mustApply (mustApply ocp7 ⟨0⟩ .pass) ⟨1⟩ .pass
  let ocpCopyPausedOk :=
    bbHasChoiceKind ocpCopyPause .buybackReturnToHand &&
    bbHasChoiceKind ocpCopyPause .omenShuffle
  let shufflesBefore := ocpCopyPause.events.foldl (fun n e =>
    match e with | .rules _ (.player (.shuffled _ _)) _ _ => n + 1 | _ => n) 0
  let ocpCopyHand := bbChooseRepl ocpCopyPause ⟨0⟩ .buybackReturnToHand
  let ocpCopyLib := bbChooseRepl ocpCopyPause ⟨0⟩ .omenShuffle
  let shufflesAfterHand := ocpCopyHand.events.foldl (fun n e =>
    match e with | .rules _ (.player (.shuffled _ _)) _ _ => n + 1 | _ => n) 0
  let shufflesAfterLib := ocpCopyLib.events.foldl (fun n e =>
    match e with | .rules _ (.player (.shuffled _ _)) _ _ => n + 1 | _ => n) 0
  let copyOmenOk :=
    ocpCopyPausedOk &&
    bbCopyMovedAndCeased ocpCopyHand "Omen Buyback Spell Test" (.hand ⟨0⟩) &&
    shufflesAfterHand == shufflesBefore &&
    bbCopyMovedAndCeased ocpCopyLib "Omen Buyback Spell Test" (.library ⟨0⟩) &&
    shufflesAfterLib == shufflesBefore + 1
  sproutOk && stormOk && reiterateOk && copyRipOk && copyOmenOk

#guard
  -- 4e. CR 601.2f cost reduction (-{1}) & increase (+{1}) on combined cost with Buyback.
  let red0 := addPermanent (withMana (bbMain.addMana ⟨0⟩ .colorless 3) ⟨0⟩ .red 1) bbCostReducer ⟨0⟩ ⟨0⟩
  let (red1, _) := bbCastInHand red0 ⟨0⟩ bbSearingTouch (manaN := 0)
  let red2 := mustApply red1 ⟨0⟩ .accept
  let red3 := mustApply red2 ⟨0⟩ (.target (.player ⟨1⟩))
  let red4 := bbResolveStack (bbFinishCast red3 ⟨0⟩)
  let redOk :=
    (red4.player ⟨1⟩).life == 19 &&
    bbHandCountNamed red4 ⟨0⟩ "Searing Touch" == 1 &&
    (red4.player ⟨0⟩).manaPool.isEmpty
  let tax0 := addPermanent (withMana (bbMain.addMana ⟨0⟩ .colorless 5) ⟨0⟩ .red 1) bbCostIncreaser ⟨1⟩ ⟨1⟩
  let (tax1, _) := bbCastInHand tax0 ⟨0⟩ bbSearingTouch (manaN := 0)
  let tax2 := mustApply tax1 ⟨0⟩ .accept
  let tax3 := mustApply tax2 ⟨0⟩ (.target (.player ⟨1⟩))
  let tax4 := bbResolveStack (bbFinishCast tax3 ⟨0⟩)
  let taxOk :=
    (tax4.player ⟨1⟩).life == 19 &&
    bbHandCountNamed tax4 ⟨0⟩ "Searing Touch" == 1 &&
    (tax4.player ⟨0⟩).manaPool.isEmpty
  -- 4f. CR 118.9d alternative costs + Buyback:
  --     (i) without paying mana cost + Buyback {4} -> pay only {4} -> returns to hand
  let (wo0, exSt) := (bbMain.addMana ⟨0⟩ .colorless 4).allocObject bbSearingTouch ⟨0⟩ .exile none
  let wo1 := wo0.createEffect (.playPermission exSt.id { player := ⟨0⟩, withoutManaCost := true, ignoreTiming := true })
  let wo2 := mustApply wo1 ⟨0⟩ (.cast exSt.id)
  let wo3 := mustApply wo2 ⟨0⟩ .accept
  let wo4 := mustApply wo3 ⟨0⟩ (.target (.player ⟨1⟩))
  let wo5 := bbResolveStack (bbFinishCast wo4 ⟨0⟩)
  let woOk :=
    (wo5.player ⟨1⟩).life == 19 &&
    bbHandCountNamed wo5 ⟨0⟩ "Searing Touch" == 1 &&
    (wo5.player ⟨0⟩).manaPool.isEmpty
  --     (ii) Escape + Buyback -> returns to hand (Escape does not exile on leave-stack)
  let (es0, esCard) := (bbEveryColor bbMain ⟨0⟩ 6).allocObject bbEscapeBuyback ⟨0⟩ (.graveyard ⟨0⟩) none
  let (es1, gyA) := es0.allocObject bbFillerCard ⟨0⟩ (.graveyard ⟨0⟩) none
  let (es2, gyB) := es1.allocObject bbFillerCard ⟨0⟩ (.graveyard ⟨0⟩) none
  let es3 := mustApply es2 ⟨0⟩ (.cast esCard.id)
  let es4 := mustApply es3 ⟨0⟩ .accept -- pay Buyback {2}
  let es5 := bbFinishCast es4 ⟨0⟩
  let es6 := bbResolveStack (mustApply es5 ⟨0⟩ (.choosePermanents #[gyA.id, gyB.id]))
  let escapeOk :=
    (es6.player ⟨0⟩).life == 21 &&
    bbHandCountNamed es6 ⟨0⟩ "Escape Buyback Test" == 1 &&
    bbExileCountNamed es6 "Plains Filler" == 2
  --     (iii) Madness + Buyback -> returns to hand!
  let bbDiscardSpell : CardDef :=
    fromOracle ["Discard One Test", "{B}", "Sorcery", "Discard a card."]
  let md0 := addToHand (bbEveryColor bbMain ⟨0⟩ 6) bbMadnessBuyback ⟨0⟩
  let mdId := (handCardNamed md0 ⟨0⟩ "Madness Buyback Test").id
  let (md1, _) := bbCastInHand md0 ⟨0⟩ bbDiscardSpell (manaN := 0)
  let md2 := bbResolveStack (bbFinishCast md1 ⟨0⟩)
  -- Resolving Discard One Test prompts to discard a card; discarding Madness exiles it & queues Madness trigger
  let md3 := mustApply md2 ⟨0⟩ (.choosePermanents #[mdId])
  -- Resolve the Madness delayed trigger -> opens Madness cast prompt
  let mdTrig := bbResolveStack md3
  let mdCast := mustApply mdTrig ⟨0⟩ .accept -- cast via Madness {R}
  let mdBb := mustApply mdCast ⟨0⟩ .accept   -- pay Buyback {2}
  let mdDone := bbResolveStack (bbFinishCast mdBb ⟨0⟩)
  let madnessOk :=
    (mdDone.player ⟨0⟩).life == 21 &&
    bbHandCountNamed mdDone ⟨0⟩ "Madness Buyback Test" == 1 &&
    bbExileCountNamed mdDone "Madness Buyback Test" == 0
  --     (iv) Flashback + Buyback -> CR 616.1e choice (.buybackReturnToHand vs .flashbackExile);
  --          even choosing Buyback first, CR 616.1f applies Flashback's leave-stack exile (CR 702.34a)!
  let (fb0, fbCard) := (bbEveryColor bbMain ⟨0⟩ 6).allocObject bbFlashbackBuyback ⟨0⟩ (.graveyard ⟨0⟩) none
  let fb1 := mustApply fb0 ⟨0⟩ (.cast fbCard.id)
  let fb2 := mustApply fb1 ⟨0⟩ .accept -- pay Buyback {2}
  let fbPause := bbResolveStack (bbFinishCast fb2 ⟨0⟩)
  let fbPausedOk := bbHasChoiceKind fbPause .buybackReturnToHand && bbHasChoiceKind fbPause .flashbackExile
  let fbChooseBb := bbResolveStack (bbChooseRepl fbPause ⟨0⟩ .buybackReturnToHand)
  let fbChooseFb := bbResolveStack (bbChooseRepl fbPause ⟨0⟩ .flashbackExile)
  let flashbackOk :=
    fbPausedOk &&
    (fbChooseBb.player ⟨0⟩).life == 21 &&
    bbHandCountNamed fbChooseBb ⟨0⟩ "Flashback Buyback Test" == 0 &&
    bbExileCountNamed fbChooseBb "Flashback Buyback Test" == 1 &&
    bbHandCountNamed fbChooseFb ⟨0⟩ "Flashback Buyback Test" == 0 &&
    bbExileCountNamed fbChooseFb "Flashback Buyback Test" == 1
  --     (v) Jump-start + Buyback -> CR 616.1e choice (.buybackReturnToHand vs .jumpStartExile);
  --         choosing Buyback first still ends in exile via CR 616.1f (CR 702.133a)!
  let (js0, jsCard) := (addToHand (bbEveryColor bbMain ⟨0⟩ 6) bbFillerCard ⟨0⟩).allocObject bbJumpStartBuyback ⟨0⟩ (.graveyard ⟨0⟩) none
  let jsDisc := (handCardNamed js0 ⟨0⟩ "Plains Filler").id
  let js1 := mustApply js0 ⟨0⟩ (.cast jsCard.id)
  let js2 := mustApply js1 ⟨0⟩ .accept -- pay Buyback {2}
  let js3 := bbFinishCast js2 ⟨0⟩
  let jsPause := bbResolveStack (mustApply js3 ⟨0⟩ (.choosePermanents #[jsDisc]))
  let jsPausedOk := bbHasChoiceKind jsPause .buybackReturnToHand && bbHasChoiceKind jsPause .jumpStartExile
  let jsChooseBb := bbResolveStack (bbChooseRepl jsPause ⟨0⟩ .buybackReturnToHand)
  let jsChooseJs := bbResolveStack (bbChooseRepl jsPause ⟨0⟩ .jumpStartExile)
  let jumpStartOk :=
    jsPausedOk &&
    (jsChooseBb.player ⟨0⟩).life == 21 &&
    bbHandCountNamed jsChooseBb ⟨0⟩ "Jump-Start Buyback Test" == 0 &&
    bbExileCountNamed jsChooseBb "Jump-Start Buyback Test" == 1 &&
    bbHandCountNamed jsChooseJs ⟨0⟩ "Jump-Start Buyback Test" == 0 &&
    bbExileCountNamed jsChooseJs "Jump-Start Buyback Test" == 1
  --     (vi) Harmonize + Buyback -> CR 616.1e choice (.buybackReturnToHand vs .harmonizeExile);
  --          choosing Buyback first still ends in exile via CR 616.1f (CR 702.180a)!
  let (hm0, hmCard) := (bbEveryColor bbMain ⟨0⟩ 6).allocObject bbHarmonizeBuyback ⟨0⟩ (.graveyard ⟨0⟩) none
  let hm1 := mustApply hm0 ⟨0⟩ (.cast hmCard.id)
  let hm2 := mustApply hm1 ⟨0⟩ .accept -- pay Buyback {2}
  let hmPause := bbResolveStack (bbFinishCast hm2 ⟨0⟩)
  let hmPausedOk := bbHasChoiceKind hmPause .buybackReturnToHand && bbHasChoiceKind hmPause .harmonizeExile
  let hmChooseBb := bbResolveStack (bbChooseRepl hmPause ⟨0⟩ .buybackReturnToHand)
  let hmChooseHm := bbResolveStack (bbChooseRepl hmPause ⟨0⟩ .harmonizeExile)
  let harmonizeOk :=
    hmPausedOk &&
    (hmChooseBb.player ⟨0⟩).life == 21 &&
    bbHandCountNamed hmChooseBb ⟨0⟩ "Harmonize Buyback Test" == 0 &&
    bbExileCountNamed hmChooseBb "Harmonize Buyback Test" == 1 &&
    bbHandCountNamed hmChooseHm ⟨0⟩ "Harmonize Buyback Test" == 0 &&
    bbExileCountNamed hmChooseHm "Harmonize Buyback Test" == 1
  --     (vii) Aftermath + Buyback -> CR 616.1e choice (.buybackReturnToHand vs .aftermathExile);
  --           choosing Buyback first still ends in exile via CR 616.1f (CR 702.127a)!
  let (am0, amCard) := (bbEveryColor bbMain ⟨0⟩ 6).allocObject bbAftermathBuyback ⟨0⟩ (.graveyard ⟨0⟩) none
  let am1 := mustApply am0 ⟨0⟩ (.castSplitRight amCard.id)
  let am2 := mustApply am1 ⟨0⟩ .accept -- pay Buyback {2}
  let amPause := bbResolveStack (bbFinishCast am2 ⟨0⟩)
  let amPausedOk := bbHasChoiceKind amPause .buybackReturnToHand && bbHasChoiceKind amPause .aftermathExile
  let amChooseBb := bbResolveStack (bbChooseRepl amPause ⟨0⟩ .buybackReturnToHand)
  let amChooseAm := bbResolveStack (bbChooseRepl amPause ⟨0⟩ .aftermathExile)
  let aftermathOk :=
    amPausedOk &&
    (amChooseBb.player ⟨0⟩).life == 21 &&
    bbHandCountNamed amChooseBb ⟨0⟩ "Before Test" == 0 &&
    bbExileCountNamed amChooseBb "Before Test" == 1 &&
    bbHandCountNamed amChooseAm ⟨0⟩ "Before Test" == 0 &&
    bbExileCountNamed amChooseAm "Before Test" == 1
  -- 4g. Entwine + Buyback and Escalate + Buyback composition
  let (eb1, _) := bbCastInHand bbMain ⟨0⟩ bbEntwineBuyback
  let eb2 := mustApply eb1 ⟨0⟩ .accept -- Entwine {1}
  let eb3 := mustApply eb2 ⟨0⟩ .accept -- Buyback {2}
  let eb4 := bbResolveStack (bbFinishCast eb3 ⟨0⟩)
  let entwineBbOk :=
    (eb4.player ⟨0⟩).life == 22 &&
    bbHandCountNamed eb4 ⟨0⟩ "Entwine Buyback Test" == 1
  let (sc1, _) := bbCastInHand bbMain ⟨0⟩ bbEscalateBuyback
  let sc2 := mustApply (mustApply sc1 ⟨0⟩ (.chooseMode 0)) ⟨0⟩ (.chooseMode 1)
  let sc3 := mustApply sc2 ⟨0⟩ .accept -- Buyback {2}
  let sc4 := bbResolveStack (bbFinishCast sc3 ⟨0⟩)
  let escalateBbOk :=
    (sc4.player ⟨0⟩).life == 22 &&
    bbHandCountNamed sc4 ⟨0⟩ "Escalate Buyback Test" == 1
  redOk && taxOk && woOk && escapeOk && madnessOk && flashbackOk && jumpStartOk &&
    harmonizeOk && aftermathOk && entwineBbOk && escalateBbOk

-- ============================================================================
-- Section 5: CR 616.1e Replacement Interactions (Rest in Peace, Rebound,
--            Adventure, Omen, & Beam me up)
-- ============================================================================

#guard
  -- 5a. Buyback vs. Rest in Peace: CR 616.1e controller chooses Buyback (hand) OR Rest in Peace (exile)!
  let g0 := addPermanent bbMain bbRestInPeace ⟨1⟩ ⟨1⟩
  let (g1, _) := bbCastInHand g0 ⟨0⟩ bbSearingTouch
  let g2 := mustApply g1 ⟨0⟩ .accept
  let g3 := mustApply g2 ⟨0⟩ (.target (.player ⟨1⟩))
  let g4 := bbFinishCast g3 ⟨0⟩
  let gPause := bbResolveStack g4
  let pausedOk := bbHasChoiceKind gPause .buybackReturnToHand && bbHasChoiceKind gPause .exileAllGraveyard
  let gChooseBb := bbResolveStack (bbChooseRepl gPause ⟨0⟩ .buybackReturnToHand)
  let gChooseRip := bbResolveStack (bbChooseRepl gPause ⟨0⟩ .exileAllGraveyard)
  let ripOk :=
    pausedOk &&
    bbHandCountNamed gChooseBb ⟨0⟩ "Searing Touch" == 1 && bbExileCountNamed gChooseBb "Searing Touch" == 0 &&
    bbHandCountNamed gChooseRip ⟨0⟩ "Searing Touch" == 0 && bbExileCountNamed gChooseRip "Searing Touch" == 1
  -- 5b. Buyback vs. Rebound: cast from hand with Buyback paid -> CR 616.1e choice!
  let (rb1, _) := bbCastInHand bbMain ⟨0⟩ bbReboundBuyback
  let rb2 := bbFinishCast (mustApply rb1 ⟨0⟩ .accept) ⟨0⟩
  let rbPause := bbResolveStack rb2
  let rbPausedOk := bbHasChoiceKind rbPause .buybackReturnToHand && bbHasChoiceKind rbPause .reboundExile
  let rbHand := bbResolveStack (bbChooseRepl rbPause ⟨0⟩ .buybackReturnToHand)
  let rbExile := bbResolveStack (bbChooseRepl rbPause ⟨0⟩ .reboundExile)
  let rbBranchesOk :=
    rbPausedOk &&
    bbHandCountNamed rbHand ⟨0⟩ "Rebound Buyback Test" == 1 && bbExileCountNamed rbHand "Rebound Buyback Test" == 0 &&
    bbHandCountNamed rbExile ⟨0⟩ "Rebound Buyback Test" == 0 && bbExileCountNamed rbExile "Rebound Buyback Test" == 1
  -- 5c. Buyback vs. Adventure (CR 716.3d) via static Buyback grant: CR 616.1e choice!
  let adv0 := addPermanent bbMain (bbStaticGrantBuyback false) ⟨0⟩ ⟨0⟩
  let adv1 := addToHand (bbEveryColor adv0 ⟨0⟩ 8) bbAdventureCard ⟨0⟩
  let advCardId := (handCardNamed adv1 ⟨0⟩ "Adventure Host Test").id
  let adv2 := mustApply adv1 ⟨0⟩ (.castAdventure advCardId)
  let adv3 := bbFinishCast (mustApply adv2 ⟨0⟩ .accept) ⟨0⟩
  let advPause := bbResolveStack adv3
  let advPausedOk := bbHasChoiceKind advPause .buybackReturnToHand && bbHasChoiceKind advPause .adventureExile
  let advHand := bbResolveStack (bbChooseRepl advPause ⟨0⟩ .buybackReturnToHand)
  let advExile := bbResolveStack (bbChooseRepl advPause ⟨0⟩ .adventureExile)
  let advOk :=
    advPausedOk &&
    bbHandCountNamed advHand ⟨0⟩ "Adventure Host Test" == 1 &&
    bbExileCountNamed advExile "Adventure Host Test" == 1 &&
    advExile.activeEffects.any (fun (_, s) => match s with | .permission _ (.playFromExile _ pm) _ => pm.fromAdventure | _ => false)
  -- 5d. Buyback vs. Omen (CR 721.3d) via static Buyback grant: CR 616.1e choice!
  let om0 := addPermanent bbMain (bbStaticGrantBuyback false) ⟨0⟩ ⟨0⟩
  let om1 := addToHand (bbEveryColor om0 ⟨0⟩ 8) bbOmenCard ⟨0⟩
  let omCardId := (handCardNamed om1 ⟨0⟩ "Omen Dragon Test").id
  let om2 := mustApply om1 ⟨0⟩ (.castOmen omCardId)
  let om3 := bbFinishCast (mustApply om2 ⟨0⟩ .accept) ⟨0⟩
  let omPause := bbResolveStack om3
  let omPausedOk := bbHasChoiceKind omPause .buybackReturnToHand && bbHasChoiceKind omPause .omenShuffle
  let omHand := bbResolveStack (bbChooseRepl omPause ⟨0⟩ .buybackReturnToHand)
  let omLib := bbResolveStack (bbChooseRepl omPause ⟨0⟩ .omenShuffle)
  let omOk :=
    omPausedOk &&
    bbHandCountNamed omHand ⟨0⟩ "Omen Dragon Test" == 1 &&
    bbHandCountNamed omLib ⟨0⟩ "Omen Dragon Test" == 0 &&
    (omLib.player ⟨0⟩).library.any (fun id => (omLib.findObject? id).any (·.name == "Omen Dragon Test"))
  -- 5e. Buyback vs. Beam me up (CR 702.196a): CR 616.1e choice; even choosing Buyback first, CR 616.1f re-applies exile!
  let bm0 := addPermanent (bbEveryColor bbMain ⟨0⟩ 6) bbBear ⟨0⟩ ⟨0⟩
  let bmBear := (bm0.permanentsOf ⟨0⟩)[0]!.id
  let (bm1, bmCard) := bm0.allocObject bbBeamMeUpBuyback ⟨0⟩ (.graveyard ⟨0⟩) none
  let bm2 := mustApply bm1 ⟨0⟩ (.castWithBeamMeUp bmCard.id bmBear)
  let bm3 := bbFinishCast (mustApply bm2 ⟨0⟩ .accept) ⟨0⟩
  let bmPause := bbResolveStack bm3
  let bmPausedOk := bbHasChoiceKind bmPause .buybackReturnToHand && bbHasChoiceKind bmPause .beamMeUpExile
  let bmChooseBb := bbResolveStack (bbChooseRepl bmPause ⟨0⟩ .buybackReturnToHand)
  let bmChooseBm := bbResolveStack (bbChooseRepl bmPause ⟨0⟩ .beamMeUpExile)
  let beamOk :=
    bmPausedOk &&
    bbHandCountNamed bmChooseBb ⟨0⟩ "Beam-Me-Up Buyback Test" == 0 &&
    bbExileCountNamed bmChooseBb "Beam-Me-Up Buyback Test" == 1 &&
    bbHandCountNamed bmChooseBm ⟨0⟩ "Beam-Me-Up Buyback Test" == 0 &&
    bbExileCountNamed bmChooseBm "Beam-Me-Up Buyback Test" == 1
  ripOk && rbBranchesOk && advOk && omOk && beamOk

-- ============================================================================
-- Section 6: Layers 3 & 6, CR 734.1 Reversal, 3-Player FFA, 2HG, Agent, & Replay
-- ============================================================================

#guard
  -- 6a. Static grant (`gainAsYouCast := false`): intact -> returns to hand; destroyed mid-stack -> graveyard!
  let g0 := addPermanent bbMain (bbStaticGrantBuyback false) ⟨0⟩ ⟨0⟩
  let grantId := (g0.permanentsOf ⟨0⟩)[0]!.id
  let (g1, _) := bbCastInHand g0 ⟨0⟩ bbPlainInstant
  let g2 := bbFinishCast (mustApply g1 ⟨0⟩ .accept) ⟨0⟩
  let gIntact := bbResolveStack g2
  let gRemoved := bbResolveStack (g2.move grantId (.graveyard ⟨0⟩) none).1
  let staticContOk :=
    bbHandCountNamed gIntact ⟨0⟩ "Plain Gain Test" == 1 &&
    bbHandCountNamed gRemoved ⟨0⟩ "Plain Gain Test" == 0 &&
    bbGyCountNamed gRemoved ⟨0⟩ "Plain Gain Test" == 1
  -- 6b. Static "as you cast" grant (`gainAsYouCast := true`): persists even if grantor leaves mid-stack!
  let p0 := addPermanent bbMain (bbStaticGrantBuyback true) ⟨0⟩ ⟨0⟩
  let pGrantId := (p0.permanentsOf ⟨0⟩)[0]!.id
  let (p1, _) := bbCastInHand p0 ⟨0⟩ bbPlainInstant
  let p2 := bbFinishCast (mustApply p1 ⟨0⟩ .accept) ⟨0⟩
  let pRemoved := bbResolveStack (p2.move pGrantId (.graveyard ⟨0⟩) none).1
  let staticPersistOk := bbHandCountNamed pRemoved ⟨0⟩ "Plain Gain Test" == 1
  -- 6c. One-shot `nextSpellHasKeyword` grant: 1st spell gets Buyback & returns to hand; 2nd does not.
  let ns0 := bbMain.createEffect
    (.playerRule ⟨0⟩ (.nextSpellHasKeyword (.hasType .instant) (Keyword.buyback (CostSpec.ofGeneric 2))) .untilEndOfTurn)
  let (ns1, _) := bbCastInHand ns0 ⟨0⟩ bbPlainInstant
  let ns2 := bbResolveStack (bbFinishCast (mustApply ns1 ⟨0⟩ .accept) ⟨0⟩)
  let nsFirstOk := bbHandCountNamed ns2 ⟨0⟩ "Plain Gain Test" == 1
  let (ns3, _) := bbCastInHand ns2 ⟨0⟩ bbPlainInstant
  let nsSecondNoPrompt := ns3.pending == .activateManaAbilities ⟨0⟩ || ns3.pending == .none
  -- 6d. Layer-6 wildcard `loseKeywords` stripping Buyback on the stack before resolution -> graveyard!
  let (ls1, _) := bbCastInHand bbMain ⟨0⟩ bbSearingTouch
  let ls2 := bbFinishCast (mustApply (mustApply ls1 ⟨0⟩ .accept) ⟨0⟩ (.target (.player ⟨1⟩))) ⟨0⟩
  let ls3 := addPermanent ls2 bbStripBuybackStack ⟨1⟩ ⟨1⟩
  let ls4 := bbResolveStack ls3
  let stripMidStackOk :=
    (ls4.player ⟨1⟩).life == 19 &&
    bbHandCountNamed ls4 ⟨0⟩ "Searing Touch" == 0 &&
    bbGyCountNamed ls4 ⟨0⟩ "Searing Touch" == 1
  -- 6e. Layer-6 `cantHaveKeywords` forbids Buyback on a permanent; wildcard `loseKeywords` strips Buyback
  --     at cast time; exact `loseKeywords` strips one Buyback cost while preserving another; `"with"`/`"without buyback"` predicates!
  let ch0 := addPermanent bbMain bbStripBuybackStack ⟨1⟩ ⟨1⟩
  let (ch2, _) := bbCastInHand ch0 ⟨0⟩ bbSearingTouch
  let stripAtCastOk :=
    match ch2.pending with
    | .chooseTargets .. => true
    | _ => false
  let gCant0 := addPermanent bbMain bbBear ⟨0⟩ ⟨0⟩
  let cantId := (gCant0.permanentsOf ⟨0⟩)[0]!.id
  let gCant1 := gCant0.createEffect (.layered (.objects #[cantId]) (.abilities { keywords := #[Keyword.buyback (CostSpec.ofGeneric 2)] } .none) .untilEndOfTurn)
  let gCant2 := gCant1.createEffect (.gameRule (.cantHaveKeywords ⟨1⟩ { zones := .battlefield, pred := .anyObject } #[Keyword.buyback CostSpec.empty]) .untilEndOfTurn)
  let withPredOk :=
    EvalExpr.evalObjectPred gCant1 { controller := ⟨0⟩ } (.live (gCant1.object! cantId)) (.hasKeyword (.param .buyback)) &&
    !EvalExpr.evalObjectPred gCant2 { controller := ⟨0⟩ } (.live (gCant2.object! cantId)) (.hasKeyword (.param .buyback)) &&
    EvalExpr.evalObjectPred gCant2 { controller := ⟨0⟩ } (.live (gCant2.object! cantId)) (.not (.hasKeyword (.param .buyback)))
  let cantHaveOk :=
    stripAtCastOk && withPredOk &&
    gCant1.hasBuyback (gCant1.object! cantId) &&
    !gCant2.hasBuyback (gCant2.object! cantId)
  -- 6f. Max speed — Buyback {2} (CR 702.178a–b): inactive at speed 3, active at speed 4!
  let (ms3, _) := bbCastInHand (bbWithSpeed bbMain ⟨0⟩ 3) ⟨0⟩ bbMaxSpeedBuyback
  let msInactiveOk := ms3.pending == .activateManaAbilities ⟨0⟩
  let (ms4, _) := bbCastInHand (bbWithSpeed bbMain ⟨0⟩ 4) ⟨0⟩ bbMaxSpeedBuyback
  let msActiveOk :=
    match ms4.pending with
    | .resolutionChoice _ (.chooseOption (.buyback _)) =>
      let msDone := bbResolveStack (bbFinishCast (mustApply ms4 ⟨0⟩ .accept) ⟨0⟩)
      bbHandCountNamed msDone ⟨0⟩ "Max Speed Buyback Test" == 1
    | _ => false
  -- 6g. Layer-3 TextChange (`Island → Mountain`) on Walk the Aeons lets player sacrifice 3 Mountains!
  let tc0 := addPermanent (addPermanent (addPermanent bbMain bbMountain ⟨0⟩ ⟨0⟩) bbMountain ⟨0⟩ ⟨0⟩) bbMountain ⟨0⟩ ⟨0⟩
  let mtnIds := (tc0.permanentsOf ⟨0⟩).map (·.id)
  let (tc1, wtSpId) := bbCastInHand tc0 ⟨0⟩ bbWalkTheAeons
  let tc2 := tc1.createEffect
    (.layered (.objects #[wtSpId]) (.text (.replaceCreatureType .island .mountain)) .indefinite)
  let tc3 := mustApply tc2 ⟨0⟩ .accept
  let tc4 := mustApply tc3 ⟨0⟩ (.target (.player ⟨0⟩))
  let tc5 := bbFinishCast tc4 ⟨0⟩
  let tc6 := bbResolveStack (mustApply tc5 ⟨0⟩ (.choosePermanents mtnIds))
  let textChangeOk :=
    tc6.extraTurns.any (·.player == ⟨0⟩) &&
    (tc6.permanentsOf ⟨0⟩).isEmpty &&
    bbHandCountNamed tc6 ⟨0⟩ "Walk the Aeons" == 1
  staticContOk && staticPersistOk && nsFirstOk && nsSecondNoPrompt &&
    stripMidStackOk && cantHaveOk && msInactiveOk && msActiveOk && textChangeOk

#guard
  -- 6h. CR 734.1 proposal reversal on unpayable Buyback costs:
  --     (i) insufficient mana for Buyback {4}
  let (rMana0, _) := bbCastInHand (withMana bbMain ⟨0⟩ .red 1) ⟨0⟩ bbSearingTouch (manaN := 0)
  let rMana1 := mustApply (mustApply rMana0 ⟨0⟩ .accept) ⟨0⟩ (.target (.player ⟨1⟩))
  let rMana2 := mustApply rMana1 ⟨0⟩ .pay
  let revManaOk :=
    rMana2.stack.isEmpty &&
    bbHandCountNamed rMana2 ⟨0⟩ "Searing Touch" == 1 &&
    (rMana2.player ⟨0⟩).manaPool.total == 1
  --     (ii) insufficient life / cantLoseLife for Slaughter (`Buyback—Pay 4 life`)
  let cl0 := addPermanent (addPermanent bbMain bbBear ⟨1⟩ ⟨1⟩) bbCantLoseLifePerm ⟨0⟩ ⟨0⟩
  let bearId := (cl0.permanentsOf ⟨1⟩)[0]!.id
  let (cl1, _) := bbCastInHand cl0 ⟨0⟩ bbSlaughter
  let cl2 := mustApply (mustApply cl1 ⟨0⟩ .accept) ⟨0⟩ (.target (.permanent bearId))
  let cl3 := mustApply cl2 ⟨0⟩ .pay
  let revLifeOk := cl3.stack.isEmpty && bbHandCountNamed cl3 ⟨0⟩ "Slaughter" == 1
  --     (iii) insufficient cards in hand for Forbid (`Buyback—Discard two cards`, only 1 other card)
  let fb0 := addToHand (bbEveryColor bbMain ⟨1⟩ 6) bbFillerCard ⟨1⟩
  let (fb1, spId) := bbCastInHand fb0 ⟨0⟩ bbPlainInstant
  let fb2 := mustApply (bbFinishCast fb1 ⟨0⟩) ⟨0⟩ .pass
  let fb3 := addToHand fb2 bbForbid ⟨1⟩
  let fId := (handCardNamed fb3 ⟨1⟩ "Forbid").id
  let fb4 := mustApply (mustApply (mustApply fb3 ⟨1⟩ (.cast fId)) ⟨1⟩ .accept) ⟨1⟩ (.target (.card spId))
  let fb5 := mustApply fb4 ⟨1⟩ .pay
  let revDiscOk := fb5.stack.size == 1 && bbHandCountNamed fb5 ⟨1⟩ "Forbid" == 1
  --     (iv) cantSacrificeObject for Reaping the Rewards (`Buyback—Sacrifice a land`)
  let cs0 := addPermanent (addPermanent bbMain bbForest ⟨0⟩ ⟨0⟩) bbCantSacAura ⟨0⟩ ⟨0⟩
  let (cs1, _) := bbCastInHand cs0 ⟨0⟩ bbReapingTheRewards
  let cs2 := mustApply (mustApply cs1 ⟨0⟩ .accept) ⟨0⟩ .pay
  let revSacOk := cs2.stack.isEmpty && bbHandCountNamed cs2 ⟨0⟩ "Reaping the Rewards" == 1
  --     (v) insufficient energy for `Buyback—Pay {E}{E}`
  let (en1, _) := bbCastInHand bbMain ⟨0⟩ bbEnergyBuyback
  let en2 := mustApply (mustApply en1 ⟨0⟩ .accept) ⟨0⟩ .pay
  let revEnergyOk := en2.stack.isEmpty && bbHandCountNamed en2 ⟨0⟩ "Energy Buyback Test" == 1
  --     (vi) short library (1 card) for `Buyback—Mill two cards`
  let ml0 := bbClearLibrary bbMain ⟨0⟩
  let (ml1, _) := ml0.allocObject bbFillerCard ⟨0⟩ (.library ⟨0⟩) none
  let (ml2, _) := bbCastInHand ml1 ⟨0⟩ bbMillBuyback
  let ml3 := mustApply (mustApply ml2 ⟨0⟩ .accept) ⟨0⟩ .pay
  let revMillOk := ml3.stack.isEmpty && bbHandCountNamed ml3 ⟨0⟩ "Mill Buyback Test" == 1 && (ml3.player ⟨0⟩).library.size == 1
  revManaOk && revLifeOk && revDiscOk && revSacOk && revEnergyOk && revMillOk

#guard
  -- 6i. 3-player FFA multi-opponent `havePlayerGainLife` choice & 2HG per-head isolation (CR 810.5).
  let ffa0 := skipTo miniThreePlayer .precombatMain 60
  let p30 := ffa0.activePlayer
  let (ffa1, _) := bbCastInHand ffa0 p30 bbOppGainLifeBuyback
  let ffa2 := bbFinishCast (mustApply ffa1 p30 .accept) p30
  let ffaOk :=
    match ffa2.pending with
    | .resolutionChoice p (.payProposalCost _ (.havePlayerGainLife 3 opps)) =>
      if h : 1 < opps.size then
        let chosenOpp := opps[1]'h
        let ffa3 := bbResolveStack (mustApply ffa2 p (.chooseMode 1))
        p == p30 && opps.size == 2 &&
        (ffa3.player chosenOpp).life == 23 &&
        bbHandCountNamed ffa3 p30 "Opp-Gain-Life Buyback Test" == 1
      else false
    | _ => false
  -- 2HG: Player A cannot sacrifice teammate's land for Buyback—Sacrifice a land (CR 810.5).
  let thg0 := skipTo miniTwoHeadedGiant .precombatMain 60
  let pA := thg0.activePlayer
  let pMate := (thg0.livingPlayers.find? fun pl => pl.id != pA && thg0.areTeammates pA pl.id).get!.id
  let thg1 := addPermanent thg0 bbForest pMate pMate
  let (thg2, _) := bbCastInHand thg1 pA bbReapingTheRewards
  let thg3 := mustApply (mustApply thg2 pA .accept) pA .pay
  let thgOk :=
    thg3.stack.isEmpty &&
    bbHandCountNamed thg3 pA "Reaping the Rewards" == 1 &&
    (thg3.permanentsOf pMate).size == 1
  ffaOk && thgOk

#guard
  -- 6j. `Agent.choose` handles Buyback prompts cleanly & `Game.replayEvents` matches live state!
  let (ag0, _) := bbCastInHand bbMain ⟨0⟩ bbSearingTouch
  let agentOk :=
    match Agent.choose ag0 ⟨0⟩ with
    | some .decline => true
    | _ => false
  -- Replay determinism across Buyback cast + CR 616.1 Rest in Peace choice + return to hand!
  let r0 := addPermanent bbMain bbRestInPeace ⟨1⟩ ⟨1⟩
  let (r1, _) := bbCastInHand r0 ⟨0⟩ bbSearingTouch
  let r2 := mustApply r1 ⟨0⟩ .accept
  let r3 := mustApply r2 ⟨0⟩ (.target (.player ⟨1⟩))
  let r4 := bbFinishCast r3 ⟨0⟩
  let rPause := bbResolveStack r4
  let rFinal := bbResolveStack (bbChooseRepl rPause ⟨0⟩ .buybackReturnToHand)
  let rRep := r0.replayEvents (rFinal.events.extract r0.events.size rFinal.events.size)
  let replayOk :=
    rRep.events.size == rFinal.events.size &&
    (rRep.player ⟨1⟩).life == (rFinal.player ⟨1⟩).life &&
    bbHandCountNamed rRep ⟨0⟩ "Searing Touch" == bbHandCountNamed rFinal ⟨0⟩ "Searing Touch" &&
    bbGyCountNamed rRep ⟨0⟩ "Searing Touch" == bbGyCountNamed rFinal ⟨0⟩ "Searing Touch" &&
    bbExileCountNamed rRep "Searing Touch" == bbExileCountNamed rFinal "Searing Touch"
  agentOk && replayOk

end Mtg.Engine.Tests.Buyback
