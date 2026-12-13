import Mtg.Engine.Catalog
import Mtg.Engine.Game
import Mtg.Engine.Tests.Common

/-!
# Transmute (CR 702.53)

End-to-end parser, canonical `ToOracle` round-trip, CR 903.4 Commander color identity,
and runtime gameplay tests covering every aspect of CR 702.53 (`702.53a–b`):
- Parser, AST, `ParamKeywordTag.transmute`, `ActivationMechanicTag.transmute`,
  `KeywordAbility.transmute`, `KeywordAbility.transmuteCosts`, `KeywordAbility.hasTransmute`,
  `Keyword.transmute`, `KeywordAbility.isCumulative`, `KeywordAbility.matchesTag`,
  `KeywordAbility.displayOrder`, `KeywordAbility.expand`, `ActivatedAbility.transmuteAbility`,
  `ActivatedAbility.isTransmute`, `ActivatedAbility.isFromHand`, `ActivatedAbility.isSorcerySpeed`,
  `!isCycling` (CR 702.29 separation), `!isManaAbility` (CR 605.1a), `keywordColors` /
  `cardFullColorIdentity` (CR 903.4), `HasTextChange` (mana-symbol immunity vs. color-word
  and creature-type transformation inside non-mana costs, CR 612.2), negative invalid parse guards,
  and `renderFullOracle` structural `BEq CardDef` round-trips across official Gatherer Transmute
  cards (*Muddle the Mixture*, *Tolaria West*, *Drift of Phantasms*, *Dimir House Guard*,
  *Dizzy Spell*, *Brainspoil*, *Dimir Infiltrator*) plus `Transmute {0}`, `Transmute {X}{U}`,
  hybrid/Phyrexian `Transmute {U/B}{U/P}`, non-mana Transmute costs (`Transmute—Pay 2 life.`,
  `Transmute—Discard a card.`, `Transmute—{1}, Discard a card.`, `Transmute—Discard a white card.`,
  `Transmute—Sacrifice a Goblin.`, `Transmute—Tap an untapped creature you control.`,
  `Transmute—Mill two cards.`), dual distinct Transmute costs, coexistence with explicit printed
  abilities, hand & battlefield static/emblem/Equipment/Aura/temporary/token/mechanic-label
  (`Max speed —`, `Solved —`, `∞ —`)/Backup grants, `loseKeywords`, `cantHaveKeywords`,
  `"with"`/`"without transmute"` predicates, and hand-scoped cost reduction
- CR 702.53a / 307.5 / 602 / 605.1a core gameplay: hand-zone-only sorcery-speed activation
  (precombat & postcombat main phases with empty stack only; rejected during upkeep, draw, combat,
  end step, opponent's turn, or with any spell/ability on stack); immediate cost discard before
  priority passes (card already in graveyard while Transmute sits on stack); triggers normal discard
  watchers (CR 701.9) without triggering cycling watchers (CR 702.29) or Prowess/cast watchers
  (works under *Silence* `cantCastSpellsThisTurn`); library search matches ANY card type with the
  exact same mana value as the discarded card (creatures, instants, sorceries, artifacts,
  enchantments, planeswalkers, lands at MV 0, `{X}` cards with `X = 0` off-stack per CR 202.3e,
  Adventurer normal-face MV per CR 716.4, DFC front-face MV per CR 712.8a, and split-card combined
  MV per CR 202.3d / 709.4b, while excluding other mana values); found card is revealed
  (`PlayerEvent.revealed`, CR 701.20) and put into hand (not cast, not onto battlefield), then
  library shuffles (`PlayerEvent.shuffled`, CR 701.24e); fail-to-find (CR 701.23b) with matching
  cards present, with no matching cards present, and on an empty 0-card library (no reveal event,
  still shuffles); Land *Tolaria West* (MV 0, searches lands & 0-MV spells, does not consume a land
  play, still playable as a land); Instant/Creature/Sorcery cards preserving normal casting; zone
  exclusivity rejecting battlefield, graveyard, exile, library, stack, and opponent's hand;
  `Transmute {0}`, `Transmute {X}{U}` (chosen `X` does not alter off-stack MV per CR 202.3e), and
  hybrid/Phyrexian costs
- CR 702.53b multi-zone existence & LKI mana value (CR 608.2h / 202.3 / 709.4b / 712.8a / 716.4):
  Transmute continues to exist in `activatedAbilitiesOf` across battlefield, graveyard, exile,
  library, and stack; *Necrotic Ooze* (`copyActivatedFrom` graveyard creature cards) copies
  Transmute onto the battlefield (exists in `activatedAbilitiesOf` per 702.53b, cannot be activated
  from the battlefield per 702.53a); LKI mana value for discarded split card (combined MV 4),
  `{X}`-cost card (`X = 0`), DFC (front-face MV), Adventurer (normal-face MV), *Rest in Peace*
  exile replacement, *Library of Leng* unable to replace cost discards, mid-stack graveyard exile
  independence (CR 113.7a), stack-copied Transmute (both copies search with the discarded card's
  hand LKI mana value), and *Stifle* countering Transmute on the stack
- Non-mana Transmute costs, CR 118.3 fail-closed guards (duplicate self-discard, discard +
  exile-self from hand, discard + return-self, battlefield-only `{T}` / `Sacrifice this permanent`,
  and unmodeled `{Q}`), CR 602.2 / 734.1 proposal reversal, *Opposition Agent*, *Pithing Needle*,
  Split Second (CR 702.61a), *Training Grounds* vs. hand-scoped cost reductions, dual distinct
  instances (CR 113.2c), and explicit printed ability coexistence
- CR 613 Layers 1a, 3, and 6 & face-down Morph masking (CR 708.2a / 708.8): *Clone* & token copies
  (CR 707.2 / 702.53b), Layer 3 text changes (CR 612.2 non-mana cost transformation at runtime),
  Layer 6 static & emblem hand grants, battlefield static/Equipment/Aura/temporary/`Solved —`/
  `∞ —`/Backup grants, `Max speed — Transmute {1}{U}` (CR 702.178b: inactive at speed 3, active &
  activatable from hand at speed 4, active on battlefield at speed 4, NOT granted in graveyard/
  exile/library/stack at speed 4), Layer 6 removals (`loseAllAbilities`, wildcard & selective
  `loseKeywords`), CR 613.7a timestamps, CR 101.2 `cantHaveKeywords`, CR 613.8 dependencies,
  `"with"`/`"without transmute"` predicates, `"no abilities"` exclusion, and Morph face-down masking
- 3-player FFA multiplayer (incl. CR 800.4a controller departure), Two-Headed Giant per-head hand,
  mana, & library isolation (CR 810.5), and `Game.replayEvents` determinism
-/

namespace Mtg.Engine.Tests

open Mtg.Engine
open Mtg.Engine.Catalog

private def tmMainWithLibs : Game :=
  emptyHand (emptyHand (skipTo miniAfterDraw .precombatMain 40) ⟨0⟩) ⟨1⟩

private def tmMain : Game :=
  emptyLibrary (emptyLibrary tmMainWithLibs ⟨0⟩) ⟨1⟩

private def tmEveryColor (g : Game) (p : PlayerId) (n : Nat) : Game :=
  [Color.white, .blue, .black, .red, .green].foldl (fun acc c => withMana acc p c n) g

private def tmRoundtripOk (c : CardDef) : Bool :=
  c.modellingError?.isNone &&
    match parseOracleCard c.renderFullOracle with
    | .ok c2 => c2 == c
    | .error _ => false

/-- Advance from `g` to a target `Step` during `p`'s turn with `p` holding priority. -/
private def tmAdvanceToStep (g : Game) (p : PlayerId) (targetStep : Step) : Game :=
  let rec go (g : Game) : Nat → Game
    | 0 => g
    | n + 1 =>
      if g.step == targetStep && g.activePlayer == p && g.priority == p && g.pending == .none then g
      else go (applyIdle g) n
  go g 100

/-- Advance from `g` to `p`'s next precombat main phase. -/
private def tmNextMainOf (g : Game) (p : PlayerId) : Game :=
  let rec go (g : Game) : Nat → Game
    | 0 => g
    | n + 1 =>
      let g' := applyIdle g
      if g'.step == .precombatMain && g'.activePlayer == p && g'.priority == p && g'.pending == .none then
        g'
      else go g' n
  go g 100

/-- Find the first Transmute activated-ability index on `o` in `g`. -/
private def tmTransmuteIdx? (g : Game) (o : GameObject) : Option Nat :=
  (g.activatedAbilitiesOf o).findIdx? (·.isTransmute)

/-- Place a permanent on the battlefield with summoning sickness explicitly configured. -/
private def tmAddPerm (g : Game) (c : CardDef) (ctrl : PlayerId) (sick : Bool := false) :
    Game × ObjectId :=
  let g1 := insertObject g c ctrl .battlefield (some ctrl) { summoningSick := sick }
  (g1, g1.battlefield.back!.id)

/-- Activate the `abIdx`-th ability of `oid` for `p`, paying its mana cost (if prompted),
returning the game state with Transmute on the stack (before resolution). -/
private def tmActivateManaOnlyToStack (g : Game) (p : PlayerId) (oid : ObjectId) (abIdx : Nat) : Game :=
  let g1 := mustApply g p (.activate oid abIdx)
  match g1.pending with
  | .activateManaAbilities _ => mustApply g1 p .pay
  | _ => g1

/-- Extract candidate object IDs from a `Pending.resolutionChoice _ (.chooseObjects spec)`. -/
private def tmSearchCandidates (g : Game) : Array ObjectId :=
  match g.pending with
  | .resolutionChoice _ (.chooseObjects spec) => spec.candidates
  | _ => #[]

/-- Names of the candidate objects offered by the active library-search prompt. -/
private def tmSearchCandidateNames (g : Game) : Array String :=
  (tmSearchCandidates g).filterMap fun cid => (g.findObject? cid).map g.name

/-- Choose the first library-search candidate named `targetName` and settle. -/
private def tmPickSearchByName (g : Game) (p : PlayerId) (targetName : String) : Game :=
  match (tmSearchCandidates g).find? (fun cid => (g.findObject? cid).any (fun o => g.name o == targetName)) with
  | some cid => Idle.settle (mustApply g p (.choosePermanents #[cid])) 30
  | none => g

/-- Choose the first library-search candidate named `targetName` and resolve only any resulting
pending shuffle, leaving remaining stack items intact. -/
private def tmPickSearchStep (g : Game) (p : PlayerId) (targetName : String) : Game :=
  match (tmSearchCandidates g).find? (fun cid => (g.findObject? cid).any (fun o => g.name o == targetName)) with
  | some cid =>
    let g1 := mustApply g p (.choosePermanents #[cid])
    match g1.pending with
    | .resolveRandom _ => applyIdle g1
    | _ => g1
  | none => g

/-- Count `PlayerEvent.shuffled` events for `p` starting at index `sinceIdx`. -/
private def tmShuffleCountSince (g : Game) (p : PlayerId) (sinceIdx : Nat) : Nat :=
  (g.events.extract sinceIdx g.events.size).foldl (fun acc e =>
    match e.change with
    | .rules (.player (.shuffled q _)) => if q == p then acc + 1 else acc
    | _ => acc) 0

/-- Count `PlayerEvent.revealed` events for `p` starting at index `sinceIdx`. -/
private def tmRevealCountSince (g : Game) (p : PlayerId) (sinceIdx : Nat) : Nat :=
  (g.events.extract sinceIdx g.events.size).foldl (fun acc e =>
    match e.change with
    | .rules (.player (.revealed q _)) => if q == p then acc + 1 else acc
    | _ => acc) 0

/-- Count `PlayerEvent.searched` events for `p` starting at index `sinceIdx`. -/
private def tmSearchCountSince (g : Game) (p : PlayerId) (sinceIdx : Nat) : Nat :=
  (g.events.extract sinceIdx g.events.size).foldl (fun acc e =>
    match e.change with
    | .rules (.player (.searched q _ _)) => if q == p then acc + 1 else acc
    | _ => acc) 0

/-- True when a card named `name` is in `p`'s hand. -/
private def tmInHand (g : Game) (p : PlayerId) (name : String) : Bool :=
  (g.handObjects p).any (·.name == name)

/-- True when a card named `name` is in `p`'s graveyard. -/
private def tmInGraveyard (g : Game) (p : PlayerId) (name : String) : Bool :=
  g.objects.any fun o => o.zone == .graveyard p && o.name == name

/-- True when a card named `name` is in exile. -/
private def tmInExile (g : Game) (name : String) : Bool :=
  g.objects.any fun o => o.zone == .exile && o.name == name

/-- Current life total of player `p`. -/
private def tmLife (g : Game) (p : PlayerId) : Int :=
  (g.player p).life

/-- Pass priority around the table until the stack is empty or a pending choice pauses resolution. -/
private def tmPassToSearch (g : Game) : Nat → Game
  | 0 => g
  | n + 1 =>
    if g.pending != .none || g.stack.isEmpty then g
    else tmPassToSearch (mustApply g g.priority .pass) n

/-! ### Test Card Fixtures -/

/-- Official Gatherer Oracle text for *Muddle the Mixture* (Ravnica: City of Guilds, MV 2 Instant). -/
private def tmMuddleTheMixture : CardDef :=
  fromOracle [
    "Muddle the Mixture", "{U}{U}", "Instant",
    "Counter target instant or sorcery spell.",
    "Transmute {1}{U}{U} ({1}{U}{U}, Discard this card: Search your library for a card with the same mana value as this card, reveal it, put it into your hand, then shuffle. Transmute only as a sorcery.)"
  ]

/-- Official Gatherer Oracle text for *Tolaria West* (Future Sight, MV 0 Land). -/
private def tmTolariaWest : CardDef :=
  fromOracle [
    "Tolaria West", "Land",
    "This land enters tapped.",
    "{T}: Add {U}.",
    "Transmute {1}{U}{U} ({1}{U}{U}, Discard this card: Search your library for a card with the same mana value as this card, reveal it, put it into your hand, then shuffle. Transmute only as a sorcery.)"
  ]

/-- Official Gatherer Oracle text for *Drift of Phantasms* (Ravnica, MV 3 Creature). -/
private def tmDriftOfPhantasms : CardDef :=
  fromOracle [
    "Drift of Phantasms", "{2}{U}", "Creature — Spirit", "0/5",
    "Defender",
    "Flying",
    "Transmute {1}{U}{U} ({1}{U}{U}, Discard this card: Search your library for a card with the same mana value as this card, reveal it, put it into your hand, then shuffle. Transmute only as a sorcery.)"
  ]

/-- Official Gatherer Oracle text for *Dimir House Guard* (Ravnica, MV 4 Creature). -/
private def tmDimirHouseGuard : CardDef :=
  fromOracle [
    "Dimir House Guard", "{3}{B}", "Creature — Skeleton", "2/3",
    "Fear (This creature can't be blocked except by artifact creatures and/or black creatures.)",
    "Sacrifice a creature: Regenerate this creature.",
    "Transmute {1}{B}{B} ({1}{B}{B}, Discard this card: Search your library for a card with the same mana value as this card, reveal it, put it into your hand, then shuffle. Transmute only as a sorcery.)"
  ]

/-- Official Gatherer Oracle text for *Dizzy Spell* (Ravnica, MV 1 Instant). -/
private def tmDizzySpell : CardDef :=
  fromOracle [
    "Dizzy Spell", "{U}", "Instant",
    "Target creature gets -3/-0 until end of turn.",
    "Transmute {1}{U}{U} ({1}{U}{U}, Discard this card: Search your library for a card with the same mana value as this card, reveal it, put it into your hand, then shuffle. Transmute only as a sorcery.)"
  ]

/-- Official Gatherer Oracle text for *Brainspoil* (Ravnica, MV 5 Sorcery). -/
private def tmBrainspoil : CardDef :=
  fromOracle [
    "Brainspoil", "{3}{B}{B}", "Sorcery",
    "Destroy target creature. It can't be regenerated.",
    "Transmute {1}{B}{B} ({1}{B}{B}, Discard this card: Search your library for a card with the same mana value as this card, reveal it, put it into your hand, then shuffle. Transmute only as a sorcery.)"
  ]

/-- Official Gatherer Oracle text for *Dimir Infiltrator* (Ravnica, MV 2 Creature). -/
private def tmDimirInfiltrator : CardDef :=
  fromOracle [
    "Dimir Infiltrator", "{U}{B}", "Creature — Spirit", "1/3",
    "This creature can't be blocked.",
    "Transmute {1}{U}{B} ({1}{U}{B}, Discard this card: Search your library for a card with the same mana value as this card, reveal it, put it into your hand, then shuffle. Transmute only as a sorcery.)"
  ]

private def tmColorlessBlackTransmute : CardDef :=
  fromOracle [
    "Obsidian Lens Transmute Test", "{2}", "Artifact",
    "Transmute {1}{B}{B}"
  ]

private def tmCost0 : CardDef :=
  fromOracle [
    "Free Transmute Test", "{1}{U}", "Instant",
    "You gain 1 life.",
    "Transmute {0}"
  ]

private def tmCostXU : CardDef :=
  fromOracle [
    "Variable Transmute Test", "{X}{U}{U}", "Sorcery",
    "You gain 1 life.",
    "Transmute {X}{U}"
  ]

private def tmHybridPhyrexian : CardDef :=
  fromOracle [
    "Phyrexian Transmute Test", "{1}{U}", "Creature — Spirit", "1/2",
    "Transmute {U/B}{U/P}"
  ]

private def tmDualDistinct : CardDef :=
  fromOracle [
    "Dual Transmute Test", "{1}{U}", "Creature — Spirit", "2/2",
    "Transmute {1}{U}{U}",
    "Transmute {2}{B}"
  ]

private def tmCoexistExplicit : CardDef :=
  fromOracle [
    "Coexist Transmute Test", "{1}{U}", "Creature — Spirit", "2/2",
    "{1}: You gain 1 life.",
    "Transmute {1}{U}"
  ]

private def tmPayLife : CardDef :=
  fromOracle [
    "Blood Transmute Test", "{1}{B}", "Creature — Spirit", "2/2",
    "Transmute—Pay 2 life."
  ]

private def tmDiscardOther : CardDef :=
  fromOracle [
    "Mind Transmute Test", "{1}{U}", "Creature — Spirit", "2/2",
    "Transmute—Discard a card."
  ]

private def tmManaDiscard : CardDef :=
  fromOracle [
    "Mana Discard Transmute Test", "{1}{U}", "Creature — Spirit", "2/2",
    "Transmute—{1}, Discard a card."
  ]

private def tmDiscardWhite : CardDef :=
  fromOracle [
    "White Discard Transmute Test", "{1}{W}", "Creature — Spirit", "2/2",
    "Transmute—Discard a white card."
  ]

private def tmSacGoblin : CardDef :=
  fromOracle [
    "Goblin Transmute Test", "{1}{R}", "Creature — Goblin", "2/2",
    "Transmute—Sacrifice a Goblin."
  ]

private def tmTapCreature : CardDef :=
  fromOracle [
    "Tap Creature Transmute Test", "{1}{U}", "Creature — Spirit", "2/2",
    "Transmute—Tap an untapped creature you control."
  ]

private def tmMillTwo : CardDef :=
  fromOracle [
    "Mill Transmute Test", "{1}{U}", "Creature — Spirit", "2/2",
    "Transmute—Mill two cards."
  ]

-- CR 118.3 / 602.2b invalid hand-cost conflict fixtures
private def tmDoubleDiscard : CardDef :=
  fromOracle [
    "Double Discard Transmute Test", "{1}{U}", "Creature — Spirit", "2/2",
    "Transmute—Discard this card."
  ]

private def tmExileSelfHand : CardDef :=
  fromOracle [
    "Exile Self Hand Transmute Test", "{1}{U}", "Creature — Spirit", "2/2",
    "Transmute—Exile this card from your hand."
  ]

private def tmReturnSelfConflict : CardDef :=
  fromOracle [
    "Return Self Transmute Test", "{1}{U}", "Creature — Spirit", "2/2",
    "Transmute—Return this permanent to its owner's hand."
  ]

private def tmTapSelfConflict : CardDef :=
  fromOracle [
    "Tap Self Transmute Test", "{1}{U}", "Creature — Spirit", "2/2",
    "Transmute—{T}."
  ]

private def tmSacSelfConflict : CardDef :=
  fromOracle [
    "Sac Self Transmute Test", "{1}{U}", "Creature — Spirit", "2/2",
    "Transmute—Sacrifice this permanent."
  ]

private def tmUntapQConflict : CardDef :=
  fromOracle [
    "Untap Q Transmute Test", "{1}{U}", "Creature — Spirit", "2/2",
    "Transmute—{Q}."
  ]

-- Special-layout Transmute source cards (split, DFC, Adventurer)
private def tmSplitTransmute : CardDef :=
  fromOracle [
    "Left Echo Transmute Test", "{1}{U}", "Instant",
    "You gain 1 life.",
    "Transmute {1}{U}",
    "//SPLIT//",
    "Right Echo Transmute Test", "{1}{R}", "Instant",
    "You gain 1 life."
  ]

private def tmDfcTransmute : CardDef :=
  fromOracle [
    "Front Spirit Transmute Test", "{2}{U}", "Creature — Spirit", "2/2",
    "Transmute {1}{U}",
    "//",
    "Back Shade Transmute Test", "Creature — Shade", "4/4",
    "Color indicator: Black"
  ]

private def tmAdvTransmute : CardDef :=
  fromOracle [
    "Questing Spirit Transmute Test", "{2}{U}", "Creature — Spirit", "2/3",
    "Transmute {1}{U}",
    "//ADV//",
    "Quick Whisper Transmute Test", "{U}", "Instant — Adventure",
    "You gain 1 life."
  ]

-- Library search target cards across all card types and mana values
private def tmLandMv0 : CardDef :=
  fromOracle ["Island Transmute Test", "Basic Land — Island"]

private def tmSpellMv0 : CardDef :=
  fromOracle ["Ornithopter Transmute Test", "{0}", "Artifact Creature — Thopter", "0/2", "Flying"]

private def tmInstantMv1 : CardDef :=
  fromOracle ["Optic Spark Transmute Test", "{U}", "Instant", "You gain 1 life."]

private def tmCreatureMv2 : CardDef :=
  fromOracle ["Bear Transmute Test", "{1}{G}", "Creature — Bear", "2/2"]

private def tmInstantMv2 : CardDef :=
  fromOracle ["Pulse Transmute Test", "{1}{U}", "Instant", "You gain 2 life."]

private def tmSorceryMv2 : CardDef :=
  fromOracle ["Ponderous Transmute Test", "{1}{B}", "Sorcery", "You gain 2 life."]

private def tmArtifactMv2 : CardDef :=
  fromOracle ["Signet Transmute Test", "{2}", "Artifact"]

private def tmEnchantmentMv2 : CardDef :=
  fromOracle ["Aura Rune Transmute Test", "{1}{W}", "Enchantment"]

private def tmXSpellMv2 : CardDef :=
  fromOracle ["Variable Bolt Transmute Test", "{X}{R}{R}", "Sorcery", "You gain 1 life."]

private def tmDfcFrontMv2 : CardDef :=
  fromOracle [
    "Front Relic Transmute Test", "{1}{U}", "Artifact",
    "//",
    "Back Monster Transmute Test", "Creature — Horror", "5/5",
    "Color indicator: Blue"
  ]

private def tmAdvNormalMv2 : CardDef :=
  fromOracle [
    "Wandering Mage Transmute Test", "{1}{U}", "Creature — Wizard", "2/1",
    "//ADV//",
    "Tiny Bolt Transmute Test", "{R}", "Instant — Adventure",
    "You gain 1 life."
  ]

private def tmSplitMv4 : CardDef :=
  fromOracle [
    "Twin Left Transmute Test", "{1}{U}", "Instant",
    "You gain 1 life.",
    "//SPLIT//",
    "Twin Right Transmute Test", "{1}{R}", "Instant",
    "You gain 1 life."
  ]

private def tmCreatureMv3 : CardDef :=
  fromOracle ["Courser Transmute Test", "{2}{G}", "Creature — Centaur", "3/3"]

private def tmPlaneswalkerMv3 : CardDef :=
  fromOracle [
    "Adept Walker Transmute Test", "{1}{U}{U}", "Legendary Planeswalker — Jace", "Loyalty: 3",
    "+1: You gain 1 life."
  ]

private def tmCreatureMv4 : CardDef :=
  fromOracle ["Goliath Transmute Test", "{2}{G}{G}", "Creature — Beast", "4/4"]

private def tmCreatureMv5 : CardDef :=
  fromOracle ["Giant Transmute Test", "{4}{G}", "Creature — Giant", "5/5"]

private def tmEtbCreatureMv2 : CardDef :=
  fromOracle [
    "Etb Bear Transmute Test", "{1}{G}", "Creature — Bear", "2/2",
    "When this creature enters, you gain 3 life."
  ]

private def tmVanillaGoblin : CardDef :=
  fromOracle ["Goblin Grunt Transmute Test", "{R}", "Creature — Goblin", "1/1"]

private def tmVanillaElf : CardDef :=
  fromOracle ["Elf Scout Transmute Test", "{G}", "Creature — Elf", "1/1"]

private def tmWhiteDummy : CardDef :=
  fromOracle ["White Squire Transmute Test", "{W}", "Creature — Human", "1/1"]

private def tmBlueDummy : CardDef :=
  fromOracle ["Blue Squire Transmute Test", "{U}", "Creature — Human", "1/1"]

-- Watchers, disruptors, replacements, and Layer 6 fixtures
private def tmDiscardWatcher : CardDef :=
  fromOracle [
    "Discard Scribe Transmute Test", "{1}{B}", "Enchantment",
    "Whenever you discard a card, you gain 1 life."
  ]

private def tmCycleWatcher : CardDef := {
  name := "Cycle Scribe Transmute Test"
  manaCost := ManaCost.ofGenericAndColor 1 .white
  types := #[.enchantment]
  triggeredAbilities := #[{
    pattern := .discard .you .anyObject (mustBeCycle := true)
    effect := { body := .life (.gain .you (.const 4)) }
  }]
}

private def tmProwessMonk : CardDef :=
  fromOracle [
    "Prowess Monk Transmute Test", "{U}", "Creature — Monk", "1/1",
    "Prowess"
  ]

private def tmSilenceLock : CardDef :=
  fromOracle [
    "Silence Lock Transmute Test", "{W}", "Instant",
    "Your opponents can't cast spells this turn."
  ]

private def tmOppositionAgent : CardDef :=
  fromOracle [
    "Opposition Agent",
    "{2}{B}",
    "Creature — Human Rogue",
    "3/2",
    "Flash",
    "You control your opponents while they're searching their libraries.",
    "While an opponent is searching their library, they exile each card they find. You may play those cards for as long as they remain exiled, and you may spend mana as though it were mana of any color to cast them."
  ]

private def tmStifle : CardDef :=
  fromOracle [
    "Stifle Transmute Test", "{U}", "Instant",
    "Counter target activated or triggered ability."
  ]

private def tmExileGyInstant : CardDef :=
  fromOracle [
    "Cremate Transmute Test", "{B}", "Instant",
    "Exile target card from a graveyard."
  ]

private def tmCopyAbilityEngine : CardDef :=
  fromOracle [
    "Copy Engine Transmute Test", "{2}", "Artifact",
    "{1}, {T}: Copy target activated or triggered ability you control. You may choose new targets for the copy."
  ]

private def tmSplitSecondSpell : CardDef :=
  fromOracle [
    "Sudden Pause Transmute Test", "{U}", "Instant",
    "Split second",
    "You gain 1 life."
  ]

private def tmRestInPeace : CardDef :=
  fromOracle [
    "Rest in Peace Transmute Test", "{1}{W}", "Enchantment",
    "If a card or token would be put into a graveyard from anywhere, exile it instead."
  ]

private def tmLibraryOfLeng : CardDef :=
  fromOracle [
    "Library of Leng Transmute Test", "{1}", "Artifact",
    "If an effect causes you to discard a card, discard it, but you may put it on top of your library instead of into your graveyard."
  ]

private def tmPithingNeedle : CardDef :=
  fromOracle [
    "Pithing Needle Transmute Test", "{1}", "Artifact",
    "As Pithing Needle Transmute Test enters, choose a nonland card name.",
    "Activated abilities of sources with the chosen name can't be activated unless they're mana abilities."
  ]

private def tmTrainingGrounds : CardDef :=
  fromOracle [
    "Training Grounds Transmute Test", "{U}", "Enchantment",
    "Activated abilities of creatures you control cost {2} less to activate. This effect can't reduce the mana in that cost to less than one mana."
  ]

private def tmHandCostReducer : CardDef :=
  fromOracle [
    "Hand Conduit Transmute Test", "{1}{U}", "Enchantment",
    "Activated abilities of cards in your hand cost {1} less to activate."
  ]

private def tmNecroticOoze : CardDef :=
  fromOracle [
    "Necrotic Ooze Transmute Test", "{2}{B}{B}", "Creature — Ooze", "4/3",
    "This creature has all activated abilities of all creature cards in your graveyard."
  ]

private def tmClone : CardDef :=
  fromOracle [
    "Clone Transmute Test", "{3}{U}", "Creature — Shapeshifter", "0/0",
    "You may have this creature enter as a copy of any creature on the battlefield."
  ]

private def tmStaticHandGrant : CardDef :=
  fromOracle [
    "Hand Transmute Anthem Test", "{2}{U}", "Enchantment",
    "Creature cards in your hand have transmute {1}{U}."
  ]

private def tmStaticInstantHandGrant : CardDef :=
  fromOracle [
    "Instant Transmute Anthem Test", "{2}{U}", "Enchantment",
    "Instant cards in your hand have transmute {1}{U}."
  ]

private def tmStaticBfGrant : CardDef :=
  fromOracle [
    "Bf Transmute Anthem Test", "{2}{U}", "Enchantment",
    "Creatures you control have transmute {1}{U}{U}."
  ]

private def tmStaticNonManaGrant : CardDef :=
  fromOracle [
    "NonMana Transmute Anthem Test", "{2}{B}", "Enchantment",
    "Creatures you control have \"Transmute—Pay 2 life.\""
  ]

private def tmEquipGrant : CardDef :=
  fromOracle [
    "Transmute Blade Test", "{2}", "Artifact — Equipment",
    "Equipped creature has transmute {1}{U}.",
    "Equip {1}"
  ]

private def tmAuraGrant : CardDef :=
  fromOracle [
    "Transmute Aura Test", "{1}{U}", "Enchantment — Aura",
    "Enchant creature",
    "Enchanted creature has transmute {1}{U}."
  ]

private def tmTempGrantSpell : CardDef :=
  fromOracle [
    "Temp Transmute Spell Test", "{U}", "Instant",
    "Target creature gains transmute {1}{U} until end of turn."
  ]

private def tmTempNonManaGrantSpell : CardDef :=
  fromOracle [
    "Temp NonMana Transmute Spell Test", "{U}", "Instant",
    "Target creature gains \"Transmute—{1}, Discard a card.\" until end of turn."
  ]

private def tmTokenCreator : CardDef :=
  fromOracle [
    "Transmute Summoner Test", "{2}{U}", "Sorcery",
    "Create a 2/2 blue Spirit creature token with transmute {1}{U}."
  ]

private def tmMaxSpeedCard : CardDef :=
  fromOracle [
    "Speed Transmute Test", "{1}{U}", "Creature — Spirit", "2/2",
    "Max speed — Transmute {1}{U}"
  ]

private def tmSolvedCase : CardDef :=
  fromOracle [
    "Case of the Transmute Test", "{1}{U}", "Enchantment — Case",
    "To solve — You control three or more creatures.",
    "Solved — Creatures you control have transmute {1}{U}."
  ]

private def tmInfinityCard : CardDef :=
  fromOracle [
    "Harnessed Transmute Test", "{2}{U}", "Creature — Spirit", "2/2",
    "∞ — Transmute {1}{U}"
  ]

private def tmBackupCard : CardDef :=
  fromOracle [
    "Backup Transmute Test", "{2}{U}", "Creature — Spirit", "2/2",
    "Backup 1",
    "Transmute {1}{U}"
  ]

private def tmMorphTransmute : CardDef :=
  fromOracle [
    "Masked Transmute Test", "{2}{U}", "Creature — Spirit", "2/2",
    "Morph {1}{U}",
    "Transmute {1}{U}{U}"
  ]

private def tmStaticLoseAll : CardDef :=
  fromOracle [
    "Dress Down Transmute Test", "{1}{U}", "Enchantment",
    "Creatures lose all abilities."
  ]

private def tmStaticLoseTm1UU : CardDef :=
  fromOracle [
    "Suppress Transmute Test", "{1}{U}", "Enchantment",
    "Creatures lose transmute {1}{U}{U}."
  ]

private def tmLoseTm1UUSpell : CardDef :=
  fromOracle [
    "Strip Transmute Test", "{U}", "Instant",
    "Target creature loses transmute {1}{U}{U} until end of turn."
  ]

private def tmCantHaveTm1UU : CardDef :=
  fromOracle [
    "Forbid Transmute Test", "{1}{W}", "Enchantment",
    "Creatures your opponents control can't have transmute {1}{U}{U}."
  ]

private def tmPredDepVigilance : CardDef :=
  fromOracle [
    "Transmute Banner Test", "{2}{W}", "Enchantment",
    "Creatures you control with transmute have vigilance."
  ]

private def tmPredBuff : CardDef :=
  fromOracle [
    "Transmute Lord Test", "{2}{U}", "Enchantment",
    "Creatures with transmute get +1/+1."
  ]

private def tmWithoutCantBlock : CardDef :=
  fromOracle [
    "Without Transmute Lock Test", "{2}{R}", "Enchantment",
    "Creatures without transmute can't block."
  ]

/-! ### 1. Parser, AST, `KeywordAbility`, `ActivatedAbility`, `Deck` Color Identity, `HasTextChange`, & `ToOracle` Round-Trips -/

#guard
  let mc1UU := ManaCost.ofGenericAndColors 1 [.blue, .blue]
  let mc2B := ManaCost.ofGenericAndColor 2 .black
  let kw1UU : KeywordAbility := Keyword.transmute (CostSpec.ofMana mc1UU)
  let kw2B : KeywordAbility := Keyword.transmute (CostSpec.ofMana mc2B)
  let ab1UU := ActivatedAbility.transmuteAbility (CostSpec.ofMana mc1UU)
  let tag := KeywordTag.param .transmute
  -- ParamKeywordTag & KeywordTag round-trips
  ParamKeywordTag.transmute.oracleName == "transmute" &&
  ParamKeywordTag.ofOracle? "transmute" == some .transmute &&
  ParamKeywordTag.ofOracle? "TRANSMUTE" == some .transmute &&
  KeywordTag.ofOracle? "transmute" == some tag &&
  -- KeywordAbility metadata & helpers
  !kw1UU.isCumulative &&
  kw1UU.matchesTag tag &&
  !Keyword.flying.matchesTag tag &&
  kw1UU.displayOrder == 162 &&
  KeywordAbility.hasTransmute #[Keyword.flying, kw1UU] &&
  !KeywordAbility.hasTransmute #[Keyword.flying, Keyword.transfigure (CostSpec.ofMana mc1UU)] &&
  KeywordAbility.transmuteCosts #[Keyword.flying, kw1UU, kw2B] ==
    #[CostSpec.ofMana mc1UU, CostSpec.ofMana mc2B] &&
  -- Non-cumulative merge deduplicates identical entries while keeping distinct entries
  KeywordAbility.merge #[kw1UU] #[kw1UU] == #[kw1UU] &&
  KeywordAbility.merge #[kw1UU] #[kw2B] == #[kw1UU, kw2B] &&
  -- KeywordAbility.expand & ActivatedAbility.transmuteAbility properties (CR 702.53a–b / 605.1a / 702.29)
  (let exp := KeywordAbility.expand kw1UU
   exp.activatedAbilities == #[ab1UU] &&
   exp.triggeredAbilities.isEmpty &&
   exp.staticAbilities.isEmpty &&
   exp.specialActions.isEmpty &&
   exp.additionalCosts.isEmpty &&
   exp.alternativeCosts.isEmpty &&
   exp.spellInstructions.isEmpty &&
   ab1UU.isTransmute &&
   ab1UU.isFromHand &&
   ab1UU.isSorcerySpeed &&
   ab1UU.timing == .sorcery &&
   ab1UU.activeZones == #[.hand] &&
   !ab1UU.isCycling &&
   !ab1UU.isModal &&
   !ab1UU.isManaAbility &&
   ab1UU.cost.discardSource &&
   ab1UU.effect.targets == {}) &&
  -- CR 903.4 Commander color identity includes colored mana symbols inside Transmute costs
  (keywordColors kw1UU == ColorSet.singleton .blue &&
   cardFullColorIdentity tmTolariaWest == ColorSet.singleton .blue &&
   cardFullColorIdentity tmColorlessBlackTransmute == ColorSet.singleton .black) &&
  -- HasTextChange: mana-cost immune; non-mana color words & creature types transform (CR 612.2)
  (let whiteToBlue : Array TextChange := #[.replaceColorWord .white .blue]
   let gobToElf : Array TextChange := #[.replaceCreatureType .goblin .elf]
   let discWhiteKw := tmDiscardWhite.keywords[0]!
   let sacGobKw := tmSacGoblin.keywords[0]!
   HasTextChange.applyTextChanges whiteToBlue kw1UU == kw1UU &&
   HasTextChange.applyTextChanges whiteToBlue discWhiteKw != discWhiteKw &&
   (ToOracle.toOracle { capitalize := true } (HasTextChange.applyTextChanges whiteToBlue discWhiteKw) ==
      "Transmute—Discard a blue card.") &&
   HasTextChange.applyTextChanges gobToElf sacGobKw != sacGobKw &&
   (ToOracle.toOracle { capitalize := true } (HasTextChange.applyTextChanges gobToElf sacGobKw) ==
      "Transmute—Sacrifice an Elf.")) &&
  -- Negative parse guards
  Parser.parseKeywordAbility "Transmute" == none &&
  Parser.parseKeywordAbility "Transmute—" == none &&
  Parser.parseKeywordAbility "Transmute notacost" == none &&
  Parser.parseKeywordAbility "Transmute 2 {U}" == none &&
  -- Canonical ToOracle round-trip across all official Gatherer & synthetic fixtures
  [tmMuddleTheMixture, tmTolariaWest, tmDriftOfPhantasms, tmDimirHouseGuard, tmDizzySpell,
   tmBrainspoil, tmDimirInfiltrator, tmColorlessBlackTransmute, tmCost0, tmCostXU,
   tmHybridPhyrexian, tmDualDistinct, tmCoexistExplicit, tmPayLife, tmDiscardOther,
   tmManaDiscard, tmDiscardWhite, tmSacGoblin, tmTapCreature, tmMillTwo, tmDoubleDiscard,
   tmExileSelfHand, tmReturnSelfConflict, tmTapSelfConflict, tmSacSelfConflict,
   tmUntapQConflict, tmSplitTransmute, tmDfcTransmute, tmAdvTransmute, tmStaticHandGrant,
   tmStaticInstantHandGrant, tmStaticBfGrant, tmStaticNonManaGrant, tmEquipGrant, tmAuraGrant,
   tmTempGrantSpell, tmTempNonManaGrantSpell, tmTokenCreator, tmMaxSpeedCard, tmSolvedCase,
   tmInfinityCard, tmBackupCard, tmMorphTransmute, tmStaticLoseAll, tmStaticLoseTm1UU,
   tmLoseTm1UUSpell, tmCantHaveTm1UU, tmPredDepVigilance, tmPredBuff, tmWithoutCantBlock,
   tmHandCostReducer].all tmRoundtripOk &&
  tmMuddleTheMixture.renderFullOracle.contains "Transmute {1}{U}{U}" &&
  tmTolariaWest.renderFullOracle.contains "Transmute {1}{U}{U}" &&
  tmDriftOfPhantasms.renderFullOracle.contains "Transmute {1}{U}{U}" &&
  tmDimirHouseGuard.renderFullOracle.contains "Transmute {1}{B}{B}" &&
  tmDizzySpell.renderFullOracle.contains "Transmute {1}{U}{U}" &&
  tmBrainspoil.renderFullOracle.contains "Transmute {1}{B}{B}" &&
  tmDimirInfiltrator.renderFullOracle.contains "Transmute {1}{U}{B}" &&
  tmCost0.renderFullOracle.contains "Transmute {0}" &&
  tmPayLife.renderFullOracle.contains "Transmute—Pay 2 life." &&
  tmManaDiscard.renderFullOracle.contains "Transmute—{1}, Discard a card." &&
  tmStaticHandGrant.renderFullOracle.contains "Creature cards in your hand have transmute {1}{U}." &&
  tmStaticBfGrant.renderFullOracle.contains "Creatures you control have transmute {1}{U}{U}." &&
  tmStaticNonManaGrant.renderFullOracle.contains "Creatures you control have \"Transmute—Pay 2 life.\"" &&
  tmTempGrantSpell.renderFullOracle.contains "Target creature gains transmute {1}{U} until end of turn." &&
  tmTempNonManaGrantSpell.renderFullOracle.contains "Target creature gains \"Transmute—{1}, Discard a card.\" until end of turn." &&
  tmLoseTm1UUSpell.renderFullOracle.contains "Target creature loses transmute {1}{U}{U} until end of turn." &&
  tmCantHaveTm1UU.renderFullOracle.contains "Creatures your opponents control can't have transmute {1}{U}{U}."

/-! ### 2. Core CR 702.53a Gameplay: Hand-Zone Sorcery Speed, Cost Discard, Exact-MV All-Type Filtering, Reveal/Shuffle & Fail-to-Find -/

-- 2a. Basic activation (*Muddle the Mixture* MV 2): immediate discard as cost before priority,
-- discard trigger fires while cycling trigger & Prowess do NOT, exact-MV all-type filtering
-- (Creature, Instant, Sorcery, Artifact, Enchantment, `{X}` off-stack CR 202.3e, DFC front-face
-- CR 712.8a, Adventurer normal-face CR 716.4 vs. excluded other MVs), reveal event + into hand
-- (no ETB/cast) + library shuffle (CR 701.24e), and works under *Silence*.
#guard
  let libCards : Array CardDef := #[
    tmLandMv0, tmSpellMv0, tmInstantMv1, tmCreatureMv2, tmInstantMv2, tmSorceryMv2,
    tmArtifactMv2, tmEnchantmentMv2, tmXSpellMv2, tmDfcFrontMv2, tmAdvNormalMv2,
    tmEtbCreatureMv2, tmCreatureMv3, tmSplitMv4, tmCreatureMv4, tmCreatureMv5
  ]
  let g0 := libCards.foldl (fun g c => addToLibraryTop g c ⟨0⟩)
    (addPermanent (addPermanent (addPermanent (addToHand (tmEveryColor tmMain ⟨0⟩ 6) tmMuddleTheMixture ⟨0⟩)
      tmProwessMonk ⟨0⟩ ⟨0⟩) tmDiscardWatcher ⟨0⟩ ⟨0⟩) tmCycleWatcher ⟨0⟩ ⟨0⟩)
  let mmObj := handCardNamed g0 ⟨0⟩ "Muddle the Mixture"
  let tmIdx := (tmTransmuteIdx? g0 mmObj).get!
  let life0 := tmLife g0 ⟨0⟩
  let evBefore := g0.events.size
  let gStack := tmActivateManaOnlyToStack g0 ⟨0⟩ mmObj.id tmIdx
  -- Immediately on stack (before resolution): card is already in graveyard; discard watcher triggered,
  -- cycling watcher did NOT, Prowess did NOT!
  let onStackOk :=
    (gStack.handObjects ⟨0⟩).isEmpty &&
    tmInGraveyard gStack ⟨0⟩ "Muddle the Mixture" &&
    gStack.stack.size == 2 &&
    gStack.power (namedPermanent gStack "Prowess Monk Transmute Test") == 1
  -- Let discard trigger resolve, then pass to Transmute search prompt
  let gSearch := tmPassToSearch gStack 20
  let candNames := tmSearchCandidateNames gSearch
  let filterOk :=
    candNames.size == 9 &&
    candNames.contains "Bear Transmute Test" &&
    candNames.contains "Pulse Transmute Test" &&
    candNames.contains "Ponderous Transmute Test" &&
    candNames.contains "Signet Transmute Test" &&
    candNames.contains "Aura Rune Transmute Test" &&
    candNames.contains "Variable Bolt Transmute Test" &&
    candNames.contains "Front Relic Transmute Test" &&
    candNames.contains "Wandering Mage Transmute Test" &&
    candNames.contains "Etb Bear Transmute Test" &&
    !candNames.contains "Island Transmute Test" &&
    !candNames.contains "Ornithopter Transmute Test" &&
    !candNames.contains "Optic Spark Transmute Test" &&
    !candNames.contains "Courser Transmute Test" &&
    !candNames.contains "Twin Left Transmute Test" &&
    !candNames.contains "Goliath Transmute Test" &&
    !candNames.contains "Giant Transmute Test"
  -- Pick `Etb Bear Transmute Test`: revealed, put into hand (NOT battlefield — no +3 ETB life!), shuffled!
  let gDone := tmPickSearchByName gSearch ⟨0⟩ "Etb Bear Transmute Test"
  let resolveOk :=
    tmInHand gDone ⟨0⟩ "Etb Bear Transmute Test" &&
    !onBattlefield gDone "Etb Bear Transmute Test" &&
    tmLife gDone ⟨0⟩ == life0 + 1 && -- +1 from Discard Scribe only (0 Cycle Scribe, 0 ETB Bear!)
    gDone.power (namedPermanent gDone "Prowess Monk Transmute Test") == 1 &&
    tmRevealCountSince gDone ⟨0⟩ evBefore == 1 &&
    tmSearchCountSince gDone ⟨0⟩ evBefore == 1 &&
    tmShuffleCountSince gDone ⟨0⟩ evBefore == 1
  -- Also works under *Silence* (`cantCastSpellsThisTurn`) because Transmute is an activated ability, not a spell!
  let gSil0 := addToLibraryTop
    (addToHand (addToHand (tmEveryColor (tmEveryColor tmMain ⟨0⟩ 6) ⟨1⟩ 6) tmSilenceLock ⟨1⟩) tmMuddleTheMixture ⟨0⟩)
    tmInstantMv2 ⟨0⟩
  let gSilP1 := mustApply gSil0 ⟨0⟩ .pass
  let silId := (handCardNamed gSilP1 ⟨1⟩ "Silence Lock Transmute Test").id
  let gSilLocked := Idle.settle (mustApply (mustApply gSilP1 ⟨1⟩ (.cast silId)) ⟨1⟩ .pay) 20
  let silMm := handCardNamed gSilLocked ⟨0⟩ "Muddle the Mixture"
  let gSilSearch := tmPassToSearch (tmActivateManaOnlyToStack gSilLocked ⟨0⟩ silMm.id (tmTransmuteIdx? gSilLocked silMm).get!) 10
  let gSilDone := tmPickSearchByName gSilSearch ⟨0⟩ "Pulse Transmute Test"
  let silenceOk :=
    !(gSilLocked.castSpell ⟨0⟩ silMm.id).isOk &&
    tmInHand gSilDone ⟨0⟩ "Pulse Transmute Test"
  onStackOk && filterOk && resolveOk && silenceOk

-- 2b. Fail-to-find (CR 701.23b) with matching cards present, with no matching cards in non-empty
-- library, and on an empty 0-card library: no reveal event, card stays discarded, library shuffles (CR 701.24e)!
#guard
  -- (i) Matching card exists in library, player chooses to find nothing (`#[]`)
  let gFtf0 := addToLibraryTop (addToHand (tmEveryColor tmMain ⟨0⟩ 6) tmMuddleTheMixture ⟨0⟩) tmCreatureMv2 ⟨0⟩
  let ev0 := gFtf0.events.size
  let ftfMm := handCardNamed gFtf0 ⟨0⟩ "Muddle the Mixture"
  let gFtfSearch := tmPassToSearch (tmActivateManaOnlyToStack gFtf0 ⟨0⟩ ftfMm.id (tmTransmuteIdx? gFtf0 ftfMm).get!) 10
  let gFtfDone := Idle.settle (mustApply gFtfSearch ⟨0⟩ (.choosePermanents #[])) 20
  let ftfWithMatchOk :=
    (gFtfDone.handObjects ⟨0⟩).isEmpty &&
    tmInGraveyard gFtfDone ⟨0⟩ "Muddle the Mixture" &&
    (gFtfDone.player ⟨0⟩).library.size == 1 &&
    tmRevealCountSince gFtfDone ⟨0⟩ ev0 == 0 &&
    tmSearchCountSince gFtfDone ⟨0⟩ ev0 == 1 &&
    tmShuffleCountSince gFtfDone ⟨0⟩ ev0 == 1
  -- (ii) Non-empty library with NO matching MV cards
  let gNoM0 := addToLibraryTop (addToHand (tmEveryColor tmMain ⟨0⟩ 6) tmMuddleTheMixture ⟨0⟩) tmCreatureMv5 ⟨0⟩
  let ev1 := gNoM0.events.size
  let noMMm := handCardNamed gNoM0 ⟨0⟩ "Muddle the Mixture"
  let gNoMSearch := tmPassToSearch (tmActivateManaOnlyToStack gNoM0 ⟨0⟩ noMMm.id (tmTransmuteIdx? gNoM0 noMMm).get!) 10
  let gNoMDone := Idle.settle (mustApply gNoMSearch ⟨0⟩ (.choosePermanents #[])) 20
  let noMatchOk :=
    (tmSearchCandidates gNoMSearch).isEmpty &&
    (gNoMDone.handObjects ⟨0⟩).isEmpty &&
    (gNoMDone.player ⟨0⟩).library.size == 1 &&
    tmRevealCountSince gNoMDone ⟨0⟩ ev1 == 0 &&
    tmShuffleCountSince gNoMDone ⟨0⟩ ev1 == 1
  -- (iii) Completely empty 0-card library still searches & emits CR 701.24e shuffle without revealing
  let gEmp0 := addToHand (tmEveryColor tmMain ⟨0⟩ 6) tmMuddleTheMixture ⟨0⟩
  let ev2 := gEmp0.events.size
  let empMm := handCardNamed gEmp0 ⟨0⟩ "Muddle the Mixture"
  let gEmpDone := Idle.settle (tmActivateManaOnlyToStack gEmp0 ⟨0⟩ empMm.id (tmTransmuteIdx? gEmp0 empMm).get!) 20
  let emptyLibOk :=
    (gEmpDone.handObjects ⟨0⟩).isEmpty &&
    tmInGraveyard gEmpDone ⟨0⟩ "Muddle the Mixture" &&
    tmRevealCountSince gEmpDone ⟨0⟩ ev2 == 0 &&
    tmSearchCountSince gEmpDone ⟨0⟩ ev2 == 1 &&
    tmShuffleCountSince gEmpDone ⟨0⟩ ev2 == 1
  ftfWithMatchOk && noMatchOk && emptyLibOk

-- 2c. *Tolaria West* (MV 0 Land: finds Lands & 0-MV spells, does NOT consume a land play, works
-- after land drop, still playable as a tapped land), *Drift of Phantasms* (MV 3 Creature finding
-- Planeswalker), *Brainspoil* (MV 5 Sorcery), *Dizzy Spell* (MV 1 Instant), `Transmute {0}`,
-- `Transmute {X}{U}` (CR 202.3e `X = 0` off-stack), & hybrid/Phyrexian `Transmute {U/B}{U/P}`!
#guard
  -- (i) Tolaria West: play a land first, then still transmute Tolaria West to find Island OR Ornithopter!
  let gTw0 := addToLibraryTop (addToLibraryTop (addToLibraryTop
    (addToHand (addToHand (tmEveryColor tmMain ⟨0⟩ 6) tmLandMv0 ⟨0⟩) tmTolariaWest ⟨0⟩)
    tmLandMv0 ⟨0⟩) tmSpellMv0 ⟨0⟩) tmInstantMv1 ⟨0⟩
  let islandHandId := (handCardNamed gTw0 ⟨0⟩ "Island Transmute Test").id
  let gTwPlayedLand := mustApply gTw0 ⟨0⟩ (.playLand islandHandId)
  let twObj := handCardNamed gTwPlayedLand ⟨0⟩ "Tolaria West"
  let gTwSearch := tmPassToSearch
    (tmActivateManaOnlyToStack gTwPlayedLand ⟨0⟩ twObj.id (tmTransmuteIdx? gTwPlayedLand twObj).get!) 10
  let twCands := tmSearchCandidateNames gTwSearch
  let gTwFoundSpell := tmPickSearchByName gTwSearch ⟨0⟩ "Ornithopter Transmute Test"
  let gTwFoundLand := tmPickSearchByName gTwSearch ⟨0⟩ "Island Transmute Test"
  -- Can also play Tolaria West normally as a tapped land!
  let gTwPlayNormal := mustApply (addToHand tmMain tmTolariaWest ⟨0⟩) ⟨0⟩
    (.playLand (handCardNamed (addToHand tmMain tmTolariaWest ⟨0⟩) ⟨0⟩ "Tolaria West").id)
  let tolariaWestOk :=
    twCands.size == 2 &&
    twCands.contains "Island Transmute Test" &&
    twCands.contains "Ornithopter Transmute Test" &&
    !twCands.contains "Optic Spark Transmute Test" &&
    tmInHand gTwFoundSpell ⟨0⟩ "Ornithopter Transmute Test" &&
    tmInHand gTwFoundLand ⟨0⟩ "Island Transmute Test" &&
    onBattlefield gTwPlayNormal "Tolaria West" &&
    (namedPermanent gTwPlayNormal "Tolaria West").status.tapped
  -- (ii) Drift of Phantasms (MV 3 Creature -> finds Planeswalker MV 3), Brainspoil (MV 5), Dizzy Spell (MV 1)
  let gDr0 := addToLibraryTop (addToLibraryTop (addToHand (tmEveryColor tmMain ⟨0⟩ 6) tmDriftOfPhantasms ⟨0⟩)
    tmPlaneswalkerMv3 ⟨0⟩) tmCreatureMv2 ⟨0⟩
  let drObj := handCardNamed gDr0 ⟨0⟩ "Drift of Phantasms"
  let gDrSearch := tmPassToSearch (tmActivateManaOnlyToStack gDr0 ⟨0⟩ drObj.id (tmTransmuteIdx? gDr0 drObj).get!) 10
  let gDrDone := tmPickSearchByName gDrSearch ⟨0⟩ "Adept Walker Transmute Test"
  let gBr0 := addToLibraryTop (addToHand (tmEveryColor tmMain ⟨0⟩ 6) tmBrainspoil ⟨0⟩) tmCreatureMv5 ⟨0⟩
  let brObj := handCardNamed gBr0 ⟨0⟩ "Brainspoil"
  let gBrDone := tmPickSearchByName
    (tmPassToSearch (tmActivateManaOnlyToStack gBr0 ⟨0⟩ brObj.id (tmTransmuteIdx? gBr0 brObj).get!) 10)
    ⟨0⟩ "Giant Transmute Test"
  let gDz0 := addToLibraryTop (addToHand (tmEveryColor tmMain ⟨0⟩ 6) tmDizzySpell ⟨0⟩) tmInstantMv1 ⟨0⟩
  let dzObj := handCardNamed gDz0 ⟨0⟩ "Dizzy Spell"
  let gDzDone := tmPickSearchByName
    (tmPassToSearch (tmActivateManaOnlyToStack gDz0 ⟨0⟩ dzObj.id (tmTransmuteIdx? gDz0 dzObj).get!) 10)
    ⟨0⟩ "Optic Spark Transmute Test"
  let iconicCardsOk :=
    tmSearchCandidateNames gDrSearch == #["Adept Walker Transmute Test"] &&
    tmInHand gDrDone ⟨0⟩ "Adept Walker Transmute Test" &&
    tmInHand gBrDone ⟨0⟩ "Giant Transmute Test" &&
    tmInHand gDzDone ⟨0⟩ "Optic Spark Transmute Test"
  -- (iii) `Transmute {0}` (0 mana), `Transmute {X}{U}` on `{X}{U}{U}` (choosing X=3 STILL has off-stack
  --       MV 2 per CR 202.3e, NOT 5!), and hybrid/Phyrexian `Transmute {U/B}{U/P}` paid with 2 life!
  let g0Cost := addToLibraryTop (addToHand tmMain tmCost0 ⟨0⟩) tmCreatureMv2 ⟨0⟩
  let c0Obj := handCardNamed g0Cost ⟨0⟩ "Free Transmute Test"
  let g0Done := tmPickSearchByName
    (tmPassToSearch (tmActivateManaOnlyToStack g0Cost ⟨0⟩ c0Obj.id (tmTransmuteIdx? g0Cost c0Obj).get!) 10)
    ⟨0⟩ "Bear Transmute Test"
  let gX0 := addToLibraryTop (addToLibraryTop
    (addToHand (tmEveryColor tmMain ⟨0⟩ 6) tmCostXU ⟨0⟩) tmCreatureMv2 ⟨0⟩) tmCreatureMv5 ⟨0⟩
  let xObj := handCardNamed gX0 ⟨0⟩ "Variable Transmute Test"
  let gXStep1 := mustApply gX0 ⟨0⟩ (.activate xObj.id (tmTransmuteIdx? gX0 xObj).get!)
  let gXStep2 := mustApply gXStep1 ⟨0⟩ (.chooseX 3)
  let gXStack := match gXStep2.pending with | .activateManaAbilities _ => mustApply gXStep2 ⟨0⟩ .pay | _ => gXStep2
  let gXSearch := tmPassToSearch gXStack 10
  let gXDone := tmPickSearchByName gXSearch ⟨0⟩ "Bear Transmute Test"
  let gPh0 := addToLibraryTop (addToHand (withMana tmMain ⟨0⟩ .black 1) tmHybridPhyrexian ⟨0⟩) tmCreatureMv2 ⟨0⟩
  let phObj := handCardNamed gPh0 ⟨0⟩ "Phyrexian Transmute Test"
  let phLife0 := tmLife gPh0 ⟨0⟩
  let gPh1 := mustApply gPh0 ⟨0⟩ (.activate phObj.id (tmTransmuteIdx? gPh0 phObj).get!)
  let gPh2 :=
    match gPh1.pending with
    | .resolutionChoice p (.chooseBool ..) => mustApply gPh1 p .accept -- pay 2 life for {U/P}
    | _ => gPh1
  let gPhStack :=
    match gPh2.pending with
    | .activateManaAbilities _ => mustApply gPh2 ⟨0⟩ .pay
    | _ => gPh2
  let gPhDone := tmPickSearchByName (tmPassToSearch gPhStack 10) ⟨0⟩ "Bear Transmute Test"
  let costVariantsOk :=
    tmInHand g0Done ⟨0⟩ "Bear Transmute Test" &&
    tmSearchCandidateNames gXSearch == #["Bear Transmute Test"] &&
    tmInHand gXDone ⟨0⟩ "Bear Transmute Test" &&
    tmLife gPhDone ⟨0⟩ == phLife0 - 2 &&
    tmInHand gPhDone ⟨0⟩ "Bear Transmute Test"
  tolariaWestOk && iconicCardsOk && costVariantsOk

-- 2d. Sorcery-speed timing (CR 307.5 / 702.53a) & strict hand-zone exclusivity!
#guard
  let gBase := addToLibraryTop (addToHand (tmEveryColor tmMainWithLibs ⟨0⟩ 6) tmMuddleTheMixture ⟨0⟩) tmCreatureMv2 ⟨0⟩
  let gPost := tmEveryColor (tmAdvanceToStep gBase ⟨0⟩ .postcombatMain) ⟨0⟩ 6
  let gUpkeep := tmEveryColor (tmAdvanceToStep gBase ⟨0⟩ .upkeep) ⟨0⟩ 6
  let gEnd := tmEveryColor (tmAdvanceToStep gBase ⟨0⟩ .end) ⟨0⟩ 6
  let gOppTurn := tmEveryColor (tmNextMainOf gBase ⟨1⟩) ⟨0⟩ 6
  let gOppP0Prio := mustApply gOppTurn ⟨1⟩ .pass
  -- Stack non-empty in own main phase: cast Instant first, try to activate Transmute in response -> REJECTED!
  let gWithStack0 := addToHand gBase tmInstantMv1 ⟨0⟩
  let instId := (handCardNamed gWithStack0 ⟨0⟩ "Optic Spark Transmute Test").id
  let gWithStack := mustApply (mustApply gWithStack0 ⟨0⟩ (.cast instId)) ⟨0⟩ .pay
  let mmPost := handCardNamed gPost ⟨0⟩ "Muddle the Mixture"
  let mmUp := handCardNamed gUpkeep ⟨0⟩ "Muddle the Mixture"
  let mmEnd := handCardNamed gEnd ⟨0⟩ "Muddle the Mixture"
  let mmOpp := handCardNamed gOppP0Prio ⟨0⟩ "Muddle the Mixture"
  let mmStk := handCardNamed gWithStack ⟨0⟩ "Muddle the Mixture"
  let gPostDone := tmPickSearchByName
    (tmPassToSearch (tmActivateManaOnlyToStack gPost ⟨0⟩ mmPost.id (tmTransmuteIdx? gPost mmPost).get!) 10)
    ⟨0⟩ "Bear Transmute Test"
  let timingOk :=
    tmInHand gPostDone ⟨0⟩ "Bear Transmute Test" &&
    !(gUpkeep.activateAbility ⟨0⟩ mmUp.id (tmTransmuteIdx? gUpkeep mmUp).get!).isOk &&
    !(gEnd.activateAbility ⟨0⟩ mmEnd.id (tmTransmuteIdx? gEnd mmEnd).get!).isOk &&
    !(gOppP0Prio.activateAbility ⟨0⟩ mmOpp.id (tmTransmuteIdx? gOppP0Prio mmOpp).get!).isOk &&
    !(gWithStack.activateAbility ⟨0⟩ mmStk.id (tmTransmuteIdx? gWithStack mmStk).get!).isOk
  -- Zone exclusivity: rejected from battlefield, graveyard, exile, library, stack, and opponent's hand!
  let (gBf, bfId) := tmAddPerm (tmEveryColor tmMain ⟨0⟩ 6) tmDriftOfPhantasms ⟨0⟩
  let gGy := addToGraveyard (tmEveryColor tmMain ⟨0⟩ 6) tmDriftOfPhantasms ⟨0⟩
  let gyId := (gGy.player ⟨0⟩).graveyard[0]!
  let gEx := insertObject (tmEveryColor tmMain ⟨0⟩ 6) tmDriftOfPhantasms ⟨0⟩ .exile
  let exId := (gEx.objects.find? fun o => o.zone == .exile && o.name == "Drift of Phantasms").get!.id
  let gLib := addToLibraryTop (tmEveryColor tmMain ⟨0⟩ 6) tmDriftOfPhantasms ⟨0⟩
  let libId := (gLib.player ⟨0⟩).library.back!
  let gCast0 := addToHand (tmEveryColor tmMain ⟨0⟩ 8) tmDriftOfPhantasms ⟨0⟩
  let castCardId := (handCardNamed gCast0 ⟨0⟩ "Drift of Phantasms").id
  let gOnStack := mustApply (mustApply gCast0 ⟨0⟩ (.cast castCardId)) ⟨0⟩ .pay
  let stackSpellId := gOnStack.stack.back!.objectId
  let gOppHand := addToHand (tmEveryColor tmMain ⟨0⟩ 6) tmDriftOfPhantasms ⟨1⟩
  let oppHandObj := handCardNamed gOppHand ⟨1⟩ "Drift of Phantasms"
  let zoneExclOk :=
    !(gBf.activateAbility ⟨0⟩ bfId (tmTransmuteIdx? gBf (gBf.object! bfId)).get!).isOk &&
    !(gGy.activateAbility ⟨0⟩ gyId (tmTransmuteIdx? gGy (gGy.object! gyId)).get!).isOk &&
    !(gEx.activateAbility ⟨0⟩ exId (tmTransmuteIdx? gEx (gEx.object! exId)).get!).isOk &&
    !(gLib.activateAbility ⟨0⟩ libId (tmTransmuteIdx? gLib (gLib.object! libId)).get!).isOk &&
    !(gOnStack.activateAbility ⟨0⟩ stackSpellId (tmTransmuteIdx? gOnStack (gOnStack.object! stackSpellId)).get!).isOk &&
    !(gOppHand.activateAbility ⟨0⟩ oppHandObj.id (tmTransmuteIdx? gOppHand oppHandObj).get!).isOk
  timingOk && zoneExclOk

/-! ### 3. CR 702.53b Multi-Zone Existence & LKI Mana Value Edge Cases -/

-- 3a. CR 702.53b: Transmute continues to exist as an activated ability across ALL zones
-- (battlefield, graveyard, exile, library, stack) and is copied by *Necrotic Ooze* on the
-- battlefield (present in `activatedAbilitiesOf`, not activatable from the battlefield)!
#guard
  let (gBf, bfId) := tmAddPerm (tmEveryColor tmMain ⟨0⟩ 6) tmDriftOfPhantasms ⟨0⟩
  let gGy := addToGraveyard (tmEveryColor tmMain ⟨0⟩ 6) tmDriftOfPhantasms ⟨0⟩
  let gyObj := gGy.object! (gGy.player ⟨0⟩).graveyard[0]!
  let gEx := insertObject (tmEveryColor tmMain ⟨0⟩ 6) tmDriftOfPhantasms ⟨0⟩ .exile
  let exObj := (gEx.objects.find? fun o => o.zone == .exile && o.name == "Drift of Phantasms").get!
  let gLib := addToLibraryTop (tmEveryColor tmMain ⟨0⟩ 6) tmDriftOfPhantasms ⟨0⟩
  let libObj := gLib.object! (gLib.player ⟨0⟩).library.back!
  let gCast0 := addToHand (tmEveryColor tmMain ⟨0⟩ 8) tmDriftOfPhantasms ⟨0⟩
  let gOnStack := mustApply (mustApply gCast0 ⟨0⟩ (.cast (handCardNamed gCast0 ⟨0⟩ "Drift of Phantasms").id)) ⟨0⟩ .pay
  let stackObj := gOnStack.object! gOnStack.stack.back!.objectId
  let (gOoze0, oozeId) := tmAddPerm (addToGraveyard (tmEveryColor tmMain ⟨0⟩ 6) tmDriftOfPhantasms ⟨0⟩)
    tmNecroticOoze ⟨0⟩
  let oozeObj := gOoze0.object! oozeId
  let oozeTmIdx? := tmTransmuteIdx? gOoze0 oozeObj
  (tmTransmuteIdx? gBf (gBf.object! bfId)).isSome &&
  (tmTransmuteIdx? gGy gyObj).isSome &&
  (tmTransmuteIdx? gEx exObj).isSome &&
  (tmTransmuteIdx? gLib libObj).isSome &&
  (tmTransmuteIdx? gOnStack stackObj).isSome &&
  oozeTmIdx?.isSome &&
  !(gOoze0.activateAbility ⟨0⟩ oozeId oozeTmIdx?.get!).isOk

-- 3b. LKI mana value across special card layouts (Split card combined MV 4 per CR 202.3d / 709.4b,
-- DFC front-face MV 3 per CR 712.8a, Adventurer normal-face MV 3 per CR 716.4), *Rest in Peace*,
-- *Library of Leng* (cannot replace cost discard), mid-stack graveyard exile (CR 113.7a),
-- stack-copied Transmute (both copies search with discarded card's hand LKI MV), and *Stifle*!
#guard
  -- (i) Split card with Transmute (`{1}{U} // {1}{R}`, combined off-stack MV 4): finds MV 4 cards
  --     including another split card (`Twin Left // Twin Right`, MV 4), NOT MV 2!
  let gSp0 := addToLibraryTop (addToLibraryTop (addToLibraryTop
    (addToHand (tmEveryColor tmMain ⟨0⟩ 6) tmSplitTransmute ⟨0⟩)
    tmCreatureMv4 ⟨0⟩) tmSplitMv4 ⟨0⟩) tmCreatureMv2 ⟨0⟩
  let spCard := handCardNamed gSp0 ⟨0⟩ "Left Echo Transmute Test"
  let gSpSearch := tmPassToSearch (tmActivateManaOnlyToStack gSp0 ⟨0⟩ spCard.id (tmTransmuteIdx? gSp0 spCard).get!) 10
  let spCands := tmSearchCandidateNames gSpSearch
  let gSpDone := tmPickSearchByName gSpSearch ⟨0⟩ "Twin Left Transmute Test"
  -- (ii) DFC with Transmute (front MV 3, back MV 0): finds MV 3, NOT MV 0!
  let gDfc0 := addToLibraryTop (addToLibraryTop
    (addToHand (tmEveryColor tmMain ⟨0⟩ 6) tmDfcTransmute ⟨0⟩) tmCreatureMv3 ⟨0⟩) tmSpellMv0 ⟨0⟩
  let dfcCard := handCardNamed gDfc0 ⟨0⟩ "Front Spirit Transmute Test"
  let gDfcSearch := tmPassToSearch (tmActivateManaOnlyToStack gDfc0 ⟨0⟩ dfcCard.id (tmTransmuteIdx? gDfc0 dfcCard).get!) 10
  let gDfcDone := tmPickSearchByName gDfcSearch ⟨0⟩ "Courser Transmute Test"
  -- (iii) Adventurer with Transmute (normal MV 3, adventure MV 1): finds MV 3, NOT MV 1!
  let gAdv0 := addToLibraryTop (addToLibraryTop
    (addToHand (tmEveryColor tmMain ⟨0⟩ 6) tmAdvTransmute ⟨0⟩) tmCreatureMv3 ⟨0⟩) tmInstantMv1 ⟨0⟩
  let advCard := handCardNamed gAdv0 ⟨0⟩ "Questing Spirit Transmute Test"
  let gAdvSearch := tmPassToSearch (tmActivateManaOnlyToStack gAdv0 ⟨0⟩ advCard.id (tmTransmuteIdx? gAdv0 advCard).get!) 10
  let gAdvDone := tmPickSearchByName gAdvSearch ⟨0⟩ "Courser Transmute Test"
  let specialLayoutOk :=
    spCands.size == 2 &&
    spCands.contains "Goliath Transmute Test" &&
    spCands.contains "Twin Left Transmute Test" &&
    !spCands.contains "Bear Transmute Test" &&
    tmInHand gSpDone ⟨0⟩ "Twin Left Transmute Test" &&
    tmSearchCandidateNames gDfcSearch == #["Courser Transmute Test"] &&
    tmInHand gDfcDone ⟨0⟩ "Courser Transmute Test" &&
    tmSearchCandidateNames gAdvSearch == #["Courser Transmute Test"] &&
    tmInHand gAdvDone ⟨0⟩ "Courser Transmute Test"
  -- (iv) *Rest in Peace* exiles discarded card instead of graveyard, Transmute STILL finds MV 2!
  --      *Library of Leng* CANNOT replace a cost discard (no prompt; card goes to graveyard)!
  let gRip0 := addToLibraryTop
    (addPermanent (addToHand (tmEveryColor tmMain ⟨0⟩ 6) tmMuddleTheMixture ⟨0⟩) tmRestInPeace ⟨0⟩ ⟨0⟩)
    tmCreatureMv2 ⟨0⟩
  let ripMm := handCardNamed gRip0 ⟨0⟩ "Muddle the Mixture"
  let gRipDone := tmPickSearchByName
    (tmPassToSearch (tmActivateManaOnlyToStack gRip0 ⟨0⟩ ripMm.id (tmTransmuteIdx? gRip0 ripMm).get!) 10)
    ⟨0⟩ "Bear Transmute Test"
  let gLeng0 := addToLibraryTop
    (addPermanent (addToHand (tmEveryColor tmMain ⟨0⟩ 6) tmMuddleTheMixture ⟨0⟩) tmLibraryOfLeng ⟨0⟩ ⟨0⟩)
    tmCreatureMv2 ⟨0⟩
  let lengMm := handCardNamed gLeng0 ⟨0⟩ "Muddle the Mixture"
  let gLengStack := tmActivateManaOnlyToStack gLeng0 ⟨0⟩ lengMm.id (tmTransmuteIdx? gLeng0 lengMm).get!
  let gLengDone := tmPickSearchByName (tmPassToSearch gLengStack 10) ⟨0⟩ "Bear Transmute Test"
  let replOk :=
    (gRipDone.player ⟨0⟩).graveyard.isEmpty &&
    tmInExile gRipDone "Muddle the Mixture" &&
    tmInHand gRipDone ⟨0⟩ "Bear Transmute Test" &&
    gLengStack.pending == .none &&
    tmInGraveyard gLengDone ⟨0⟩ "Muddle the Mixture" &&
    tmInHand gLengDone ⟨0⟩ "Bear Transmute Test"
  -- (v) CR 113.7a: exiling discarded Muddle the Mixture from graveyard in response does NOT stop resolution!
  let gEx0 := addToLibraryTop
    (addToHand (addToHand (tmEveryColor (tmEveryColor tmMain ⟨0⟩ 6) ⟨1⟩ 6) tmMuddleTheMixture ⟨0⟩)
      tmExileGyInstant ⟨1⟩)
    tmCreatureMv2 ⟨0⟩
  let exMm := handCardNamed gEx0 ⟨0⟩ "Muddle the Mixture"
  let gExStack := tmActivateManaOnlyToStack gEx0 ⟨0⟩ exMm.id (tmTransmuteIdx? gEx0 exMm).get!
  let gExP1 := mustApply gExStack ⟨0⟩ .pass
  let gyMmId := (gExP1.player ⟨0⟩).graveyard[0]!
  let cremId := (handCardNamed gExP1 ⟨1⟩ "Cremate Transmute Test").id
  let gExAfterCrem := tmPassToSearch (mustApply (proposeTargeted gExP1 ⟨1⟩ cremId (.card gyMmId)) ⟨1⟩ .pay) 20
  let gExDone := tmPickSearchByName gExAfterCrem ⟨0⟩ "Bear Transmute Test"
  -- (vi) Copying Transmute on the stack: BOTH copy and original search using discarded card's hand LKI MV!
  let gCp0 := addToLibraryTop (addToLibraryTop
    (addPermanent (addToHand (tmEveryColor tmMain ⟨0⟩ 8) tmMuddleTheMixture ⟨0⟩) tmCopyAbilityEngine ⟨0⟩ ⟨0⟩)
    tmCreatureMv2 ⟨0⟩) tmInstantMv2 ⟨0⟩
  let cpMm := handCardNamed gCp0 ⟨0⟩ "Muddle the Mixture"
  let gCp1 := tmActivateManaOnlyToStack gCp0 ⟨0⟩ cpMm.id (tmTransmuteIdx? gCp0 cpMm).get!
  let engId := (namedPermanent gCp1 "Copy Engine Transmute Test").id
  let origAbId := gCp1.stack.back!.objectId
  let gCp2 := mustApply (mustApply (mustApply gCp1 ⟨0⟩ (.activate engId 0)) ⟨0⟩ (.target (.card origAbId))) ⟨0⟩ .pay
  let gCp3 := passBoth gCp2 -- Copy Engine resolves -> copy of Transmute pushed on stack
  let gCpSearch1 := passBoth gCp3 -- Copy of Transmute resolves -> search #1
  let gCpSearch2 := passBoth (tmPickSearchStep gCpSearch1 ⟨0⟩ "Bear Transmute Test") -- Original resolves -> search #2
  let gCpDone := tmPickSearchByName gCpSearch2 ⟨0⟩ "Pulse Transmute Test"
  -- (vii) *Stifle* counters Transmute on stack: cost stays paid, card stays in graveyard, 0 searches/reveals/shuffles!
  let gSt0 := addToLibraryTop
    (addToHand (addToHand (tmEveryColor (tmEveryColor tmMain ⟨0⟩ 6) ⟨1⟩ 6) tmMuddleTheMixture ⟨0⟩)
      tmStifle ⟨1⟩)
    tmCreatureMv2 ⟨0⟩
  let evSt := gSt0.events.size
  let stMm := handCardNamed gSt0 ⟨0⟩ "Muddle the Mixture"
  let gStStack := tmActivateManaOnlyToStack gSt0 ⟨0⟩ stMm.id (tmTransmuteIdx? gSt0 stMm).get!
  let gStP1 := mustApply gStStack ⟨0⟩ .pass
  let stId := (handCardNamed gStP1 ⟨1⟩ "Stifle Transmute Test").id
  let stAbId := gStP1.stack.back!.objectId
  let gStDone := Idle.settle (mustApply (proposeTargeted gStP1 ⟨1⟩ stId (.card stAbId)) ⟨1⟩ .pay) 20
  let stackEdgeOk :=
    tmInExile gExDone "Muddle the Mixture" &&
    tmInHand gExDone ⟨0⟩ "Bear Transmute Test" &&
    tmInHand gCpDone ⟨0⟩ "Bear Transmute Test" &&
    tmInHand gCpDone ⟨0⟩ "Pulse Transmute Test" &&
    (gStDone.handObjects ⟨0⟩).isEmpty &&
    tmInGraveyard gStDone ⟨0⟩ "Muddle the Mixture" &&
    tmSearchCountSince gStDone ⟨0⟩ evSt == 0 &&
    tmRevealCountSince gStDone ⟨0⟩ evSt == 0 &&
    tmShuffleCountSince gStDone ⟨0⟩ evSt == 0
  specialLayoutOk && replOk && stackEdgeOk

/-! ### 4. Non-Mana Costs, CR 118.3 Fail-Closed Guards, Proposal Reversal, Disruptors & Cost Modifiers -/

-- 4a. Non-mana Transmute costs (life, discard another card, `{1}, Discard a card`, sacrifice Goblin,
-- tap untapped creature, mill 2 cards), insufficient-resource rejection, CR 118.3 fail-closed
-- conflicts, and CR 602.2 / 734.1 proposal reversal!
#guard
  -- (i) Pay 2 life + insufficient life rejection
  let gLife0 := addToLibraryTop (addToHand tmMain tmPayLife ⟨0⟩) tmCreatureMv2 ⟨0⟩
  let l0 := tmLife gLife0 ⟨0⟩
  let plCard := handCardNamed gLife0 ⟨0⟩ "Blood Transmute Test"
  let gLifeDone := tmPickSearchByName
    (tmPassToSearch (tmActivateManaOnlyToStack gLife0 ⟨0⟩ plCard.id (tmTransmuteIdx? gLife0 plCard).get!) 10)
    ⟨0⟩ "Bear Transmute Test"
  let gLowLife := gLife0.setLifeTotal ⟨0⟩ 1
  let payLifeOk :=
    tmLife gLifeDone ⟨0⟩ == l0 - 2 &&
    tmInHand gLifeDone ⟨0⟩ "Bear Transmute Test" &&
    !(gLowLife.activateAbility ⟨0⟩ plCard.id (tmTransmuteIdx? gLowLife plCard).get!).isOk
  -- (ii) Discard another card (cannot self-discard twice when alone in hand!) & `{1}, Discard a card`
  let gDiscAlone := addToLibraryTop (addToHand tmMain tmDiscardOther ⟨0⟩) tmCreatureMv2 ⟨0⟩
  let daCard := handCardNamed gDiscAlone ⟨0⟩ "Mind Transmute Test"
  let gDiscTwo := addToHand gDiscAlone tmBlueDummy ⟨0⟩
  let d2Card := handCardNamed gDiscTwo ⟨0⟩ "Mind Transmute Test"
  let d2OtherId := (handCardNamed gDiscTwo ⟨0⟩ "Blue Squire Transmute Test").id
  let gDisc1 := mustApply gDiscTwo ⟨0⟩ (.activate d2Card.id (tmTransmuteIdx? gDiscTwo d2Card).get!)
  let gDisc2 := mustApply gDisc1 ⟨0⟩ (.choosePermanents #[d2OtherId])
  let gDiscDone := tmPickSearchByName (tmPassToSearch gDisc2 10) ⟨0⟩ "Bear Transmute Test"
  let gMd0 := addToLibraryTop (addToHand (addToHand (tmEveryColor tmMain ⟨0⟩ 4) tmManaDiscard ⟨0⟩) tmBlueDummy ⟨0⟩)
    tmCreatureMv2 ⟨0⟩
  let mdCard := handCardNamed gMd0 ⟨0⟩ "Mana Discard Transmute Test"
  let mdOtherId := (handCardNamed gMd0 ⟨0⟩ "Blue Squire Transmute Test").id
  let gMd1 := mustApply gMd0 ⟨0⟩ (.activate mdCard.id (tmTransmuteIdx? gMd0 mdCard).get!)
  let gMd2 := mustApply gMd1 ⟨0⟩ .pay
  let gMd3 := mustApply gMd2 ⟨0⟩ (.choosePermanents #[mdOtherId])
  let gMdDone := tmPickSearchByName (tmPassToSearch gMd3 10) ⟨0⟩ "Bear Transmute Test"
  let discardOtherOk :=
    !(gDiscAlone.activateAbility ⟨0⟩ daCard.id (tmTransmuteIdx? gDiscAlone daCard).get!).isOk &&
    tmInHand gDiscDone ⟨0⟩ "Bear Transmute Test" &&
    tmInGraveyard gDiscDone ⟨0⟩ "Mind Transmute Test" &&
    tmInGraveyard gDiscDone ⟨0⟩ "Blue Squire Transmute Test" &&
    tmInHand gMdDone ⟨0⟩ "Bear Transmute Test"
  -- (iii) Sacrifice a Goblin, Tap an untapped creature, Mill two cards (incl. CR 701.17b < 2 library rejection!)
  let gGobNo := addToLibraryTop (addToHand tmMain tmSacGoblin ⟨0⟩) tmCreatureMv2 ⟨0⟩
  let gobNoCard := handCardNamed gGobNo ⟨0⟩ "Goblin Transmute Test"
  let (gGob0, gobId) := tmAddPerm gGobNo tmVanillaGoblin ⟨0⟩
  let gobCard := handCardNamed gGob0 ⟨0⟩ "Goblin Transmute Test"
  let gGob1 := mustApply gGob0 ⟨0⟩ (.activate gobCard.id (tmTransmuteIdx? gGob0 gobCard).get!)
  let gGob2 := mustApply gGob1 ⟨0⟩ (.choosePermanents #[gobId])
  let gGobDone := tmPickSearchByName (tmPassToSearch gGob2 10) ⟨0⟩ "Bear Transmute Test"
  let gTapNo := addToLibraryTop (addToHand tmMain tmTapCreature ⟨0⟩) tmCreatureMv2 ⟨0⟩
  let tapNoCard := handCardNamed gTapNo ⟨0⟩ "Tap Creature Transmute Test"
  let (gTap0, tapCrId) := tmAddPerm gTapNo tmVanillaElf ⟨0⟩ (sick := true)
  let tapCard := handCardNamed gTap0 ⟨0⟩ "Tap Creature Transmute Test"
  let gTap1 := mustApply gTap0 ⟨0⟩ (.activate tapCard.id (tmTransmuteIdx? gTap0 tapCard).get!)
  let gTap2 := mustApply gTap1 ⟨0⟩ (.choosePermanents #[tapCrId])
  let gTapDone := tmPickSearchByName (tmPassToSearch gTap2 10) ⟨0⟩ "Bear Transmute Test"
  let gMillShort := addToLibraryTop (addToHand tmMain tmMillTwo ⟨0⟩) tmCreatureMv2 ⟨0⟩
  let millShortCard := handCardNamed gMillShort ⟨0⟩ "Mill Transmute Test"
  let gMill0 := addToLibraryTop (addToLibraryTop (addToLibraryTop
    (addToHand tmMain tmMillTwo ⟨0⟩) tmCreatureMv2 ⟨0⟩) tmInstantMv1 ⟨0⟩) tmCreatureMv5 ⟨0⟩
  let millCard := handCardNamed gMill0 ⟨0⟩ "Mill Transmute Test"
  let gMillDone := tmPickSearchByName
    (tmPassToSearch (tmActivateManaOnlyToStack gMill0 ⟨0⟩ millCard.id (tmTransmuteIdx? gMill0 millCard).get!) 10)
    ⟨0⟩ "Bear Transmute Test"
  let nonManaOtherOk :=
    !(gGobNo.activateAbility ⟨0⟩ gobNoCard.id (tmTransmuteIdx? gGobNo gobNoCard).get!).isOk &&
    tmInHand gGobDone ⟨0⟩ "Bear Transmute Test" &&
    !onBattlefield gGobDone "Goblin Grunt Transmute Test" &&
    !(gTapNo.activateAbility ⟨0⟩ tapNoCard.id (tmTransmuteIdx? gTapNo tapNoCard).get!).isOk &&
    tmInHand gTapDone ⟨0⟩ "Bear Transmute Test" &&
    (gTapDone.object! tapCrId).status.tapped &&
    !(gMillShort.activateAbility ⟨0⟩ millShortCard.id (tmTransmuteIdx? gMillShort millShortCard).get!).isOk &&
    tmInHand gMillDone ⟨0⟩ "Bear Transmute Test" &&
    tmInGraveyard gMillDone ⟨0⟩ "Giant Transmute Test" &&
    tmInGraveyard gMillDone ⟨0⟩ "Optic Spark Transmute Test"
  -- (iv) CR 118.3 / 602.2b fail-closed hand-cost conflict guards
  let checkHandRejected (c : CardDef) : Bool :=
    let g := addToHand (tmEveryColor tmMain ⟨0⟩ 6) c ⟨0⟩
    let o := handCardNamed g ⟨0⟩ c.name
    match tmTransmuteIdx? g o with
    | some idx => !(g.activateAbility ⟨0⟩ o.id idx).isOk
    | none => false
  let failClosedOk :=
    [tmDoubleDiscard, tmExileSelfHand, tmReturnSelfConflict,
     tmTapSelfConflict, tmSacSelfConflict, tmUntapQConflict].all checkHandRejected
  -- (v) CR 602.2 / 734.1 proposal reversal: attempting `Muddle the Mixture` without enough mana
  --     and failing payment cleanly reverses the proposal (card stays in hand, mana unspent)!
  let gRev0 := addToHand (withMana tmMain ⟨0⟩ .blue 1) tmMuddleTheMixture ⟨0⟩
  let revCard := handCardNamed gRev0 ⟨0⟩ "Muddle the Mixture"
  let gRev1 := mustApply gRev0 ⟨0⟩ (.activate revCard.id (tmTransmuteIdx? gRev0 revCard).get!)
  let gRev2 := mustApply gRev1 ⟨0⟩ .pay
  let reversalOk :=
    gRev2.pending == .none &&
    gRev2.stack.isEmpty &&
    tmInHand gRev2 ⟨0⟩ "Muddle the Mixture" &&
    (gRev2.player ⟨0⟩).graveyard.isEmpty &&
    (gRev2.player ⟨0⟩).manaPool.blue == 1
  payLifeOk && discardOtherOk && nonManaOtherOk && failClosedOk && reversalOk

-- 4b. *Opposition Agent*, *Pithing Needle*, Split Second (CR 702.61a), *Training Grounds* vs.
-- hand-scoped cost reduction, dual distinct instances (CR 113.2c), & explicit printed coexistence!
#guard
  -- (i) *Opposition Agent*: opponent P1 controls P0's Transmute search, exiles the found card
  --     instead of putting it into P0's hand, and gains play-from-exile permission!
  let gOa0 := addToLibraryTop
    (addPermanent (addToHand (tmEveryColor tmMain ⟨0⟩ 6) tmMuddleTheMixture ⟨0⟩) tmOppositionAgent ⟨1⟩ ⟨1⟩)
    tmCreatureMv2 ⟨0⟩
  let oaMm := handCardNamed gOa0 ⟨0⟩ "Muddle the Mixture"
  let gOaSearch := tmPassToSearch (tmActivateManaOnlyToStack gOa0 ⟨0⟩ oaMm.id (tmTransmuteIdx? gOa0 oaMm).get!) 10
  let oaChooserOk :=
    match gOaSearch.pending with
    | .resolutionChoice p (.chooseObjects _) => p == ⟨1⟩
    | _ => false
  let gOaDone := tmPickSearchByName gOaSearch ⟨1⟩ "Bear Transmute Test"
  let oppAgentOk :=
    oaChooserOk &&
    !tmInHand gOaDone ⟨0⟩ "Bear Transmute Test" &&
    tmInExile gOaDone "Bear Transmute Test"
  -- (ii) *Pithing Needle* naming "Muddle the Mixture" blocks Transmute from hand (CR 602.5),
  --      while naming a different card does NOT block it!
  let (gPn0, pnId) := tmAddPerm
    (addToLibraryTop (addToHand (tmEveryColor tmMain ⟨0⟩ 6) tmMuddleTheMixture ⟨0⟩) tmCreatureMv2 ⟨0⟩)
    tmPithingNeedle ⟨1⟩
  let gPnBlocked := gPn0.change (.object pnId (.chosenName (some "Muddle the Mixture")))
  let gPnOther := gPn0.change (.object pnId (.chosenName (some "Bear Transmute Test")))
  let pnMm := handCardNamed gPn0 ⟨0⟩ "Muddle the Mixture"
  let pnIdx := (tmTransmuteIdx? gPn0 pnMm).get!
  let gPnOtherDone := tmPickSearchByName
    (tmPassToSearch (tmActivateManaOnlyToStack gPnOther ⟨0⟩ pnMm.id pnIdx) 10)
    ⟨0⟩ "Bear Transmute Test"
  let pithingNeedleOk :=
    !(gPnBlocked.activateAbility ⟨0⟩ pnMm.id pnIdx).isOk &&
    tmInHand gPnOtherDone ⟨0⟩ "Bear Transmute Test"
  -- (iii) Split Second blocks activating Transmute from hand (CR 702.61a)
  let gSs0 := addToHand (addToHand (tmEveryColor tmMain ⟨0⟩ 8) tmSplitSecondSpell ⟨0⟩) tmMuddleTheMixture ⟨0⟩
  let ssId := (handCardNamed gSs0 ⟨0⟩ "Sudden Pause Transmute Test").id
  let gSsOnStack := mustApply (mustApply gSs0 ⟨0⟩ (.cast ssId)) ⟨0⟩ .pay
  let ssMm := handCardNamed gSsOnStack ⟨0⟩ "Muddle the Mixture"
  let splitSecondOk :=
    !(gSsOnStack.activateAbility ⟨0⟩ ssMm.id (tmTransmuteIdx? gSsOnStack ssMm).get!).isOk
  -- (iv) *Training Grounds* (`creatures you control`) does NOT reduce Transmute in hand (CR 109.2),
  --      whereas hand-scoped `"Activated abilities of cards in your hand cost {1} less"` DOES reduce
  --      `Transmute {1}{U}{U}` to `{U}{U}`!
  let gTg0 := addToLibraryTop
    (addPermanent (addToHand (withMana tmMain ⟨0⟩ .blue 2) tmDriftOfPhantasms ⟨0⟩) tmTrainingGrounds ⟨0⟩ ⟨0⟩)
    tmCreatureMv3 ⟨0⟩
  let tgDr := handCardNamed gTg0 ⟨0⟩ "Drift of Phantasms"
  let tgIdx := (tmTransmuteIdx? gTg0 tgDr).get!
  let tgAb := (gTg0.activatedAbilitiesOf tgDr)[tgIdx]!
  let gHr0 := addToLibraryTop
    (addPermanent (addToHand (withMana tmMain ⟨0⟩ .blue 2) tmDriftOfPhantasms ⟨0⟩) tmHandCostReducer ⟨0⟩ ⟨0⟩)
    tmCreatureMv3 ⟨0⟩
  let hrDr := handCardNamed gHr0 ⟨0⟩ "Drift of Phantasms"
  let hrIdx := (tmTransmuteIdx? gHr0 hrDr).get!
  let hrAb := (gHr0.activatedAbilitiesOf hrDr)[hrIdx]!
  let gHrDone := tmPickSearchByName
    (tmPassToSearch (tmActivateManaOnlyToStack gHr0 ⟨0⟩ hrDr.id hrIdx) 10)
    ⟨0⟩ "Courser Transmute Test"
  let costReductionOk :=
    gTg0.activationManaCost ⟨0⟩ tgAb (some tgDr) == ManaCost.ofGenericAndColors 1 [.blue, .blue] &&
    gHr0.activationManaCost ⟨0⟩ hrAb (some hrDr) == ManaCost.ofColors [.blue, .blue] &&
    tmInHand gHrDone ⟨0⟩ "Courser Transmute Test"
  -- (v) Dual distinct Transmute costs (CR 113.2c) & explicit printed ability coexistence
  let gDual0 := addToLibraryTop (addToHand (tmEveryColor tmMain ⟨0⟩ 6) tmDualDistinct ⟨0⟩) tmCreatureMv2 ⟨0⟩
  let dualCard := handCardNamed gDual0 ⟨0⟩ "Dual Transmute Test"
  let dualAbs := gDual0.activatedAbilitiesOf dualCard
  let gDualA := tmPickSearchByName
    (tmPassToSearch (tmActivateManaOnlyToStack gDual0 ⟨0⟩ dualCard.id 0) 10) ⟨0⟩ "Bear Transmute Test"
  let gDualB := tmPickSearchByName
    (tmPassToSearch (tmActivateManaOnlyToStack gDual0 ⟨0⟩ dualCard.id 1) 10) ⟨0⟩ "Bear Transmute Test"
  let gCoex0 := addToHand tmMain tmCoexistExplicit ⟨0⟩
  let coexAbs := gCoex0.activatedAbilitiesOf (handCardNamed gCoex0 ⟨0⟩ "Coexist Transmute Test")
  let multiAndCoexOk :=
    dualAbs.size == 2 &&
    dualAbs.all (·.isTransmute) &&
    tmInHand gDualA ⟨0⟩ "Bear Transmute Test" &&
    tmInHand gDualB ⟨0⟩ "Bear Transmute Test" &&
    coexAbs.size == 2 &&
    coexAbs.any (·.isTransmute) &&
    coexAbs.any (!·.isTransmute)
  oppAgentOk && pithingNeedleOk && splitSecondOk && costReductionOk && multiAndCoexOk

/-! ### 5. CR 613 Layers 1a/3/6, Face-Down Morph Masking, Multiplayer (3P FFA & 2HG), & `replayEvents` -/

#guard
  -- (i) Layer 1a *Clone* copies Transmute on battlefield (CR 707.2 / 702.53b: present, not activatable from battlefield)
  let (gCl0, drBfId) := tmAddPerm (addToHand (tmEveryColor tmMain ⟨0⟩ 8) tmClone ⟨0⟩) tmDriftOfPhantasms ⟨0⟩
  let clCardId := (handCardNamed gCl0 ⟨0⟩ "Clone Transmute Test").id
  let gClCast := mustApply (mustApply gCl0 ⟨0⟩ (.cast clCardId)) ⟨0⟩ .pay
  let gClPaused := passBoth gClCast
  let gClDone :=
    match gClPaused.pending with
    | .chooseReplacement p choices =>
      match choices.find? (fun (c : ReplacementId) => c.kind == ReplacementEffectKind.entersAsCopy && c.grantor == some drBfId) with
      | some cId => Idle.settle (mustApply gClPaused p (.chooseReplacement cId)) 20
      | none => Idle.settle gClPaused 20
    | _ => Idle.settle gClPaused 20
  let cloneObj? := gClDone.battlefield.find? (fun o : GameObject => o.id != drBfId && gClDone.name o == "Drift of Phantasms")
  let copyOk :=
    match cloneObj? with
    | some cl =>
      gClDone.hasTransmute cl &&
      (tmTransmuteIdx? gClDone cl).isSome &&
      !(gClDone.activateAbility ⟨0⟩ cl.id (tmTransmuteIdx? gClDone cl).get!).isOk
    | none => false
  -- (ii) Layer 3 text change (CR 612.2): `Transmute—Discard a white card.` changed to blue at runtime!
  let gTc0 := addToLibraryTop (addToHand (addToHand tmMain tmDiscardWhite ⟨0⟩) tmBlueDummy ⟨0⟩) tmCreatureMv2 ⟨0⟩
  let tcCard := handCardNamed gTc0 ⟨0⟩ "White Discard Transmute Test"
  let tcBlueId := (handCardNamed gTc0 ⟨0⟩ "Blue Squire Transmute Test").id
  let gTcChanged := gTc0.createEffect
    (.layered (.objects #[tcCard.id]) (.text (.replaceColorWord .white .blue)) .indefinite)
  let gTc1 := mustApply gTcChanged ⟨0⟩ (.activate tcCard.id (tmTransmuteIdx? gTcChanged tcCard).get!)
  let gTc2 := mustApply gTc1 ⟨0⟩ (.choosePermanents #[tcBlueId])
  let gTcDone := tmPickSearchByName (tmPassToSearch gTc2 10) ⟨0⟩ "Bear Transmute Test"
  let textChangeOk :=
    !(gTc0.activateAbility ⟨0⟩ tcCard.id (tmTransmuteIdx? gTc0 tcCard).get!).isOk &&
    tmInHand gTcDone ⟨0⟩ "Bear Transmute Test"
  -- (iii) Layer 6 grants: static hand grant, emblem hand grant, battlefield static/Equipment/Aura/
  --       temporary/token/`Solved —`/`∞ —`/Backup grants, and `Max speed — Transmute {1}{U}`
  --       (CR 702.178b: inactive at speed 3, active & activatable from hand at speed 4, active on
  --       battlefield at speed 4, NOT granted in graveyard/exile/library/stack at speed 4)!
  let gHg0 := addToLibraryTop
    (addPermanent (addToHand (tmEveryColor tmMain ⟨0⟩ 6) tmCreatureMv2 ⟨0⟩) tmStaticHandGrant ⟨0⟩ ⟨0⟩)
    tmInstantMv2 ⟨0⟩
  let handBear := handCardNamed gHg0 ⟨0⟩ "Bear Transmute Test"
  let gHgDone := tmPickSearchByName
    (tmPassToSearch (tmActivateManaOnlyToStack gHg0 ⟨0⟩ handBear.id (tmTransmuteIdx? gHg0 handBear).get!) 10)
    ⟨0⟩ "Pulse Transmute Test"
  let handEmblemDef : CardDef := {
    name := "Transmute Hand Emblem"
    types := #[]
    staticAbilities := tmStaticInstantHandGrant.staticAbilities
  }
  let gEmb0 := addToLibraryTop
    (addToHand ((tmEveryColor tmMain ⟨0⟩ 6).createCommandObject ⟨0⟩ handEmblemDef) tmInstantMv2 ⟨0⟩)
    tmArtifactMv2 ⟨0⟩
  let embInst := handCardNamed gEmb0 ⟨0⟩ "Pulse Transmute Test"
  let gEmbDone := tmPickSearchByName
    (tmPassToSearch (tmActivateManaOnlyToStack gEmb0 ⟨0⟩ embInst.id (tmTransmuteIdx? gEmb0 embInst).get!) 10)
    ⟨0⟩ "Signet Transmute Test"
  let (gBfGr0, bfGrBearId) := tmAddPerm (addPermanent tmMain tmStaticBfGrant ⟨0⟩ ⟨0⟩) tmCreatureMv2 ⟨0⟩
  let (gEq0, eqBearId) := tmAddPerm tmMain tmCreatureMv2 ⟨0⟩
  let (gEq1, _) := gEq0.allocObject tmEquipGrant ⟨0⟩ .battlefield (some ⟨0⟩) (attachedTo := some eqBearId)
  let (gAu0, auBearId) := tmAddPerm tmMain tmCreatureMv2 ⟨0⟩
  let gAu1 := addAttachedAura gAu0 tmAuraGrant (gAu0.object! auBearId) ⟨0⟩ ⟨0⟩
  let (gTmp0, tmpBearId) := tmAddPerm (addToHand (tmEveryColor tmMainWithLibs ⟨0⟩ 6) tmTempGrantSpell ⟨0⟩) tmCreatureMv2 ⟨0⟩
  let tmpSpId := (handCardNamed gTmp0 ⟨0⟩ "Temp Transmute Spell Test").id
  let gTmp1 := Idle.settle (mustApply (proposeTargeted gTmp0 ⟨0⟩ tmpSpId (.permanent tmpBearId)) ⟨0⟩ .pay) 20
  let gTmpNext := tmNextMainOf gTmp1 ⟨0⟩
  let gTok0 := addToHand (tmEveryColor tmMain ⟨0⟩ 6) tmTokenCreator ⟨0⟩
  let tokSpId := (handCardNamed gTok0 ⟨0⟩ "Transmute Summoner Test").id
  let gTok1 := Idle.settle (mustApply (mustApply gTok0 ⟨0⟩ (.cast tokSpId)) ⟨0⟩ .pay) 20
  let tokObj? := gTok1.battlefield.find? (fun o => o.printed.isToken && gTok1.controlledBy o ⟨0⟩)
  let tokenGrantOk :=
    match tokObj? with
    | some tok =>
      gTok1.hasTransmute tok &&
      !gTok1.objectHasNoAbilities tok &&
      (tmTransmuteIdx? gTok1 tok).isSome &&
      !(gTok1.activateAbility ⟨0⟩ tok.id (tmTransmuteIdx? gTok1 tok).get!).isOk
    | none => false
  let (gBk0, bkBearId) := tmAddPerm (addToHand (tmEveryColor tmMain ⟨0⟩ 6) tmBackupCard ⟨0⟩) tmCreatureMv2 ⟨0⟩
  let bkSpId := (handCardNamed gBk0 ⟨0⟩ "Backup Transmute Test").id
  let gBkCast := passBoth (mustApply (mustApply gBk0 ⟨0⟩ (.cast bkSpId)) ⟨0⟩ .pay)
  let gBk1 :=
    match gBkCast.pending with
    | .chooseTargets p => Idle.settle (mustApply gBkCast p (.target (.permanent bkBearId))) 20
    | _ => Idle.settle gBkCast 20
  let (gSol0, solBearId) := tmAddPerm (addPermanent tmMain tmSolvedCase ⟨0⟩ ⟨0⟩) tmCreatureMv2 ⟨0⟩
  let solCaseId := (namedPermanent gSol0 "Case of the Transmute Test").id
  let gSol1 := gSol0.applyAbilityEffect ⟨0⟩ { body := .permanent (.setDesignation .this .solved true) } #[] (some solCaseId)
  let (gInf0, infId) := tmAddPerm tmMain tmInfinityCard ⟨0⟩
  let gInf1 := gInf0.applyAbilityEffect ⟨0⟩ { body := .permanent (.setDesignation .this .harnessed true) } #[] (some infId)
  let gSp3 := tmEveryColor (tmMain.record (GameEvent.speedSet tmMain.turnNumber ⟨0⟩ 3 (cause := .gameRule .speedIncrease))) ⟨0⟩ 6
  let gSp4 := tmEveryColor (tmMain.record (GameEvent.speedSet tmMain.turnNumber ⟨0⟩ 4 (cause := .gameRule .speedIncrease))) ⟨0⟩ 6
  let gMs3 := addToLibraryTop (addToHand gSp3 tmMaxSpeedCard ⟨0⟩) tmCreatureMv2 ⟨0⟩
  let gMs4 := addToLibraryTop (addToHand gSp4 tmMaxSpeedCard ⟨0⟩) tmCreatureMv2 ⟨0⟩
  let (gMs4Bf, ms4BfId) := tmAddPerm gSp4 tmMaxSpeedCard ⟨0⟩
  let gMs4Gy := addToGraveyard gSp4 tmMaxSpeedCard ⟨0⟩
  let gMs4Ex := insertObject gSp4 tmMaxSpeedCard ⟨0⟩ .exile
  let gMs4Lib := addToLibraryTop gSp4 tmMaxSpeedCard ⟨0⟩
  let ms3Card := handCardNamed gMs3 ⟨0⟩ "Speed Transmute Test"
  let ms4Card := handCardNamed gMs4 ⟨0⟩ "Speed Transmute Test"
  let gMs4Done := tmPickSearchByName
    (tmPassToSearch (tmActivateManaOnlyToStack gMs4 ⟨0⟩ ms4Card.id (tmTransmuteIdx? gMs4 ms4Card).get!) 10)
    ⟨0⟩ "Bear Transmute Test"
  let grantsOk :=
    tmInHand gHgDone ⟨0⟩ "Pulse Transmute Test" &&
    tmInHand gEmbDone ⟨0⟩ "Signet Transmute Test" &&
    gBfGr0.hasTransmute (gBfGr0.object! bfGrBearId) &&
    (tmTransmuteIdx? gBfGr0 (gBfGr0.object! bfGrBearId)).isSome &&
    gEq1.hasTransmute (gEq1.object! eqBearId) &&
    gAu1.hasTransmute (gAu1.object! auBearId) &&
    gTmp1.hasTransmute (gTmp1.object! tmpBearId) &&
    !gTmpNext.hasTransmute (gTmpNext.object! tmpBearId) &&
    tokenGrantOk &&
    (gBk1.object! bkBearId).status.plusOnePlusOne == 1 &&
    gBk1.hasTransmute (gBk1.object! bkBearId) &&
    !gSol0.hasTransmute (gSol0.object! solBearId) &&
    gSol1.hasTransmute (gSol1.object! solBearId) &&
    !gInf0.hasTransmute (gInf0.object! infId) &&
    gInf1.hasTransmute (gInf1.object! infId) &&
    -- Max speed CR 702.178b: hand + battlefield at speed 4, NOT speed 3, NOT gy/exile/library!
    (tmTransmuteIdx? gMs3 ms3Card).isNone &&
    !gMs3.hasTransmute ms3Card &&
    tmInHand gMs4Done ⟨0⟩ "Bear Transmute Test" &&
    gMs4Bf.hasTransmute (gMs4Bf.object! ms4BfId) &&
    !gMs4Gy.hasTransmute (gMs4Gy.object! (gMs4Gy.player ⟨0⟩).graveyard[0]!) &&
    !gMs4Ex.hasTransmute (gMs4Ex.objects.find? (fun o => o.zone == .exile && o.name == "Speed Transmute Test")).get! &&
    !gMs4Lib.hasTransmute (gMs4Lib.object! (gMs4Lib.player ⟨0⟩).library.back!)
  -- (iv) Layer 6 removals (`loseAllAbilities`, wildcard `loseKeywords #[.transmute CostSpec.empty]`,
  --      selective `loseKeywords`), CR 613.7a timestamps, CR 101.2 `cantHaveKeywords`, CR 613.8
  --      dependencies, `"with"`/`"without transmute"` predicates, `"no abilities"` exclusion,
  --      and face-down Morph masking (CR 708.2a / 708.8)!
  let (gAll0, allId) := tmAddPerm (addPermanent tmMain tmStaticLoseAll ⟨0⟩ ⟨0⟩) tmDualDistinct ⟨0⟩
  let (gWild0, wildId) := tmAddPerm tmMain tmDualDistinct ⟨0⟩
  let gWild1 := gWild0.createEffect
    (.layered (.objects #[wildId]) (.abilities {} (.loseKeywords #[.transmute CostSpec.empty])) .indefinite)
  let (gSel0, selId) := tmAddPerm (addPermanent tmMain tmStaticLoseTm1UU ⟨0⟩ ⟨0⟩) tmDualDistinct ⟨0⟩
  let selAbs := gSel0.activatedAbilitiesOf (gSel0.object! selId)
  let (gTsA, tsAId) := tmAddPerm (addPermanent (addPermanent tmMain tmStaticLoseTm1UU ⟨0⟩ ⟨0⟩) tmStaticBfGrant ⟨0⟩ ⟨0⟩) tmCreatureMv2 ⟨0⟩
  let (gTsB, tsBId) := tmAddPerm (addPermanent (addPermanent tmMain tmStaticBfGrant ⟨0⟩ ⟨0⟩) tmStaticLoseTm1UU ⟨0⟩ ⟨0⟩) tmCreatureMv2 ⟨0⟩
  let (gCh0, chId) := tmAddPerm (addPermanent (addPermanent tmMain tmCantHaveTm1UU ⟨1⟩ ⟨1⟩) tmStaticBfGrant ⟨0⟩ ⟨0⟩) tmDualDistinct ⟨0⟩
  let chAbs := gCh0.activatedAbilitiesOf (gCh0.object! chId)
  let (gDepA, depAId) := tmAddPerm (addPermanent (addPermanent tmMain tmPredDepVigilance ⟨0⟩ ⟨0⟩) tmStaticBfGrant ⟨0⟩ ⟨0⟩) tmCreatureMv2 ⟨0⟩
  let (gDepB, depBId) := tmAddPerm (addPermanent (addPermanent tmMain tmStaticBfGrant ⟨0⟩ ⟨0⟩) tmPredDepVigilance ⟨0⟩ ⟨0⟩) tmCreatureMv2 ⟨0⟩
  let gPred0 := addPermanent (addPermanent (addPermanent (addPermanent tmMain tmPredBuff ⟨0⟩ ⟨0⟩)
    tmWithoutCantBlock ⟨0⟩ ⟨0⟩) tmDriftOfPhantasms ⟨1⟩ ⟨1⟩) tmCreatureMv2 ⟨1⟩ ⟨1⟩
  let predDr := namedPermanent gPred0 "Drift of Phantasms"
  let predBear := namedPermanent gPred0 "Bear Transmute Test"
  let gM0 := addToHand (tmEveryColor tmMainWithLibs ⟨0⟩ 8) tmMorphTransmute ⟨0⟩
  let mCardId := (handCardNamed gM0 ⟨0⟩ "Masked Transmute Test").id
  let gMRes := Idle.settle
    (mustApply (mustApply (mustApply gM0 ⟨0⟩ (.cast mCardId)) ⟨0⟩ (.announceAlternativeCast true)) ⟨0⟩ .pay) 20
  let mPerm := gMRes.battlefield.find? (fun o => o.status.faceDown && gMRes.controlledBy o ⟨0⟩)
  let morphOk :=
    match mPerm with
    | some mp =>
      !gMRes.hasTransmute mp &&
      (tmTransmuteIdx? gMRes mp).isNone &&
      (let gMNext := tmEveryColor (tmNextMainOf gMRes ⟨0⟩) ⟨0⟩ 6
       let gTurnUp := Idle.settle (mustApply (mustApply gMNext ⟨0⟩ (.activate mp.id 0)) ⟨0⟩ .pay) 20
       let upObj := gTurnUp.object! mp.id
       !upObj.status.faceDown &&
       gTurnUp.hasTransmute upObj &&
       (tmTransmuteIdx? gTurnUp upObj).isSome)
    | none => false
  let layer6RemAndPredOk :=
    (gAll0.activatedAbilitiesOf (gAll0.object! allId)).isEmpty &&
    !gWild1.hasTransmute (gWild1.object! wildId) &&
    (gWild1.activatedAbilitiesOf (gWild1.object! wildId)).isEmpty &&
    selAbs.size == 1 &&
    selAbs[0]!.cost.manaCost == ManaCost.ofGenericAndColor 2 .black &&
    gSel0.transmuteCosts (gSel0.object! selId) == #[CostSpec.ofMana (ManaCost.ofGenericAndColor 2 .black)] &&
    gTsA.hasTransmute (gTsA.object! tsAId) &&
    !gTsB.hasTransmute (gTsB.object! tsBId) &&
    chAbs.size == 1 &&
    chAbs[0]!.cost.manaCost == ManaCost.ofGenericAndColor 2 .black &&
    gDepA.hasVigilance (gDepA.object! depAId) &&
    gDepB.hasVigilance (gDepB.object! depBId) &&
    gPred0.power predDr == 1 &&
    gPred0.power predBear == 2 &&
    gPred0.mayDeclareAsBlocker predDr &&
    !gPred0.mayDeclareAsBlocker predBear &&
    !gPred0.objectHasNoAbilities predDr &&
    morphOk
  -- (v) 3-player FFA (incl. CR 800.4a departed activator's Transmute ability exiled from stack)
  let g3p0 := skipTo miniThreePlayer .precombatMain 40
  let ap3 := g3p0.activePlayer
  let g3p1 := addToLibraryTop (addToHand (tmEveryColor (emptyLibrary g3p0 ap3) ap3 6) tmMuddleTheMixture ap3)
    tmCreatureMv2 ap3
  let mm3 := handCardNamed g3p1 ap3 "Muddle the Mixture"
  let g3pStack := tmActivateManaOnlyToStack g3p1 ap3 mm3.id (tmTransmuteIdx? g3p1 mm3).get!
  let g3pDone := tmPickSearchByName (tmPassToSearch g3pStack 10) ap3 "Bear Transmute Test"
  let g3pConcede := Idle.settle (mustApply g3pStack ap3 .concede) 20
  let threePlayerOk :=
    g3pStack.stack.size == 1 &&
    tmInHand g3pDone ap3 "Bear Transmute Test" &&
    !g3pConcede.over &&
    !g3pConcede.stillInGame ap3 &&
    g3pConcede.stack.isEmpty
  -- (vi) Two-Headed Giant (CR 810.5): per-head hand ownership, mana pool, & library isolation
  --      (teammate cannot activate your hand's Transmute, and your Transmute searches ONLY your
  --      own library, never your teammate's library)!
  let g2h0 := skipTo miniTwoHeadedGiant .precombatMain 40
  let p0 := g2h0.activePlayer
  let mate := (g2h0.livingPlayers.find? fun pl => pl.id != p0 && g2h0.areTeammates p0 pl.id).get!.id
  let g2h1 := addToLibraryTop (addToLibraryTop
    (addToHand (tmEveryColor (tmEveryColor (emptyLibrary (emptyLibrary g2h0 p0) mate) p0 6) mate 6)
      tmMuddleTheMixture p0)
    tmCreatureMv2 p0) tmInstantMv2 mate
  let p0Mm := handCardNamed g2h1 p0 "Muddle the Mixture"
  let p0MmIdx := (tmTransmuteIdx? g2h1 p0Mm).get!
  let g2hMatePrio := mustApply g2h1 p0 .pass
  let g2hSearch := tmPassToSearch (tmActivateManaOnlyToStack g2h1 p0 p0Mm.id p0MmIdx) 20
  let g2hDone := tmPickSearchByName g2hSearch p0 "Bear Transmute Test"
  let twoHgOk :=
    !(g2hMatePrio.activateAbility mate p0Mm.id p0MmIdx).isOk &&
    tmSearchCandidateNames g2hSearch == #["Bear Transmute Test"] &&
    tmInHand g2hDone p0 "Bear Transmute Test" &&
    !tmInHand g2hDone mate "Bear Transmute Test"
  -- (vii) `Game.replayEvents` determinism across full Transmute activation, search, reveal, & shuffle!
  let gRep0 := addToLibraryTop (addToLibraryTop
    (addToHand (tmEveryColor tmMain ⟨0⟩ 6) tmMuddleTheMixture ⟨0⟩)
    tmCreatureMv2 ⟨0⟩) tmInstantMv2 ⟨0⟩
  let repMm := handCardNamed gRep0 ⟨0⟩ "Muddle the Mixture"
  let gRepEnd := tmPickSearchByName
    (tmPassToSearch (tmActivateManaOnlyToStack gRep0 ⟨0⟩ repMm.id (tmTransmuteIdx? gRep0 repMm).get!) 10)
    ⟨0⟩ "Pulse Transmute Test"
  let replayed := Game.replayEvents gRepEnd.events
  let replayOk :=
    replayed == gRepEnd &&
    tmInHand replayed ⟨0⟩ "Pulse Transmute Test" &&
    tmInGraveyard replayed ⟨0⟩ "Muddle the Mixture"
  copyOk && textChangeOk && grantsOk && layer6RemAndPredOk && threePlayerOk && twoHgOk && replayOk

end Mtg.Engine.Tests
