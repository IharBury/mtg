import Mtg.Engine.Catalog
import Mtg.Engine.Catalog.FinalFantasy
import Mtg.Engine.Game
import Mtg.Engine.Tests.Common

/-!
# Transfigure (CR 702.71)

End-to-end parser, canonical `ToOracle` round-trip, and runtime gameplay tests
covering every aspect of CR 702.71 (`702.71a`):
- Parser, AST, `ParamKeywordTag.transfigure`, `ActivationMechanicTag.transfigure`,
  `KeywordAbility.transfigure`, `KeywordAbility.transfigureCosts`, `KeywordAbility.hasTransfigure`,
  `KeywordAbility.isCumulative`, `KeywordAbility.matchesTag`, `KeywordAbility.displayOrder`,
  `KeywordAbility.expand`, `ActivatedAbility.transfigureAbility`, `ActivatedAbility.isTransfigure`,
  `ActivatedAbility.isManaAbility = false`, `HasTextChange` (mana-symbol immunity vs.
  color-word and creature-type transformation inside non-mana costs), negative invalid parse
  guards, and `renderFullOracle` structural `BEq CardDef` round-trips across official Gatherer
  *Fleshwrither* (with reminder text), `Transfigure {0}`, `Transfigure {X}{B}`, hybrid/Phyrexian
  `Transfigure {B/G}{B/P}`, non-mana Transfigure costs (`Transfigure—Pay 2 life.`,
  `Transfigure—Discard a card.`, `Transfigure—{1}, Discard a card.`, `Transfigure—{T}.`,
  `Transfigure—Sacrifice a Goblin.`, `Transfigure—Mill two cards.`), dual distinct Transfigure
  costs, static/Equipment/Aura/Emblem/temporary/token/mechanic-label (`Max speed —`, `Solved —`,
  `∞ —`)/Backup grants, keyword-predicate (`with` / `without transfigure`), `loseKeywords`, and
  `cantHaveKeywords` Oracle forms
- CR 702.71a / 307.5 / 602 / 605.1a core gameplay: summoning sickness does NOT block Transfigure
  on entry turn (no `{T}` cost); activating pays `[cost]` and sacrifices this permanent immediately
  as a cost before priority passes (triggering dies/sacrifice watchers before resolution); stack
  priority window & *Stifle* countering the ability while keeping the permanent sacrificed;
  library search matches ONLY creature cards with the exact same mana value (incl. artifact
  creatures, enchantment creatures, `{X}` creature cards with `X = 0` off-stack per CR 202.3e,
  Adventure creature cards per CR 716.4, and front-face creature DFCs per CR 712.8a while excluding
  other mana values, noncreature cards, lands, and back-face-only creature DFCs); put directly onto
  the battlefield (NOT cast — no cast triggers, while ETB triggers and ETB replacements apply);
  library shuffle (CR 701.24e) including fail-to-find (CR 701.23b), no legal matches, and 0-card
  empty library; sorcery-speed timing (precombat & postcombat main phases with empty stack only);
  non-battlefield zone exclusion (hand/graveyard/exile); `Transfigure {0}`, `Transfigure {X}{B}`,
  and hybrid/Phyrexian costs
- LKI mana value (CR 608.2h / 202.3 / 700.7 / 707.2 / 708.2a / 712.6d / 713.5c): stolen permanent
  (owner's graveyard CR 400.3, controller's library & battlefield control), *Rest in Peace* exile
  replacement, Layer 1a copies (*Clone* & copy-of-2-MV-creature), token copies & 0-MV tokens,
  noncreature permanents (Artifact MV 3 & Land MV 0), face-down Morph permanent (masked MV 0),
  transformed DFC (front-face MV 3 vs. back-face copy MV 0), melded permanent (*Ragnarok, Divine
  Deliverance* MV 7 & CR 713.8 dual-card graveyard return vs. melded copy MV 0), `{X}`-cost
  permanent on battlefield (`X = 0`), and copying Transfigure on the stack (both copies use the
  sacrificed permanent's battlefield LKI mana value)
- Non-mana Transfigure costs, CR 118.3 fail-closed conflict guards (duplicate self-sacrifice,
  sacrifice + exile-self, sacrifice + return-self, unmodeled `{Q}`, conflicting hand discard, and
  `cantSacrificeObject`), CR 602.2 / 734.1 proposal reversal, *Opposition Agent*, *Pithing Needle*,
  Split Second, activated-ability cost reductions (*Training Grounds*), multiple distinct instances
  (CR 113.2c), and tapping self for mana at CR 601.2g before sacrificing self at CR 601.2h
- CR 613 Layers 1a, 3, and 6 & face-down masking (CR 708.2a / 708.8): Layer 3 text changes,
  Layer 6 grants (static, Equipment, Aura, Emblem, temporary, token, `Max speed —` incl. CR 702.178b
  non-battlefield guard, `Solved —`, `∞ —`, Backup, and `copyActivatedFrom` *Necrotic Ooze* using
  Ooze's own MV), Layer 6 removals (`loseAllAbilities`, selective `loseKeywords`), CR 613.7a
  timestamps, CR 101.2 `cantHaveKeywords`, CR 613.8 dependencies, `"with"`/`"without transfigure"`
  predicates, `"no abilities"` exclusion, and Morph face-down masking
- 3-player FFA multiplayer (incl. CR 800.4a controller departure), Two-Headed Giant per-head
  control, mana, & library isolation (CR 810.5), and `Game.replayEvents` determinism
-/

namespace Mtg.Engine.Tests

open Mtg.Engine
open Mtg.Engine.Catalog

private def tfMain : Game :=
  emptyLibrary (emptyLibrary (emptyHand (emptyHand (skipTo miniAfterDraw .precombatMain 40) ⟨0⟩) ⟨1⟩) ⟨0⟩) ⟨1⟩

private def tfEveryColor (g : Game) (p : PlayerId) (n : Nat) : Game :=
  [Color.white, .blue, .black, .red, .green].foldl (fun acc c => withMana acc p c n) g

private def tfRoundtripOk (c : CardDef) : Bool :=
  c.modellingError?.isNone &&
    match parseOracleCard c.renderFullOracle with
    | .ok c2 => c2 == c
    | .error _ => false

/-- Advance from `g` to a target `Step` during `p`'s turn with `p` holding priority. -/
private def tfAdvanceToStep (g : Game) (p : PlayerId) (targetStep : Step) : Game :=
  let rec go (g : Game) : Nat → Game
    | 0 => g
    | n + 1 =>
      if g.step == targetStep && g.activePlayer == p && g.priority == p && g.pending == .none then g
      else go (applyIdle g) n
  go g 80

/-- Advance from `g` to `p`'s next precombat main phase. -/
private def tfNextMainOf (g : Game) (p : PlayerId) : Game :=
  let rec go (g : Game) : Nat → Game
    | 0 => g
    | n + 1 =>
      let g' := applyIdle g
      if g'.step == .precombatMain && g'.activePlayer == p && g'.priority == p && g'.pending == .none then
        g'
      else go g' n
  go g 80

/-- Find the first Transfigure activated-ability index on `o` in `g`. -/
private def tfTransfigureIdx? (g : Game) (o : GameObject) : Option Nat :=
  (g.activatedAbilitiesOf o).findIdx? (·.isTransfigure)

/-- Place a permanent on the battlefield with summoning sickness explicitly configured. -/
private def tfAddPerm (g : Game) (c : CardDef) (ctrl : PlayerId) (sick : Bool := false) :
    Game × ObjectId :=
  let g1 := insertObject g c ctrl .battlefield (some ctrl) { summoningSick := sick }
  (g1, g1.battlefield.back!.id)

/-- Activate the `abIdx`-th ability of `oid` for `p`, paying its mana cost (if prompted),
returning the game state with Transfigure on the stack (before resolution). -/
private def tfActivateManaOnlyToStack (g : Game) (p : PlayerId) (oid : ObjectId) (abIdx : Nat) : Game :=
  let g1 := mustApply g p (.activate oid abIdx)
  match g1.pending with
  | .activateManaAbilities _ => mustApply g1 p .pay
  | _ => g1

/-- Extract candidate object IDs from a `Pending.resolutionChoice _ (.chooseObjects spec)`. -/
private def tfSearchCandidates (g : Game) : Array ObjectId :=
  match g.pending with
  | .resolutionChoice _ (.chooseObjects spec) => spec.candidates
  | _ => #[]

/-- Names of the candidate objects offered by the active library-search prompt. -/
private def tfSearchCandidateNames (g : Game) : Array String :=
  (tfSearchCandidates g).filterMap fun cid => (g.findObject? cid).map g.name

/-- Choose the first library-search candidate named `targetName` (or fail if absent) and settle. -/
private def tfPickSearchByName (g : Game) (p : PlayerId) (targetName : String) : Game :=
  match (tfSearchCandidates g).find? (fun cid => (g.findObject? cid).any (fun o => g.name o == targetName)) with
  | some cid => Idle.settle (mustApply g p (.choosePermanents #[cid])) 30
  | none => g

/-- Choose the first library-search candidate named `targetName` and resolve only any resulting
pending shuffle, leaving remaining stack items intact. -/
private def tfPickSearchStep (g : Game) (p : PlayerId) (targetName : String) : Game :=
  match (tfSearchCandidates g).find? (fun cid => (g.findObject? cid).any (fun o => g.name o == targetName)) with
  | some cid =>
    let g1 := mustApply g p (.choosePermanents #[cid])
    match g1.pending with
    | .resolveRandom _ => applyIdle g1
    | _ => g1
  | none => g

/-- Count `PlayerEvent.shuffled` events for `p` starting at index `sinceIdx`. -/
private def tfShuffleCountSince (g : Game) (p : PlayerId) (sinceIdx : Nat) : Nat :=
  (g.events.extract sinceIdx g.events.size).foldl (fun acc e =>
    match e.change with
    | .rules (.player (.shuffled q _)) => if q == p then acc + 1 else acc
    | _ => acc) 0

/-- True when a card named `name` is in `p`'s graveyard. -/
private def tfInGraveyard (g : Game) (p : PlayerId) (name : String) : Bool :=
  g.objects.any fun o => o.zone == .graveyard p && o.name == name

/-- True when a card named `name` is in exile. -/
private def tfInExile (g : Game) (name : String) : Bool :=
  g.objects.any fun o => o.zone == .exile && o.name == name

/-- Current life total of player `p`. -/
private def tfLife (g : Game) (p : PlayerId) : Int :=
  (g.player p).life

/-- Pass priority around the table until the stack is empty or a pending choice pauses resolution. -/
private def tfPassToSearch (g : Game) : Nat → Game
  | 0 => g
  | n + 1 =>
    if g.pending != .none || g.stack.isEmpty then g
    else tfPassToSearch (mustApply g g.priority .pass) n

/-- Local copy of *Opposition Agent* (official Gatherer text) for CR 701.23 search-control tests. -/
private def tfOppositionAgent : CardDef :=
  fromOracle [
    "Opposition Agent",
    "{2}{B}",
    "Creature — Human Rogue",
    "3/2",
    "Flash",
    "You control your opponents while they're searching their libraries.",
    "While an opponent is searching their library, they exile each card they find. You may play those cards for as long as they remain exiled, and you may spend mana as though it were mana of any color to cast them."
  ]

/-! ### Test Card Fixtures -/

/-- Official Gatherer Oracle text for *Fleshwrither* (Future Sight). -/
private def tfFleshwrither : CardDef :=
  fromOracle [
    "Fleshwrither", "{2}{B}{B}", "Creature — Horror", "3/3",
    "Transfigure {1}{B}{B} ({1}{B}{B}, Sacrifice this creature: Search your library for a creature card with the same mana value as this creature, put that card onto the battlefield, then shuffle. Transfigure only as a sorcery.)"
  ]

private def tfCost0 : CardDef :=
  fromOracle [
    "Free Transfigure Test", "{1}{B}", "Creature — Horror", "2/2",
    "Transfigure {0}"
  ]

private def tfCostXB : CardDef :=
  fromOracle [
    "Variable Transfigure Test", "{2}{B}", "Creature — Horror", "2/2",
    "Transfigure {X}{B}"
  ]

private def tfHybridPhyrexian : CardDef :=
  fromOracle [
    "Phyrexian Transfigure Test", "{1}{B}", "Creature — Horror", "2/2",
    "Transfigure {B/G}{B/P}"
  ]

private def tfDualDistinct : CardDef :=
  fromOracle [
    "Dual Transfigure Test", "{1}{B}", "Creature — Horror", "2/2",
    "Transfigure {1}{B}{B}",
    "Transfigure {2}{G}"
  ]

private def tfPayLife : CardDef :=
  fromOracle [
    "Blood Transfigure Test", "{1}{B}", "Creature — Horror", "2/2",
    "Transfigure—Pay 2 life."
  ]

private def tfDiscard : CardDef :=
  fromOracle [
    "Mind Transfigure Test", "{1}{B}", "Creature — Horror", "2/2",
    "Transfigure—Discard a card."
  ]

private def tfManaDiscard : CardDef :=
  fromOracle [
    "Mana Discard Transfigure Test", "{1}{B}", "Creature — Horror", "2/2",
    "Transfigure—{1}, Discard a card."
  ]

private def tfDiscardWhite : CardDef :=
  fromOracle [
    "White Discard Transfigure Test", "{1}{W}", "Creature — Horror", "2/2",
    "Transfigure—Discard a white card."
  ]

private def tfTapSelf : CardDef :=
  fromOracle [
    "Tap Transfigure Test", "{1}{B}", "Creature — Horror", "2/2",
    "Transfigure—{T}."
  ]

private def tfTapSelfHaste : CardDef :=
  fromOracle [
    "Haste Tap Transfigure Test", "{1}{R}", "Creature — Horror", "2/2",
    "Haste",
    "Transfigure—{T}."
  ]

private def tfSacGoblin : CardDef :=
  fromOracle [
    "Goblin Transfigure Test", "{1}{R}", "Creature — Goblin", "2/2",
    "Transfigure—Sacrifice a Goblin."
  ]

private def tfMillTwo : CardDef :=
  fromOracle [
    "Mill Transfigure Test", "{1}{U}", "Creature — Horror", "2/2",
    "Transfigure—Mill two cards."
  ]

private def tfDoubleSacSelf : CardDef :=
  fromOracle [
    "Double Sac Transfigure Test", "{1}{B}", "Creature — Horror", "2/2",
    "Transfigure—Sacrifice this permanent."
  ]

private def tfExileSelf : CardDef :=
  fromOracle [
    "Exile Self Transfigure Test", "{1}{B}", "Creature — Horror", "2/2",
    "Transfigure—Exile this permanent."
  ]

private def tfReturnSelf : CardDef :=
  fromOracle [
    "Bounce Self Transfigure Test", "{1}{U}", "Creature — Horror", "2/2",
    "Transfigure—Return this permanent to its owner's hand."
  ]

private def tfUntapQ : CardDef :=
  fromOracle [
    "Untap Cost Transfigure Test", "{1}{B}", "Creature — Horror", "2/2",
    "Transfigure—{Q}."
  ]

private def tfDiscardSelfConflict : CardDef :=
  fromOracle [
    "Discard Self Transfigure Test", "{1}{B}", "Creature — Horror", "2/2",
    "Transfigure—Discard this card."
  ]

-- Library search target cards across mana values and card types
private def tfCreatureMv0 : CardDef :=
  fromOracle ["Ornithopter Transfigure Test", "{0}", "Artifact Creature — Thopter", "0/2", "Flying"]

private def tfCreatureMv2 : CardDef :=
  fromOracle ["Bear Transfigure Test", "{1}{G}", "Creature — Bear", "2/2"]

private def tfCreatureMv3 : CardDef :=
  fromOracle ["Courser Transfigure Test", "{2}{G}", "Creature — Centaur", "3/3"]

private def tfCreatureMv4A : CardDef :=
  fromOracle ["Goliath Transfigure Test", "{2}{G}{G}", "Creature — Beast", "4/4"]

private def tfCreatureMv4B : CardDef :=
  fromOracle [
    "Etb Beast Transfigure Test", "{3}{G}", "Creature — Beast", "3/3",
    "When this creature enters, you gain 3 life."
  ]

private def tfCreatureMv4Tapped : CardDef :=
  fromOracle [
    "Tapped Beast Transfigure Test", "{3}{B}", "Creature — Beast", "4/4",
    "This creature enters tapped."
  ]

private def tfArtifactCreatureMv4 : CardDef :=
  fromOracle ["Golem Transfigure Test", "{4}", "Artifact Creature — Golem", "3/4"]

private def tfEnchantmentCreatureMv4 : CardDef :=
  fromOracle ["Nymph Transfigure Test", "{2}{W}{W}", "Enchantment Creature — Nymph", "3/3"]

private def tfXCreatureMv4 : CardDef :=
  fromOracle ["Hydra Transfigure Test", "{X}{2}{G}{G}", "Creature — Hydra", "1/1"]

private def tfXCreatureMv2 : CardDef :=
  fromOracle [
    "X-Bear Transfigure Test", "{X}{G}{G}", "Creature — Hydra", "2/2",
    "Transfigure {1}"
  ]

private def tfAdventureCreatureMv4 : CardDef :=
  fromOracle [
    "Questing Giant Transfigure Test", "{3}{R}", "Creature — Giant", "4/3",
    "//ADV//",
    "Small Spark Transfigure Test", "{R}", "Instant — Adventure",
    "You gain 1 life."
  ]

private def tfDfcFrontCreatureMv4 : CardDef :=
  fromOracle [
    "Front Horror Transfigure Test", "{2}{B}{B}", "Creature — Horror", "3/3",
    "//",
    "Back Relic Transfigure Test", "Artifact",
    "Color indicator: Black"
  ]

private def tfDfcFrontNoncreatureBackCreature : CardDef :=
  fromOracle [
    "Front Relic Transfigure Test", "{2}{B}{B}", "Artifact",
    "//",
    "Back Horror Transfigure Test", "Creature — Horror", "4/4",
    "Color indicator: Black"
  ]

private def tfDfcFrontMv3BackTransfigure : CardDef :=
  fromOracle [
    "Mortal Vessel Transfigure Test", "{2}{B}", "Creature — Human", "2/2",
    "//",
    "Awakened Vessel Transfigure Test", "Creature — Horror", "4/4",
    "Color indicator: Black",
    "Transfigure {1}"
  ]

private def tfCreatureMv5 : CardDef :=
  fromOracle ["Giant Transfigure Test", "{4}{G}", "Creature — Giant", "5/5"]

private def tfCreatureMv7 : CardDef :=
  fromOracle ["Titan Transfigure Test", "{5}{G}{G}", "Creature — Giant", "7/7"]

private def tfSorceryMv4 : CardDef :=
  fromOracle ["Sorcery Mv4 Transfigure Test", "{3}{B}", "Sorcery", "You gain 1 life."]

private def tfArtifactMv4 : CardDef :=
  fromOracle ["Relic Mv4 Transfigure Test", "{4}", "Artifact"]

private def tfNoncreatureArtifactMv3 : CardDef :=
  fromOracle ["Relic Mv3 Transfigure Test", "{3}", "Artifact", "Transfigure {1}"]

private def tfLandWithTransfigure : CardDef :=
  fromOracle ["Shifting Grounds Transfigure Test", "Land", "Transfigure {1}"]

private def tfVanillaGoblin : CardDef :=
  fromOracle ["Goblin Grunt Transfigure Test", "{R}", "Creature — Goblin", "1/1"]

private def tfVanillaElf : CardDef :=
  fromOracle ["Elf Scout Transfigure Test", "{G}", "Creature — Elf", "1/1"]

private def tfWhiteCard : CardDef :=
  fromOracle ["White Squire Transfigure Test", "{W}", "Creature — Human", "1/1"]

private def tfBlueCard : CardDef :=
  fromOracle ["Blue Squire Transfigure Test", "{U}", "Creature — Human", "1/1"]

-- Watchers, disruptors, and Layer 6 fixtures
private def tfCastCreatureWatcher : CardDef :=
  fromOracle [
    "Cast Watcher Transfigure Test", "{1}{G}", "Enchantment",
    "Whenever you cast a creature spell, you gain 2 life."
  ]

private def tfDiesSacWatcher : CardDef :=
  fromOracle [
    "Sac Dies Watcher Transfigure Test", "{1}{B}", "Enchantment",
    "Whenever a creature you control dies, you gain 1 life."
  ]

private def tfStifle : CardDef :=
  fromOracle [
    "Stifle Transfigure Test", "{U}", "Instant",
    "Counter target activated or triggered ability."
  ]

private def tfSplitSecondSpell : CardDef :=
  fromOracle [
    "Sudden Pause Transfigure Test", "{U}", "Instant",
    "Split second",
    "You gain 1 life."
  ]

private def tfCopyAbilityEngine : CardDef :=
  fromOracle [
    "Copy Engine Transfigure Test", "{2}", "Artifact",
    "{1}, {T}: Copy target activated or triggered ability you control from a creature source. You may choose new targets for the copy."
  ]

private def tfRestInPeace : CardDef :=
  fromOracle [
    "Rest in Peace Transfigure Test", "{1}{W}", "Enchantment",
    "If a card or token would be put into a graveyard from anywhere, exile it instead."
  ]

private def tfCantSacCreatures : CardDef :=
  fromOracle [
    "Sanctuary Seal Transfigure Test", "{2}{W}", "Enchantment",
    "You can't sacrifice creatures."
  ]

private def tfPithingNeedle : CardDef :=
  fromOracle [
    "Pithing Needle Transfigure Test", "{1}", "Artifact",
    "As Pithing Needle Transfigure Test enters, choose a nonland card name.",
    "Activated abilities of sources with the chosen name can't be activated unless they're mana abilities."
  ]

private def tfTrainingGrounds : CardDef :=
  fromOracle [
    "Training Grounds Transfigure Test", "{U}", "Enchantment",
    "Activated abilities of creatures you control cost {2} less to activate. This effect can't reduce the mana in that cost to less than one mana."
  ]

private def tfManaGrantEnchant : CardDef :=
  fromOracle [
    "Cryptolith Transfigure Test", "{1}{G}", "Enchantment",
    "Creatures you control have \"{T}: Add {B}.\""
  ]

private def tfStaticGrant : CardDef :=
  fromOracle [
    "Transfigure Banner Test", "{2}{B}", "Enchantment",
    "Creatures you control have transfigure {1}{B}{B}."
  ]

private def tfStaticGrantCheap : CardDef :=
  fromOracle [
    "Cheap Transfigure Banner Test", "{1}{B}", "Enchantment",
    "Creatures you control have transfigure {1}."
  ]

private def tfStaticNonManaGrant : CardDef :=
  fromOracle [
    "Blood Banner Transfigure Test", "{2}{B}", "Enchantment",
    "Creatures you control have \"Transfigure—Pay 2 life.\""
  ]

private def tfEquipGrant : CardDef :=
  fromOracle [
    "Transfigure Blade Test", "{2}", "Artifact — Equipment",
    "Equipped creature has transfigure {1}{B}.",
    "Equip {1}"
  ]

private def tfAuraGrant : CardDef :=
  fromOracle [
    "Transfigure Blessing Test", "{1}{B}", "Enchantment — Aura",
    "Enchant creature",
    "Enchanted creature has transfigure {1}."
  ]

private def tfTempGrantSpell : CardDef :=
  fromOracle [
    "Instant Transfigure Test", "{B}", "Instant",
    "Target creature gains transfigure {1} until end of turn."
  ]

private def tfTempNonManaGrantSpell : CardDef :=
  fromOracle [
    "Temp Discard Transfigure Test", "{U}", "Instant",
    "Target creature gains \"Transfigure—{1}, Discard a card.\" until end of turn."
  ]

private def tfTokenCreator : CardDef :=
  fromOracle [
    "Transfigure Summoner Test", "{2}{B}", "Sorcery",
    "Create a 2/2 black Horror creature token with transfigure {1}."
  ]

private def tfMaxSpeedCreature : CardDef :=
  fromOracle [
    "Speed Transfigure Test", "{2}{B}", "Creature — Human Pilot", "2/2",
    "Max speed — Transfigure {1}"
  ]

private def tfSolvedCase : CardDef :=
  fromOracle [
    "Case of the Flesh Transfigure Test", "{1}{B}", "Enchantment — Case",
    "To solve — You control a creature.",
    "Solved — Creatures you control have transfigure {1}."
  ]

private def tfInfinityCreature : CardDef :=
  fromOracle [
    "Harnessed Transfigure Test", "{2}{B}", "Creature — Horror", "2/2",
    "∞ — Transfigure {1}"
  ]

private def tfBackupCreature : CardDef :=
  fromOracle [
    "Transfigure Mentor Test", "{2}{B}", "Creature — Horror", "1/1",
    "Backup 1",
    "Transfigure {1}"
  ]

private def tfMorphTransfigure : CardDef :=
  fromOracle [
    "Masked Transfigure Test", "{4}{B}", "Creature — Horror", "3/3",
    "Transfigure {1}",
    "Morph {1}"
  ]

private def tfNecroticOozeMv3 : CardDef :=
  fromOracle [
    "Ooze Mv3 Transfigure Test", "{1}{B}{B}", "Creature — Ooze", "3/3",
    "This creature has all activated abilities of all creature cards in your graveyard."
  ]

private def tfClone : CardDef :=
  fromOracle [
    "Clone Transfigure Test", "{3}{U}", "Creature — Shapeshifter", "0/0",
    "You may have this creature enter as a copy of any creature on the battlefield."
  ]

private def tfStaticLoseTransfigure1BB : CardDef :=
  fromOracle [
    "Dampen Transfigure Test", "{1}{U}", "Enchantment",
    "Creatures lose transfigure {1}{B}{B}."
  ]

private def tfLoseTransfigureSpell : CardDef :=
  fromOracle [
    "Strip Transfigure Test", "{U}", "Instant",
    "Target creature loses transfigure {1}{B}{B} until end of turn."
  ]

private def tfStaticLoseAll : CardDef :=
  fromOracle [
    "Humility Field Transfigure Test", "{3}{W}", "Enchantment",
    "Creatures lose all abilities."
  ]

private def tfCantHaveTransfigure1BB : CardDef :=
  fromOracle [
    "Forbid Transfigure Test", "{1}{W}", "Enchantment",
    "Creatures your opponents control can't have transfigure {1}{B}{B}."
  ]

private def tfPredDepVigilance : CardDef :=
  fromOracle [
    "Transfigure Vigilance Test", "{2}{W}", "Enchantment",
    "Creatures you control with transfigure have vigilance."
  ]

private def tfPredBuff : CardDef :=
  fromOracle [
    "Transfigure Anthem Test", "{2}{B}", "Enchantment",
    "Creatures with transfigure get +1/+1."
  ]

private def tfWithoutCantBlock : CardDef :=
  fromOracle [
    "Transfigure Gate Test", "{2}{W}", "Enchantment",
    "Creatures without transfigure can't block."
  ]

private def tfPetroglyphs : CardDef :=
  fromOracle [
    "Petroglyphs Transfigure Test", "{2}{G}{G}", "Enchantment",
    "Creatures with no abilities get +2/+2."
  ]

/-! ### 1. AST, Parser, `ToOracle` Round-Trip, & `HasTextChange` -/

#guard
  let mc1BB : ManaCost := { symbols := #[.generic 1, .colored .black, .colored .black] }
  let kw1BB : KeywordAbility := Keyword.transfigure (CostSpec.ofMana mc1BB)
  let exp1BB := KeywordAbility.expand kw1BB
  let ab1BB := ActivatedAbility.transfigureAbility (CostSpec.ofMana mc1BB)
  -- AST, expansion, tags, displayOrder, and CR 122.1b non-counter checks
  ParamKeywordTag.ofOracle? "transfigure" == some .transfigure &&
  ParamKeywordTag.transfigure.oracleName == "transfigure" &&
  kw1BB.matchesTag (.param .transfigure) &&
  !kw1BB.isCumulative &&
  kw1BB.displayOrder == 161 &&
  KeywordAbility.hasTransfigure #[kw1BB] &&
  KeywordAbility.transfigureCosts #[kw1BB] == #[CostSpec.ofMana mc1BB] &&
  exp1BB.activatedAbilities == #[ab1BB] &&
  exp1BB.triggeredAbilities.isEmpty &&
  exp1BB.staticAbilities.isEmpty &&
  exp1BB.specialActions.isEmpty &&
  exp1BB.additionalCosts.isEmpty &&
  exp1BB.alternativeCosts.isEmpty &&
  exp1BB.spellInstructions.isEmpty &&
  ab1BB.isTransfigure &&
  ab1BB.isSorcerySpeed &&
  ab1BB.activeZones == #[.battlefield] &&
  !ab1BB.isManaAbility &&
  !ab1BB.isModal &&
  ab1BB.cost.sacrificeSource &&
  -- Layer 3 `HasTextChange`: mana symbols immune; color words & subtypes inside non-mana costs change
  HasTextChange.applyTextChanges #[.replaceColorWord .black .green] kw1BB == kw1BB &&
  HasTextChange.applyTextChanges #[.replaceCreatureType .goblin .elf] kw1BB == kw1BB &&
  (match tfDiscardWhite.keywords[0]? with
   | some kwW =>
     let changed := HasTextChange.applyTextChanges #[.replaceColorWord .white .blue] kwW
     changed != kwW &&
     KeywordAbility.toOracleStr { capitalize := true } changed == "Transfigure—Discard a blue card."
   | none => false) &&
  (match tfSacGoblin.keywords[0]? with
   | some kwG =>
     let changed := HasTextChange.applyTextChanges #[.replaceCreatureType .goblin .elf] kwG
     changed != kwG &&
     KeywordAbility.toOracleStr { capitalize := true } changed == "Transfigure—Sacrifice an Elf."
   | none => false) &&
  -- Negative invalid parse guards
  Parser.parseKeywordAbility "Transfigure" == none &&
  Parser.parseKeywordAbility "Transfigure 2" == none &&
  Parser.parseKeywordAbility "Transfigure banana" == none &&
  Parser.parseKeywordAbility "Transfigure—" == none &&
  -- Structural `BEq CardDef` round-trips across all Transfigure forms
  [tfFleshwrither, tfCost0, tfCostXB, tfHybridPhyrexian, tfDualDistinct,
   tfPayLife, tfDiscard, tfManaDiscard, tfDiscardWhite, tfTapSelf, tfTapSelfHaste,
   tfSacGoblin, tfMillTwo, tfDoubleSacSelf, tfExileSelf, tfReturnSelf, tfUntapQ,
   tfDiscardSelfConflict, tfNoncreatureArtifactMv3, tfLandWithTransfigure,
   tfStaticGrant, tfStaticNonManaGrant, tfEquipGrant, tfAuraGrant,
   tfTempGrantSpell, tfTempNonManaGrantSpell, tfTokenCreator,
   tfMaxSpeedCreature, tfSolvedCase, tfInfinityCreature, tfBackupCreature,
   tfMorphTransfigure, tfNecroticOozeMv3, tfStaticLoseTransfigure1BB,
   tfLoseTransfigureSpell, tfCantHaveTransfigure1BB, tfPredDepVigilance,
   tfPredBuff, tfWithoutCantBlock].all tfRoundtripOk &&
  tfFleshwrither.renderFullOracle.contains "Transfigure {1}{B}{B}" &&
  tfPayLife.renderFullOracle.contains "Transfigure—Pay 2 life." &&
  tfStaticNonManaGrant.renderFullOracle.contains "Creatures you control have \"Transfigure—Pay 2 life.\"" &&
  tfTempNonManaGrantSpell.renderFullOracle.contains "Target creature gains \"Transfigure—{1}, Discard a card.\" until end of turn." &&
  tfLoseTransfigureSpell.renderFullOracle.contains "Target creature loses transfigure {1}{B}{B} until end of turn." &&
  tfCantHaveTransfigure1BB.renderFullOracle.contains "Creatures your opponents control can't have transfigure {1}{B}{B}."

/-! ### 2. Core CR 702.71a Gameplay: Sacrifice Cost, Summoning Sickness Independence, Exact-MV Creature Search, Put vs. Cast, Fail-to-Find, Shuffle, Timing, & `{0}`/`{X}`/Hybrid/Phyrexian -/

#guard
  -- (i) Summoning sickness does NOT block Transfigure (no `{T}` cost!); immediate sacrifice as a cost
  -- fires dies trigger before priority passes; stack priority window allows *Stifle*!
  let g0 :=
    addToLibraryTop
      (addToLibraryTop
        (addToLibraryTop
          (addToLibraryTop
            (addToLibraryTop
              (addToLibraryTop
                (addToLibraryTop
                  (addToLibraryTop
                    (addToLibraryTop
                      (addToLibraryTop
                        (addPermanent (addPermanent (tfEveryColor tfMain ⟨0⟩ 6)
                          tfCastCreatureWatcher ⟨0⟩ ⟨0⟩) tfDiesSacWatcher ⟨0⟩ ⟨0⟩)
                        tfCreatureMv3 ⟨0⟩)
                      tfCreatureMv5 ⟨0⟩)
                    tfSorceryMv4 ⟨0⟩)
                  tfArtifactMv4 ⟨0⟩)
                forest ⟨0⟩)
              tfDfcFrontNoncreatureBackCreature ⟨0⟩)
            tfCreatureMv4A ⟨0⟩)
          tfArtifactCreatureMv4 ⟨0⟩)
        tfEnchantmentCreatureMv4 ⟨0⟩)
      tfXCreatureMv4 ⟨0⟩
  let g0 := addToLibraryTop (addToLibraryTop g0 tfAdventureCreatureMv4 ⟨0⟩) tfDfcFrontCreatureMv4 ⟨0⟩
  let (g1, fwId) := tfAddPerm g0 tfFleshwrither ⟨0⟩ (sick := true)
  let fwIdx := (tfTransfigureIdx? g1 (g1.object! fwId)).get!
  let gStack := tfActivateManaOnlyToStack g1 ⟨0⟩ fwId fwIdx
  -- Immediate sacrifice paid before resolution: Fleshwrither is in graveyard, dies trigger queued on stack!
  let costPaidBeforeResolutionOk :=
    !onBattlefield gStack "Fleshwrither" &&
    tfInGraveyard gStack ⟨0⟩ "Fleshwrither" &&
    gStack.stack.size == 2 -- Transfigure + dies watcher trigger
  -- Stifle counters Transfigure: Fleshwrither stays sacrificed, no search happens!
  let (gClean0, fwCleanId) := tfAddPerm (addToLibraryTop (tfEveryColor (tfEveryColor tfMain ⟨0⟩ 6) ⟨1⟩ 4)
    tfCreatureMv4A ⟨0⟩) tfFleshwrither ⟨0⟩ (sick := true)
  let cleanIdx := (tfTransfigureIdx? gClean0 (gClean0.object! fwCleanId)).get!
  let gCleanStack := tfActivateManaOnlyToStack gClean0 ⟨0⟩ fwCleanId cleanIdx
  let gStifle0 := mustApply (addToHand gCleanStack tfStifle ⟨1⟩) ⟨0⟩ .pass
  let stifleId := (handCardNamed gStifle0 ⟨1⟩ "Stifle Transfigure Test").id
  let abStackId := gStifle0.stack.back!.objectId
  let shufBeforeStifle := gStifle0.events.size
  let gStifleDone := Idle.settle (mustApply (proposeTargeted gStifle0 ⟨1⟩ stifleId (.card abStackId)) ⟨1⟩ .pay) 20
  let stifleOk :=
    !onBattlefield gStifleDone "Fleshwrither" &&
    tfInGraveyard gStifleDone ⟨0⟩ "Fleshwrither" &&
    !onBattlefield gStifleDone "Goliath Transfigure Test" &&
    tfShuffleCountSince gStifleDone ⟨0⟩ shufBeforeStifle == 0
  -- Resolve stack in gStack: dies trigger resolves (+1 life -> 21), then Transfigure pauses on library search!
  let gSearch := passBoth (passBoth gStack)
  let candNames := tfSearchCandidateNames gSearch
  let exactMvCreatureFilterOk :=
    candNames.size == 6 &&
    candNames.contains "Goliath Transfigure Test" &&
    candNames.contains "Golem Transfigure Test" &&
    candNames.contains "Nymph Transfigure Test" &&
    candNames.contains "Hydra Transfigure Test" &&
    candNames.contains "Questing Giant Transfigure Test" &&
    candNames.contains "Front Horror Transfigure Test" &&
    !candNames.contains "Courser Transfigure Test" &&
    !candNames.contains "Giant Transfigure Test" &&
    !candNames.contains "Sorcery Mv4 Transfigure Test" &&
    !candNames.contains "Relic Mv4 Transfigure Test" &&
    !candNames.contains "Forest" &&
    !candNames.contains "Front Relic Transfigure Test"
  -- Pick Goliath: enters battlefield directly (NOT cast -> Cast Watcher does NOT trigger; life stays 21) & shuffles!
  let evBeforePick := gSearch.events.size
  let gPicked := tfPickSearchByName gSearch ⟨0⟩ "Goliath Transfigure Test"
  let putNotCastAndShuffledOk :=
    onBattlefield gPicked "Goliath Transfigure Test" &&
    gPicked.controlledBy (namedPermanent gPicked "Goliath Transfigure Test") ⟨0⟩ &&
    tfLife gPicked ⟨0⟩ == 21 && -- only +1 from dies watcher; +0 from cast watcher!
    tfShuffleCountSince gPicked ⟨0⟩ evBeforePick == 1
  -- Fail-to-find (CR 701.23b): decline/choose empty -> no creature enters, library STILL shuffles!
  let gDeclined := Idle.settle (mustApply gSearch ⟨0⟩ (.choosePermanents #[])) 20
  let failToFindOk :=
    !onBattlefield gDeclined "Goliath Transfigure Test" &&
    tfShuffleCountSince gDeclined ⟨0⟩ evBeforePick == 1
  -- (ii) ETB triggers & ETB replacements apply on creatures put onto the battlefield by Transfigure!
  let (gEtb0, fwEtbId) := tfAddPerm
    (addToLibraryTop (addToLibraryTop (tfEveryColor tfMain ⟨0⟩ 6) tfCreatureMv4B ⟨0⟩) tfCreatureMv4Tapped ⟨0⟩)
    tfFleshwrither ⟨0⟩ (sick := false)
  let fwEtbIdx := (tfTransfigureIdx? gEtb0 (gEtb0.object! fwEtbId)).get!
  let gEtbSearch := passBoth (tfActivateManaOnlyToStack gEtb0 ⟨0⟩ fwEtbId fwEtbIdx)
  let gEtbTrig := tfPickSearchByName gEtbSearch ⟨0⟩ "Etb Beast Transfigure Test"
  let gEtbTap := tfPickSearchByName gEtbSearch ⟨0⟩ "Tapped Beast Transfigure Test"
  let etbEffectsOk :=
    onBattlefield gEtbTrig "Etb Beast Transfigure Test" &&
    tfLife gEtbTrig ⟨0⟩ == 23 &&
    onBattlefield gEtbTap "Tapped Beast Transfigure Test" &&
    (namedPermanent gEtbTap "Tapped Beast Transfigure Test").status.tapped
  -- (iii) No matching creature in library & 0-card empty library STILL shuffle (CR 701.24e)!
  let (gNoMatch0, nmId) := tfAddPerm (addToLibraryTop (tfEveryColor tfMain ⟨0⟩ 6) tfCreatureMv3 ⟨0⟩)
    tfFleshwrither ⟨0⟩ (sick := false)
  let nmIdx := (tfTransfigureIdx? gNoMatch0 (gNoMatch0.object! nmId)).get!
  let nmEv := gNoMatch0.events.size
  let gNoMatchDone := Idle.settle (tfActivateManaOnlyToStack gNoMatch0 ⟨0⟩ nmId nmIdx) 20
  let (gEmptyLib0, elId) := tfAddPerm (tfEveryColor tfMain ⟨0⟩ 6) tfFleshwrither ⟨0⟩ (sick := false)
  let elIdx := (tfTransfigureIdx? gEmptyLib0 (gEmptyLib0.object! elId)).get!
  let elEv := gEmptyLib0.events.size
  let gEmptyLibDone := Idle.settle (tfActivateManaOnlyToStack gEmptyLib0 ⟨0⟩ elId elIdx) 20
  let noMatchAndEmptyOk :=
    !onBattlefield gNoMatchDone "Courser Transfigure Test" &&
    tfShuffleCountSince gNoMatchDone ⟨0⟩ nmEv == 1 &&
    !onBattlefield gEmptyLibDone "Fleshwrither" &&
    tfShuffleCountSince gEmptyLibDone ⟨0⟩ elEv == 1
  -- (iv) Sorcery-speed timing (CR 307.5) & non-battlefield zone exclusion (CR 702.71a / 113.6)
  let (gTime0, tId) := tfAddPerm (addToLibraryTop (tfEveryColor tfMain ⟨0⟩ 6) tfCreatureMv4A ⟨0⟩)
    tfFleshwrither ⟨0⟩ (sick := false)
  let tIdx := (tfTransfigureIdx? gTime0 (gTime0.object! tId)).get!
  let gCombat := tfEveryColor (tfAdvanceToStep gTime0 ⟨0⟩ .beginningOfCombat) ⟨0⟩ 6
  let gPostMain := tfEveryColor (tfAdvanceToStep gTime0 ⟨0⟩ .postcombatMain) ⟨0⟩ 6
  let gEnd := tfEveryColor (tfAdvanceToStep gTime0 ⟨0⟩ .end) ⟨0⟩ 6
  let gOppTurn := tfNextMainOf (addToLibraryTop gTime0 forest ⟨1⟩) ⟨1⟩
  let gOppTurnP0 := tfEveryColor (mustApply gOppTurn ⟨1⟩ .pass) ⟨0⟩ 6
  let gNonEmptyStack := mustApply (addToHand (tfEveryColor gTime0 ⟨0⟩ 6) tfTempGrantSpell ⟨0⟩) ⟨0⟩
    (.cast (handCardNamed (addToHand (tfEveryColor gTime0 ⟨0⟩ 6) tfTempGrantSpell ⟨0⟩) ⟨0⟩ "Instant Transfigure Test").id)
  let gNonEmptyPaid := mustApply (mustApply gNonEmptyStack ⟨0⟩ (.target (.permanent tId))) ⟨0⟩ .pay
  let gPostRes := tfPickSearchByName (passBoth (tfActivateManaOnlyToStack gPostMain ⟨0⟩ tId tIdx)) ⟨0⟩ "Goliath Transfigure Test"
  let gHandCard := addToHand (tfEveryColor tfMain ⟨0⟩ 6) tfFleshwrither ⟨0⟩
  let handFw := handCardNamed gHandCard ⟨0⟩ "Fleshwrither"
  let gGyCard := addToGraveyard (tfEveryColor tfMain ⟨0⟩ 6) tfFleshwrither ⟨0⟩
  let gyFw := namedGraveyardCard gGyCard ⟨0⟩ "Fleshwrither"
  let (gExCard, exFw) := (tfEveryColor tfMain ⟨0⟩ 6).allocObject tfFleshwrither ⟨0⟩ .exile
  let timingAndZoneOk :=
    !(gCombat.activateAbility ⟨0⟩ tId tIdx).isOk &&
    !(gEnd.activateAbility ⟨0⟩ tId tIdx).isOk &&
    !(gOppTurnP0.activateAbility ⟨0⟩ tId tIdx).isOk &&
    !(gNonEmptyPaid.activateAbility ⟨0⟩ tId tIdx).isOk &&
    onBattlefield gPostRes "Goliath Transfigure Test" &&
    !(gHandCard.activateAbility ⟨0⟩ handFw.id 0).isOk &&
    !(gGyCard.activateAbility ⟨0⟩ gyFw.id 0).isOk &&
    !(gExCard.activateAbility ⟨0⟩ exFw.id 0).isOk
  -- (v) `Transfigure {0}`, `Transfigure {X}{B}` (searches by permanent's MV 3, NOT chosen X = 2!),
  -- and hybrid/Phyrexian `Transfigure {B/G}{B/P}` (paid with green + 2 life)
  let (gZ0, zId) := tfAddPerm (addToLibraryTop tfMain tfCreatureMv2 ⟨0⟩) tfCost0 ⟨0⟩ (sick := true)
  let zIdx := (tfTransfigureIdx? gZ0 (gZ0.object! zId)).get!
  let gZRes := tfPickSearchByName (passBoth (tfActivateManaOnlyToStack gZ0 ⟨0⟩ zId zIdx)) ⟨0⟩ "Bear Transfigure Test"
  let (gX0, xId) := tfAddPerm
    (addToLibraryTop (addToLibraryTop (tfEveryColor tfMain ⟨0⟩ 6) tfCreatureMv2 ⟨0⟩) tfCreatureMv3 ⟨0⟩)
    tfCostXB ⟨0⟩ (sick := false)
  let xIdx := (tfTransfigureIdx? gX0 (gX0.object! xId)).get!
  let gX1 := mustApply gX0 ⟨0⟩ (.activate xId xIdx)
  let gX2 := mustApply gX1 ⟨0⟩ (.chooseX 2)
  let gX3 := mustApply gX2 ⟨0⟩ .pay
  let gXSearch := passBoth gX3
  let xCands := tfSearchCandidateNames gXSearch
  let gXRes := tfPickSearchByName gXSearch ⟨0⟩ "Courser Transfigure Test"
  let (gHy0, hyId) := tfAddPerm
    (addToLibraryTop (withGreenMana tfMain ⟨0⟩ 1) tfCreatureMv2 ⟨0⟩)
    tfHybridPhyrexian ⟨0⟩ (sick := false)
  let hyIdx := (tfTransfigureIdx? gHy0 (gHy0.object! hyId)).get!
  let gHy1 := mustApply gHy0 ⟨0⟩ (.activate hyId hyIdx)
  let gHy2 :=
    match gHy1.pending with
    | .resolutionChoice p (.chooseBool ..) => mustApply gHy1 p .accept -- pay 2 life for {B/P}
    | _ => gHy1
  let gHy3 :=
    match gHy2.pending with
    | .activateManaAbilities _ => mustApply gHy2 ⟨0⟩ .pay
    | _ => gHy2
  let gHyRes := tfPickSearchByName (passBoth gHy3) ⟨0⟩ "Bear Transfigure Test"
  let costVariantsOk :=
    onBattlefield gZRes "Bear Transfigure Test" &&
    xCands == #["Courser Transfigure Test"] &&
    onBattlefield gXRes "Courser Transfigure Test" &&
    onBattlefield gHyRes "Bear Transfigure Test" &&
    tfLife gHyRes ⟨0⟩ == 18
  costPaidBeforeResolutionOk && stifleOk && exactMvCreatureFilterOk &&
    putNotCastAndShuffledOk && failToFindOk && etbEffectsOk &&
    noMatchAndEmptyOk && timingAndZoneOk && costVariantsOk

/-! ### 3. LKI Mana Value Edge Cases (CR 608.2h / 202.3 / 400.3 / 700.7 / 707.2 / 708.2a / 712.6d / 713.5c) -/

#guard
  -- (i) Stolen Fleshwrither: owner is P0, controller is P1 -> goes to P0's graveyard (CR 400.3),
  -- P1 searches P1's library and puts the MV-4 creature onto the battlefield under P1's control!
  let gStBase := tfNextMainOf (addToLibraryTop tfMain forest ⟨1⟩) ⟨1⟩
  let gSt0 := addToLibraryTop (addToLibraryTop gStBase tfCreatureMv4A ⟨0⟩) tfCreatureMv4B ⟨1⟩
  let gSt1 := tfEveryColor (insertObject gSt0 tfFleshwrither ⟨0⟩ .battlefield (some ⟨1⟩)) ⟨1⟩ 6
  let stolenId := gSt1.battlefield.back!.id
  let stolenIdx := (tfTransfigureIdx? gSt1 (gSt1.object! stolenId)).get!
  let gStSearch := passBoth (tfActivateManaOnlyToStack gSt1 ⟨1⟩ stolenId stolenIdx)
  let gStRes := tfPickSearchByName gStSearch ⟨1⟩ "Etb Beast Transfigure Test"
  let stolenOk :=
    tfInGraveyard gStRes ⟨0⟩ "Fleshwrither" &&
    !tfInGraveyard gStRes ⟨1⟩ "Fleshwrither" &&
    onBattlefield gStRes "Etb Beast Transfigure Test" &&
    gStRes.controlledBy (namedPermanent gStRes "Etb Beast Transfigure Test") ⟨1⟩ &&
    !onBattlefield gStRes "Goliath Transfigure Test"
  -- (ii) *Rest in Peace*: sacrificed Fleshwrither is exiled instead of going to graveyard;
  -- Transfigure STILL resolves using battlefield LKI MV = 4!
  let (gRip0, ripFwId) := tfAddPerm
    (addPermanent (addToLibraryTop (tfEveryColor tfMain ⟨0⟩ 6) tfCreatureMv4A ⟨0⟩) tfRestInPeace ⟨0⟩ ⟨0⟩)
    tfFleshwrither ⟨0⟩ (sick := false)
  let ripIdx := (tfTransfigureIdx? gRip0 (gRip0.object! ripFwId)).get!
  let gRipRes := tfPickSearchByName (passBoth (tfActivateManaOnlyToStack gRip0 ⟨0⟩ ripFwId ripIdx)) ⟨0⟩
    "Goliath Transfigure Test"
  let ripOk :=
    tfInExile gRipRes "Fleshwrither" &&
    !tfInGraveyard gRipRes ⟨0⟩ "Fleshwrither" &&
    onBattlefield gRipRes "Goliath Transfigure Test"
  -- (iii) Layer 1a Copies:
  -- (a) *Clone* copying Fleshwrither -> LKI MV 4!
  -- (b) Fleshwrither becoming a copy of Bear (MV 2) while granted `Transfigure {1}` -> LKI MV 2!
  let (gCl0, origFwId) := tfAddPerm
    (addToHand (addToLibraryTop (tfEveryColor tfMain ⟨0⟩ 10) tfCreatureMv4A ⟨0⟩) tfClone ⟨0⟩)
    tfFleshwrither ⟨0⟩ (sick := false)
  let cloneCardId := (handCardNamed gCl0 ⟨0⟩ "Clone Transfigure Test").id
  let gCl1 := passBoth (mustApply (mustApply gCl0 ⟨0⟩ (.cast cloneCardId)) ⟨0⟩ .pay)
  let gCl2 :=
    match gCl1.pending with
    | .chooseReplacement p choices =>
      match choices.find? (fun c : ReplacementId => c.kind == .entersAsCopy && c.grantor == some origFwId) with
      | some cid => Idle.settle (mustApply gCl1 p (.chooseReplacement cid)) 20
      | none => Idle.settle gCl1 20
    | _ => Idle.settle gCl1 20
  let clonePermId := (gCl2.battlefield.find? (fun o => o.id != origFwId && gCl2.name o == "Fleshwrither")).get!.id
  let clIdx := (tfTransfigureIdx? gCl2 (gCl2.object! clonePermId)).get!
  let gClRes := tfPickSearchByName (passBoth (tfActivateManaOnlyToStack gCl2 ⟨0⟩ clonePermId clIdx)) ⟨0⟩
    "Goliath Transfigure Test"
  let (gCopy2_0, fw2Id) := tfAddPerm
    (addPermanent (addToLibraryTop (addToLibraryTop (tfEveryColor tfMain ⟨0⟩ 6) tfCreatureMv4A ⟨0⟩) tfCreatureMv2 ⟨0⟩)
      tfStaticGrantCheap ⟨0⟩ ⟨0⟩)
    tfFleshwrither ⟨0⟩ (sick := false)
  let gCopy2_1 := gCopy2_0.createEffect (.layered (.objects #[fw2Id]) (.copy tfCreatureMv2) .indefinite)
  let c2Idx := (tfTransfigureIdx? gCopy2_1 (gCopy2_1.object! fw2Id)).get!
  let gCopy2Search := passBoth (tfActivateManaOnlyToStack gCopy2_1 ⟨0⟩ fw2Id c2Idx)
  let gCopy2Res := tfPickSearchByName gCopy2Search ⟨0⟩ "Bear Transfigure Test"
  let copyLkiOk :=
    onBattlefield gClRes "Goliath Transfigure Test" &&
    tfSearchCandidateNames gCopy2Search == #["Bear Transfigure Test"] &&
    onBattlefield gCopy2Res "Bear Transfigure Test"
  -- (iv) Token copy of Fleshwrither (LKI MV 4 even after ceasing to exist) & 0-MV token (LKI MV 0)!
  let gTokCp0 := addToLibraryTop (tfEveryColor tfMain ⟨0⟩ 6) tfCreatureMv4A ⟨0⟩
  let (gTokCp1, tokFw) := gTokCp0.allocObject { tfFleshwrither with isToken := true } ⟨0⟩ .battlefield (some ⟨0⟩)
  let tokFwIdx := (tfTransfigureIdx? gTokCp1 tokFw).get!
  let gTokCpRes := tfPickSearchByName (passBoth (tfActivateManaOnlyToStack gTokCp1 ⟨0⟩ tokFw.id tokFwIdx)) ⟨0⟩
    "Goliath Transfigure Test"
  let gTok0 := addToLibraryTop (addToHand (tfEveryColor tfMain ⟨0⟩ 6) tfTokenCreator ⟨0⟩) tfCreatureMv0 ⟨0⟩
  let tokSpellId := (handCardNamed gTok0 ⟨0⟩ "Transfigure Summoner Test").id
  let gTok1 := Idle.settle (mustApply (mustApply gTok0 ⟨0⟩ (.cast tokSpellId)) ⟨0⟩ .pay) 20
  let tok0Perm := (gTok1.battlefield.find? (fun o => o.printed.isToken && gTok1.controlledBy o ⟨0⟩)).get!
  let tok0Idx := (tfTransfigureIdx? gTok1 tok0Perm).get!
  let gTok0Res := tfPickSearchByName (passBoth (tfActivateManaOnlyToStack gTok1 ⟨0⟩ tok0Perm.id tok0Idx)) ⟨0⟩
    "Ornithopter Transfigure Test"
  let tokensLkiOk :=
    onBattlefield gTokCpRes "Goliath Transfigure Test" &&
    !tfInGraveyard gTokCpRes ⟨0⟩ "Fleshwrither" &&
    onBattlefield gTok0Res "Ornithopter Transfigure Test"
  -- (v) Noncreature permanents (CR 700.7): Artifact MV 3 & Land MV 0!
  let (gArt0, artId) := tfAddPerm (addToLibraryTop (tfEveryColor tfMain ⟨0⟩ 4) tfCreatureMv3 ⟨0⟩)
    tfNoncreatureArtifactMv3 ⟨0⟩ (sick := true)
  let artIdx := (tfTransfigureIdx? gArt0 (gArt0.object! artId)).get!
  let gArtRes := tfPickSearchByName (passBoth (tfActivateManaOnlyToStack gArt0 ⟨0⟩ artId artIdx)) ⟨0⟩
    "Courser Transfigure Test"
  let (gLand0, landId) := tfAddPerm (addToLibraryTop (tfEveryColor tfMain ⟨0⟩ 4) tfCreatureMv0 ⟨0⟩)
    tfLandWithTransfigure ⟨0⟩ (sick := true)
  let landIdx := (tfTransfigureIdx? gLand0 (gLand0.object! landId)).get!
  let gLandRes := tfPickSearchByName (passBoth (tfActivateManaOnlyToStack gLand0 ⟨0⟩ landId landIdx)) ⟨0⟩
    "Ornithopter Transfigure Test"
  let noncreatureOk :=
    onBattlefield gArtRes "Courser Transfigure Test" &&
    onBattlefield gLandRes "Ornithopter Transfigure Test"
  stolenOk && ripOk && copyLkiOk && tokensLkiOk && noncreatureOk

-- 3b. Face-down Morph (MV 0), transformed DFC (front MV 3 vs. back copy MV 0)
#guard
  -- (vi) Face-down Morph permanent (CR 708.2a): printed MV 5, masked MV 0 -> external grant finds MV 0!
  let gFd0 := addPermanent
    (addToHand (addToLibraryTop (addToLibraryTop (tfEveryColor tfMain ⟨0⟩ 8) tfCreatureMv5 ⟨0⟩) tfCreatureMv0 ⟨0⟩)
      tfMorphTransfigure ⟨0⟩)
    tfStaticGrantCheap ⟨0⟩ ⟨0⟩
  let mCardId := (handCardNamed gFd0 ⟨0⟩ "Masked Transfigure Test").id
  let gFd1 := Idle.settle
    (mustApply (mustApply (mustApply gFd0 ⟨0⟩ (.cast mCardId)) ⟨0⟩ (.announceAlternativeCast true)) ⟨0⟩ .pay) 20
  let fdPerm := (gFd1.battlefield.find? (fun o => o.status.faceDown && gFd1.controlledBy o ⟨0⟩)).get!
  let fdIdx := (tfTransfigureIdx? gFd1 fdPerm).get!
  let gFdSearch := passBoth (tfActivateManaOnlyToStack gFd1 ⟨0⟩ fdPerm.id fdIdx)
  let gFdRes := tfPickSearchByName gFdSearch ⟨0⟩ "Ornithopter Transfigure Test"
  let faceDownMv0Ok :=
    tfSearchCandidateNames gFdSearch == #["Ornithopter Transfigure Test"] &&
    onBattlefield gFdRes "Ornithopter Transfigure Test"
  -- (vii) Transformed DFC (CR 202.3b / 712.6d): front MV 3, back has Transfigure -> LKI MV 3!
  -- Copy of a DFC back face -> LKI MV 0!
  let (gDfc0, dfcId) := tfAddPerm
    (addToLibraryTop (addToLibraryTop (tfEveryColor tfMain ⟨0⟩ 6) tfCreatureMv0 ⟨0⟩) tfCreatureMv3 ⟨0⟩)
    tfDfcFrontMv3BackTransfigure ⟨0⟩ (sick := false)
  let gDfc1 := gDfc0.transformPermanent ⟨0⟩ (some dfcId)
  let dfcIdx := (tfTransfigureIdx? gDfc1 (gDfc1.object! dfcId)).get!
  let gDfcSearch := passBoth (tfActivateManaOnlyToStack gDfc1 ⟨0⟩ dfcId dfcIdx)
  let gDfcRes := tfPickSearchByName gDfcSearch ⟨0⟩ "Courser Transfigure Test"
  let backFaceDef := tfDfcFrontMv3BackTransfigure.otherFace.get!
  let gDfcCopy0 := addToLibraryTop (addToLibraryTop (tfEveryColor tfMain ⟨0⟩ 6) tfCreatureMv3 ⟨0⟩) tfCreatureMv0 ⟨0⟩
  let (gDfcCopy1, dcObj) := gDfcCopy0.allocObject tfCreatureMv2 ⟨0⟩ .battlefield (some ⟨0⟩)
  let gDfcCopy2 := gDfcCopy1.createEffect (.layered (.objects #[dcObj.id]) (.copy backFaceDef) .indefinite)
  let dcIdx := (tfTransfigureIdx? gDfcCopy2 (gDfcCopy2.object! dcObj.id)).get!
  let gDfcCopySearch := passBoth (tfActivateManaOnlyToStack gDfcCopy2 ⟨0⟩ dcObj.id dcIdx)
  let gDfcCopyRes := tfPickSearchByName gDfcCopySearch ⟨0⟩ "Ornithopter Transfigure Test"
  let dfcLkiOk :=
    tfSearchCandidateNames gDfcSearch == #["Courser Transfigure Test"] &&
    onBattlefield gDfcRes "Courser Transfigure Test" &&
    tfSearchCandidateNames gDfcCopySearch == #["Ornithopter Transfigure Test"] &&
    onBattlefield gDfcCopyRes "Ornithopter Transfigure Test"
  faceDownMv0Ok && dfcLkiOk

-- 3c. Melded permanent (CR 713.5c / 713.8: Ragnarok MV 7 vs. copy MV 0) & `{X}` permanent (CR 202.3e)
#guard
  -- (viii) Melded permanent (CR 713.5c / 202.3c / 713.8): Ragnarok (Fang MV 3 + Vanille MV 4 = MV 7)
  -- granted Transfigure -> LKI MV 7 finds MV-7 creature & puts both melded cards in graveyard!
  -- Copy of Ragnarok -> LKI MV 0!
  let gMeldUp := emptyHand (emptyHand (tfAdvanceToStep miniAfterDraw ⟨0⟩ .upkeep) ⟨0⟩) ⟨1⟩
  let gMeld0 := addPermanent (addPermanent gMeldUp vanilleCheerfulLCie ⟨0⟩ ⟨0⟩) fangFearlessLCie ⟨0⟩ ⟨0⟩
  let gMeld1 := skipTo gMeld0 .precombatMain 40
  let gMeld2 := tfEveryColor (passBoth gMeld1) ⟨0⟩ 10
  let gMeld3 :=
    addPermanent
      (addToLibraryTop (addToLibraryTop (emptyLibrary (tfEveryColor (Idle.settle (mustApply gMeld2 ⟨0⟩ .accept) 40) ⟨0⟩ 10) ⟨0⟩) tfCreatureMv0 ⟨0⟩) tfCreatureMv7 ⟨0⟩)
      tfStaticGrantCheap ⟨0⟩ ⟨0⟩
  let ragObj := namedPermanent gMeld3 "Ragnarok, Divine Deliverance"
  let ragIdx := (tfTransfigureIdx? gMeld3 ragObj).get!
  let gMeldSearch := passBoth (tfActivateManaOnlyToStack gMeld3 ⟨0⟩ ragObj.id ragIdx)
  let gMeldRes := tfPickSearchByName gMeldSearch ⟨0⟩ "Titan Transfigure Test"
  -- Copy of Ragnarok (non-token legendary base so Ragnarok's dies trigger has no nonlegendary GY target) -> LKI MV 0!
  let (gMeldCp1, ragCpObj) := gMeld3.allocObject { tfCreatureMv2 with supertypes := #[.legendary] } ⟨0⟩ .battlefield (some ⟨0⟩)
  let gMeldCp2 := gMeldCp1.createEffect (.layered (.objects #[ragCpObj.id]) (.copy (gMeldCp1.copiableValues ragObj)) .indefinite)
  let ragCpIdx := (tfTransfigureIdx? gMeldCp2 (gMeldCp2.object! ragCpObj.id)).get!
  let gMeldCpSearch := passBoth (tfActivateManaOnlyToStack gMeldCp2 ⟨0⟩ ragCpObj.id ragCpIdx)
  let gMeldCpRes := tfPickSearchByName gMeldCpSearch ⟨0⟩ "Ornithopter Transfigure Test"
  tfSearchCandidateNames gMeldSearch == #["Titan Transfigure Test"] &&
  onBattlefield gMeldRes "Titan Transfigure Test" &&
  tfInGraveyard gMeldRes ⟨0⟩ "Fang, Fearless l'Cie" &&
  tfInGraveyard gMeldRes ⟨0⟩ "Vanille, Cheerful l'Cie" &&
  tfSearchCandidateNames gMeldCpSearch == #["Ornithopter Transfigure Test"] &&
  onBattlefield gMeldCpRes "Ornithopter Transfigure Test"

#guard
  -- (ix) Permanent with `{X}` in mana cost cast with `X = 3` (`{X}{G}{G}`): on battlefield MV = 2 (CR 202.3e)!
  let gXPerm0 := addToHand
    (addToLibraryTop (addToLibraryTop (tfEveryColor tfMain ⟨0⟩ 10) tfCreatureMv5 ⟨0⟩) tfCreatureMv2 ⟨0⟩)
    tfXCreatureMv2 ⟨0⟩
  let xpCardId := (handCardNamed gXPerm0 ⟨0⟩ "X-Bear Transfigure Test").id
  let gXPerm1 := Idle.settle
    (mustApply (mustApply (mustApply gXPerm0 ⟨0⟩ (.cast xpCardId)) ⟨0⟩ (.chooseX 3)) ⟨0⟩ .pay) 20
  let xpPerm := namedPermanent gXPerm1 "X-Bear Transfigure Test"
  let xpIdx := (tfTransfigureIdx? gXPerm1 xpPerm).get!
  let gXPermSearch := passBoth (tfActivateManaOnlyToStack gXPerm1 ⟨0⟩ xpPerm.id xpIdx)
  let gXPermRes := tfPickSearchByName gXPermSearch ⟨0⟩ "Bear Transfigure Test"
  tfSearchCandidateNames gXPermSearch == #["Bear Transfigure Test"] &&
  onBattlefield gXPermRes "Bear Transfigure Test"

-- 3d. Copying Transfigure on the stack -> BOTH copies resolve with LKI MV 4!
#guard
  -- (x) Copying Transfigure on the stack -> BOTH copies resolve with LKI MV 4!
  let (gCpAb0, cpFwId) := tfAddPerm
    (addPermanent
      (addToLibraryTop (addToLibraryTop (tfEveryColor tfMain ⟨0⟩ 10) tfCreatureMv4A ⟨0⟩) tfArtifactCreatureMv4 ⟨0⟩)
      tfCopyAbilityEngine ⟨0⟩ ⟨0⟩)
    tfFleshwrither ⟨0⟩ (sick := false)
  let cpFwIdx := (tfTransfigureIdx? gCpAb0 (gCpAb0.object! cpFwId)).get!
  let gCpAb1 := tfActivateManaOnlyToStack gCpAb0 ⟨0⟩ cpFwId cpFwIdx
  let engId := (namedPermanent gCpAb1 "Copy Engine Transfigure Test").id
  let origAbId := gCpAb1.stack.back!.objectId
  let gCpAb2 := mustApply (mustApply (mustApply gCpAb1 ⟨0⟩ (.activate engId 0)) ⟨0⟩ (.target (.card origAbId))) ⟨0⟩ .pay
  let gCpAb3 := passBoth gCpAb2 -- Copy Engine resolves, pushing copy of Transfigure
  let gCpAbSearch1 := passBoth gCpAb3 -- copy resolves -> search #1
  let gCpAbSearch2 := passBoth (tfPickSearchStep gCpAbSearch1 ⟨0⟩ "Goliath Transfigure Test") -- original resolves -> search #2
  let gCpAbDone := tfPickSearchByName gCpAbSearch2 ⟨0⟩ "Golem Transfigure Test"
  let copyStackAbilityOk :=
    onBattlefield gCpAbDone "Goliath Transfigure Test" &&
    onBattlefield gCpAbDone "Golem Transfigure Test"
  copyStackAbilityOk

-- 3e. Off-stack split-card LKI mana value (CR 709.4b / 202.3d): snapshot + `lkiEventObjectAsGameObject`
-- + `objectManaValue` stay at the sum of both halves (`2 + 2 = 4`, never double-counted to `6`) when
-- evaluated by `discardedCard` triggers (e.g. discarding a split card to pay `Transfigure—Discard a card.`).
#guard
  let splitCard : CardDef :=
    fromOracle [
      "Left Half Transfigure Test", "{1}{U}", "Instant",
      "You gain 1 life.",
      "//SPLIT//",
      "Right Half Transfigure Test", "{1}{R}", "Instant",
      "You gain 1 life."
    ]
  let watchMv4 : CardDef := {
    name := "Discard MV4 Watcher Transfigure Test"
    manaCost := ManaCost.ofGenericAndColor 1 .black
    types := #[.enchantment]
    triggeredAbilities := #[{
      word := .whenever
      pattern := .discard .you (.stat .manaValue .eq (.const 4))
      effect := { body := .life (.gain .you (.const 3)) }
    }]
  }
  let watchMv6 : CardDef := {
    name := "Discard MV6 Watcher Transfigure Test"
    manaCost := ManaCost.ofGenericAndColor 1 .black
    types := #[.enchantment]
    triggeredAbilities := #[{
      word := .whenever
      pattern := .discard .you (.stat .manaValue .eq (.const 6))
      effect := { body := .life (.gain .you (.const 5)) }
    }]
  }
  let gSp0 := addToHand
    (addPermanent (addPermanent (addToLibraryTop tfMain tfCreatureMv2 ⟨0⟩) watchMv4 ⟨0⟩ ⟨0⟩) watchMv6 ⟨0⟩ ⟨0⟩)
    splitCard ⟨0⟩
  let splitObj := handCardNamed gSp0 ⟨0⟩ "Left Half Transfigure Test"
  let watchObj := namedPermanent gSp0 "Discard MV4 Watcher Transfigure Test"
  let eo := gSp0.snapshot splitObj
  let lkiObj := Game.lkiEventObjectAsGameObject eo
  let lkiDirectOk :=
    gSp0.objectManaValue splitObj == 4 &&
    eo.manaValue == 4 &&
    gSp0.objectManaValue lkiObj == 4 &&
    (gSp0.snapshot lkiObj).manaValue == 4 &&
    gSp0.evalStaticPredFull watchObj ⟨0⟩ lkiObj (.stat .manaValue .eq (.const 4)) &&
    !gSp0.evalStaticPredFull watchObj ⟨0⟩ lkiObj (.stat .manaValue .eq (.const 6))
  let (gSp1, discId) := tfAddPerm gSp0 tfDiscard ⟨0⟩ (sick := false)
  let discIdx := (tfTransfigureIdx? gSp1 (gSp1.object! discId)).get!
  let gSpAct := mustApply (mustApply gSp1 ⟨0⟩ (.activate discId discIdx)) ⟨0⟩ (.choosePermanents #[splitObj.id])
  -- Trigger for MV 4 is on top of Transfigure; resolving it gains 3 life (20 -> 23), NOT +5 (MV 6)!
  let gSpSearch := passBoth (passBoth gSpAct)
  let gSpDone := tfPickSearchByName gSpSearch ⟨0⟩ "Bear Transfigure Test"
  lkiDirectOk &&
  gSpAct.stack.size == 2 &&
  tfLife gSpDone ⟨0⟩ == 23 &&
  onBattlefield gSpDone "Bear Transfigure Test"

/-! ### 4. Non-Mana Costs, CR 118.3 Guards, Proposal Reversal, Disruptors, Cost Reductions, & CR 601.2g Self-Mana -/

#guard
  -- (i) Pay life (`Transfigure—Pay 2 life.`) & insufficient life rejection
  let (gLife0, lifeId) := tfAddPerm (addToLibraryTop tfMain tfCreatureMv2 ⟨0⟩) tfPayLife ⟨0⟩ (sick := true)
  let lifeIdx := (tfTransfigureIdx? gLife0 (gLife0.object! lifeId)).get!
  let gLifeRes := tfPickSearchByName (passBoth (mustApply gLife0 ⟨0⟩ (.activate lifeId lifeIdx))) ⟨0⟩
    "Bear Transfigure Test"
  let gLowLife := gLife0.setLifeTotal ⟨0⟩ 1
  let payLifeOk :=
    tfLife gLifeRes ⟨0⟩ == 18 &&
    onBattlefield gLifeRes "Bear Transfigure Test" &&
    !(gLowLife.activateAbility ⟨0⟩ lifeId lifeIdx).isOk
  -- (ii) Discard (`Transfigure—Discard a card.`) & empty hand rejection
  let (gDisc0, discId) := tfAddPerm
    (addToHand (addToLibraryTop tfMain tfCreatureMv2 ⟨0⟩) tfWhiteCard ⟨0⟩)
    tfDiscard ⟨0⟩ (sick := false)
  let discIdx := (tfTransfigureIdx? gDisc0 (gDisc0.object! discId)).get!
  let discCardId := (handCardNamed gDisc0 ⟨0⟩ "White Squire Transfigure Test").id
  let gDisc1 := mustApply (mustApply gDisc0 ⟨0⟩ (.activate discId discIdx)) ⟨0⟩ (.choosePermanents #[discCardId])
  let gDiscRes := tfPickSearchByName (passBoth gDisc1) ⟨0⟩ "Bear Transfigure Test"
  let (gDiscEmpty, deId) := tfAddPerm tfMain tfDiscard ⟨0⟩ (sick := false)
  let discardCostOk :=
    tfInGraveyard gDiscRes ⟨0⟩ "White Squire Transfigure Test" &&
    onBattlefield gDiscRes "Bear Transfigure Test" &&
    !(gDiscEmpty.activateAbility ⟨0⟩ deId (tfTransfigureIdx? gDiscEmpty (gDiscEmpty.object! deId)).get!).isOk
  -- (iii) `{T}` (`Transfigure—{T}.`): summoning sickness & already-tapped reject; dry untapped & Haste succeed!
  let (gTapSick, tsId) := tfAddPerm (addToLibraryTop tfMain tfCreatureMv2 ⟨0⟩) tfTapSelf ⟨0⟩ (sick := true)
  let (gTapDry, tdId) := tfAddPerm (addToLibraryTop tfMain tfCreatureMv2 ⟨0⟩) tfTapSelf ⟨0⟩ (sick := false)
  let gTapAlready := gTapDry.becomeTapped (gTapDry.object! tdId)
  let (gTapHaste, thId) := tfAddPerm (addToLibraryTop tfMain tfCreatureMv2 ⟨0⟩) tfTapSelfHaste ⟨0⟩ (sick := true)
  let tdIdx := (tfTransfigureIdx? gTapDry (gTapDry.object! tdId)).get!
  let thIdx := (tfTransfigureIdx? gTapHaste (gTapHaste.object! thId)).get!
  let gTapDryRes := tfPickSearchByName (passBoth (mustApply gTapDry ⟨0⟩ (.activate tdId tdIdx))) ⟨0⟩ "Bear Transfigure Test"
  let gTapHasteRes := tfPickSearchByName (passBoth (mustApply gTapHaste ⟨0⟩ (.activate thId thIdx))) ⟨0⟩ "Bear Transfigure Test"
  let tapCostOk :=
    !(gTapSick.activateAbility ⟨0⟩ tsId (tfTransfigureIdx? gTapSick (gTapSick.object! tsId)).get!).isOk &&
    !(gTapAlready.activateAbility ⟨0⟩ tdId tdIdx).isOk &&
    onBattlefield gTapDryRes "Bear Transfigure Test" &&
    onBattlefield gTapHasteRes "Bear Transfigure Test"
  -- (iv) Sacrifice another Goblin (`Transfigure—Sacrifice a Goblin.`): CR 118.3 prevents sacrificing
  -- self as both "a Goblin" and "this permanent"; succeeds with a second Goblin!
  let (gGobSolo, gsId) := tfAddPerm (addToLibraryTop tfMain tfCreatureMv2 ⟨0⟩) tfSacGoblin ⟨0⟩ (sick := false)
  let gsIdx := (tfTransfigureIdx? gGobSolo (gGobSolo.object! gsId)).get!
  let (gGobPair, g2Id) := tfAddPerm gGobSolo tfVanillaGoblin ⟨0⟩ (sick := false)
  let gGobAct := mustApply (mustApply gGobPair ⟨0⟩ (.activate gsId gsIdx)) ⟨0⟩ (.choosePermanents #[g2Id])
  let gGobRes := tfPickSearchByName (passBoth gGobAct) ⟨0⟩ "Bear Transfigure Test"
  let sacOtherOk :=
    !(gGobSolo.activateAbility ⟨0⟩ gsId gsIdx).isOk &&
    tfInGraveyard gGobRes ⟨0⟩ "Goblin Grunt Transfigure Test" &&
    tfInGraveyard gGobRes ⟨0⟩ "Goblin Transfigure Test" &&
    onBattlefield gGobRes "Bear Transfigure Test"
  -- (v) Mill cost (`Transfigure—Mill two cards.`, CR 701.17b)
  let (gMillSmall, msId) := tfAddPerm (addToLibraryTop tfMain tfCreatureMv2 ⟨0⟩) tfMillTwo ⟨0⟩ (sick := false)
  let msIdx := (tfTransfigureIdx? gMillSmall (gMillSmall.object! msId)).get!
  let gMillOk0 := addToLibraryTop (addToLibraryTop gMillSmall forest ⟨0⟩) mountain ⟨0⟩
  let gMillRes := tfPickSearchByName (passBoth (mustApply gMillOk0 ⟨0⟩ (.activate msId msIdx))) ⟨0⟩
    "Bear Transfigure Test"
  let millCostOk :=
    !(gMillSmall.activateAbility ⟨0⟩ msId msIdx).isOk &&
    tfInGraveyard gMillRes ⟨0⟩ "Mountain" &&
    tfInGraveyard gMillRes ⟨0⟩ "Forest" &&
    onBattlefield gMillRes "Bear Transfigure Test"
  -- (vi) CR 118.3 fail-closed conflict guards & `cantSacrificeObject`
  let (gDupSac, dsId) := tfAddPerm tfMain tfDoubleSacSelf ⟨0⟩ (sick := false)
  let (gExSelf, esId) := tfAddPerm tfMain tfExileSelf ⟨0⟩ (sick := false)
  let (gRetSelf, rsId) := tfAddPerm tfMain tfReturnSelf ⟨0⟩ (sick := false)
  let (gUntQ, uqId) := tfAddPerm tfMain tfUntapQ ⟨0⟩ (sick := false)
  let (gDiscSelf, dscId) := tfAddPerm tfMain tfDiscardSelfConflict ⟨0⟩ (sick := false)
  let (gCantSac, csId) := tfAddPerm (addPermanent (tfEveryColor tfMain ⟨0⟩ 6) tfCantSacCreatures ⟨0⟩ ⟨0⟩)
    tfFleshwrither ⟨0⟩ (sick := false)
  let failClosedOk :=
    !(gDupSac.activateAbility ⟨0⟩ dsId (tfTransfigureIdx? gDupSac (gDupSac.object! dsId)).get!).isOk &&
    !(gExSelf.activateAbility ⟨0⟩ esId (tfTransfigureIdx? gExSelf (gExSelf.object! esId)).get!).isOk &&
    !(gRetSelf.activateAbility ⟨0⟩ rsId (tfTransfigureIdx? gRetSelf (gRetSelf.object! rsId)).get!).isOk &&
    !(gUntQ.activateAbility ⟨0⟩ uqId (tfTransfigureIdx? gUntQ (gUntQ.object! uqId)).get!).isOk &&
    !(gDiscSelf.activateAbility ⟨0⟩ dscId (tfTransfigureIdx? gDiscSelf (gDiscSelf.object! dscId)).get!).isOk &&
    !(gCantSac.activateAbility ⟨0⟩ csId (tfTransfigureIdx? gCantSac (gCantSac.object! csId)).get!).isOk
  -- (vii) CR 602.2 / 734.1 proposal reversal: unpayable mana payment reverses cleanly, keeping Fleshwrither unsacrificed!
  let (gRev0, revId) := tfAddPerm (addToLibraryTop tfMain tfCreatureMv4A ⟨0⟩) tfFleshwrither ⟨0⟩ (sick := false)
  let revIdx := (tfTransfigureIdx? gRev0 (gRev0.object! revId)).get!
  let gRev1 := mustApply gRev0 ⟨0⟩ (.activate revId revIdx)
  let gRevCancelled := mustApply gRev1 ⟨0⟩ .pay
  let reversalOk :=
    gRevCancelled.pending == .none &&
    gRevCancelled.stack.isEmpty &&
    onBattlefield gRevCancelled "Fleshwrither" &&
    !tfInGraveyard gRevCancelled ⟨0⟩ "Fleshwrither"
  -- (viii) *Opposition Agent* (CR 701.23 / ruling 140–142): opponent controls search, exiles found MV-4 creature!
  let (gOpp0, oppFwId) := tfAddPerm
    (addPermanent (addToLibraryTop (tfEveryColor tfMain ⟨0⟩ 6) tfCreatureMv4A ⟨0⟩) tfOppositionAgent ⟨1⟩ ⟨1⟩)
    tfFleshwrither ⟨0⟩ (sick := false)
  let oppFwIdx := (tfTransfigureIdx? gOpp0 (gOpp0.object! oppFwId)).get!
  let oppEv := gOpp0.events.size
  let gOppSearch := passBoth (tfActivateManaOnlyToStack gOpp0 ⟨0⟩ oppFwId oppFwIdx)
  let oppChooserIsP1 :=
    match gOppSearch.pending with
    | .resolutionChoice p (.chooseObjects ..) => p == ⟨1⟩
    | _ => false
  let gOppDone := tfPickSearchByName gOppSearch ⟨1⟩ "Goliath Transfigure Test"
  let oppAgentOk :=
    oppChooserIsP1 &&
    !onBattlefield gOppDone "Goliath Transfigure Test" &&
    tfInExile gOppDone "Goliath Transfigure Test" &&
    tfShuffleCountSince gOppDone ⟨0⟩ oppEv == 1
  -- (ix) *Pithing Needle*, Split Second, *Training Grounds*, dual distinct Transfigure, & CR 601.2g self-mana!
  let (gPn0, pnId) := tfAddPerm (tfEveryColor tfMain ⟨0⟩ 6) tfPithingNeedle ⟨1⟩
  let (gPn1, pnFwId) := tfAddPerm gPn0 tfFleshwrither ⟨0⟩
  let pnFwIdx := (tfTransfigureIdx? gPn1 (gPn1.object! pnFwId)).get!
  let gPnBlocked := gPn1.change (.object pnId (.chosenName (some "Fleshwrither")))
  let gPnOther := gPn1.change (.object pnId (.chosenName (some "Bear Transfigure Test")))
  let gSs0 := addToHand (tfEveryColor gPn1 ⟨0⟩ 6) tfSplitSecondSpell ⟨0⟩
  let ssId := (handCardNamed gSs0 ⟨0⟩ "Sudden Pause Transfigure Test").id
  let gSsStack := mustApply (mustApply gSs0 ⟨0⟩ (.cast ssId)) ⟨0⟩ .pay
  let (gTg0, tgFwId) := tfAddPerm
    (addPermanent (addToLibraryTop (withBlackMana tfMain ⟨0⟩ 2) tfCreatureMv4A ⟨0⟩) tfTrainingGrounds ⟨0⟩ ⟨0⟩)
    tfFleshwrither ⟨0⟩ (sick := false)
  let tgIdx := (tfTransfigureIdx? gTg0 (gTg0.object! tgFwId)).get!
  let gTgRes := tfPickSearchByName (passBoth (tfActivateManaOnlyToStack gTg0 ⟨0⟩ tgFwId tgIdx)) ⟨0⟩
    "Goliath Transfigure Test"
  let (gDual0, dualId) := tfAddPerm (addToLibraryTop (withGreenMana tfMain ⟨0⟩ 3) tfCreatureMv2 ⟨0⟩)
    tfDualDistinct ⟨0⟩ (sick := false)
  let dualAbs := gDual0.activatedAbilitiesOf (gDual0.object! dualId)
  let gDualRes := tfPickSearchByName (passBoth (tfActivateManaOnlyToStack gDual0 ⟨0⟩ dualId 1)) ⟨0⟩
    "Bear Transfigure Test"
  -- CR 601.2g self-mana: tap dry Fleshwrither for `{B}` during activation, then sacrifice it for Transfigure!
  let (gSelfM0, smFwId) := tfAddPerm
    (addPermanent (addToLibraryTop (withBlackMana tfMain ⟨0⟩ 2) tfCreatureMv4A ⟨0⟩) tfManaGrantEnchant ⟨0⟩ ⟨0⟩)
    tfFleshwrither ⟨0⟩ (sick := false)
  let smTfIdx := (tfTransfigureIdx? gSelfM0 (gSelfM0.object! smFwId)).get!
  let gSelfM1 := mustApply gSelfM0 ⟨0⟩ (.activate smFwId smTfIdx)
  let gSelfM2 := mustApply gSelfM1 ⟨0⟩ (.tapForMana smFwId (.colored .black))
  let gSelfM3 := mustApply gSelfM2 ⟨0⟩ .pay
  let gSelfMRes := tfPickSearchByName (passBoth gSelfM3) ⟨0⟩ "Goliath Transfigure Test"
  let locksAndCostReductionsOk :=
    !(gPnBlocked.activateAbility ⟨0⟩ pnFwId pnFwIdx).isOk &&
    (gPnOther.activateAbility ⟨0⟩ pnFwId pnFwIdx).isOk &&
    !(gSsStack.activateAbility ⟨0⟩ pnFwId pnFwIdx).isOk &&
    onBattlefield gTgRes "Goliath Transfigure Test" &&
    dualAbs.size == 2 &&
    onBattlefield gDualRes "Bear Transfigure Test" &&
    onBattlefield gSelfMRes "Goliath Transfigure Test"
  payLifeOk && discardCostOk && tapCostOk && sacOtherOk && millCostOk &&
    failClosedOk && reversalOk && oppAgentOk && locksAndCostReductionsOk

/-! ### 5. CR 613 Layers 1a, 3, and 6 & Face-Down Masking (CR 708.2a / 708.8) -/

-- 5a. Layer 3 text changes (CR 612.2: color-word & subtype changes inside non-mana Transfigure costs)
#guard
  let (gTcW0, tcWId) := tfAddPerm
    (addToHand (addToLibraryTop tfMain tfCreatureMv2 ⟨0⟩) tfBlueCard ⟨0⟩)
    tfDiscardWhite ⟨0⟩ (sick := false)
  let tcWIdx := (tfTransfigureIdx? gTcW0 (gTcW0.object! tcWId)).get!
  let gTcW1 := gTcW0.createEffect (.layered (.objects #[tcWId]) (.text (.replaceColorWord .white .blue)) .indefinite)
  let blueId := (handCardNamed gTcW1 ⟨0⟩ "Blue Squire Transfigure Test").id
  let gTcWAct := mustApply (mustApply gTcW1 ⟨0⟩ (.activate tcWId tcWIdx)) ⟨0⟩ (.choosePermanents #[blueId])
  let gTcWRes := tfPickSearchByName (passBoth gTcWAct) ⟨0⟩ "Bear Transfigure Test"
  let (gTcG0, tcGId) := tfAddPerm
    (addPermanent (addToLibraryTop tfMain tfCreatureMv2 ⟨0⟩) tfVanillaElf ⟨0⟩ ⟨0⟩)
    tfSacGoblin ⟨0⟩ (sick := false)
  let tcGIdx := (tfTransfigureIdx? gTcG0 (gTcG0.object! tcGId)).get!
  let gTcG1 := gTcG0.createEffect (.layered (.objects #[tcGId]) (.text (.replaceCreatureType .goblin .elf)) .indefinite)
  let elfId := (namedPermanent gTcG1 "Elf Scout Transfigure Test").id
  let gTcGAct := mustApply (mustApply gTcG1 ⟨0⟩ (.activate tcGId tcGIdx)) ⟨0⟩ (.choosePermanents #[elfId])
  let gTcGRes := tfPickSearchByName (passBoth gTcGAct) ⟨0⟩ "Bear Transfigure Test"
  !(gTcW0.activateAbility ⟨0⟩ tcWId tcWIdx).isOk &&
  onBattlefield gTcWRes "Bear Transfigure Test" &&
  !(gTcG0.activateAbility ⟨0⟩ tcGId tcGIdx).isOk &&
  onBattlefield gTcGRes "Bear Transfigure Test"

-- 5b. Layer 6 grants: static, Emblem, Equipment, Aura, temporary, `Max speed —` (incl. CR 702.178b
-- non-battlefield guard), `Solved —`, `∞ —`, Backup, and `copyActivatedFrom` (*Necrotic Ooze* MV 3)!
#guard
  let gLib2 := addToLibraryTop (tfEveryColor tfMain ⟨0⟩ 8) tfCreatureMv2 ⟨0⟩
  -- (i) Static grant + Emblem grant
  let (gSt0, bearId) := tfAddPerm (addPermanent gLib2 tfStaticGrant ⟨0⟩ ⟨0⟩) tfCreatureMv2 ⟨0⟩ (sick := false)
  let stIdx := (tfTransfigureIdx? gSt0 (gSt0.object! bearId)).get!
  let gStRes := tfPickSearchByName (passBoth (tfActivateManaOnlyToStack gSt0 ⟨0⟩ bearId stIdx)) ⟨0⟩ "Bear Transfigure Test"
  let emblemDef : CardDef := { name := "Transfigure Emblem", types := #[], staticAbilities := tfStaticGrant.staticAbilities }
  let (gEmb0, embBearId) := tfAddPerm (gLib2.createCommandObject ⟨0⟩ emblemDef) tfCreatureMv2 ⟨0⟩ (sick := false)
  let embIdx := (tfTransfigureIdx? gEmb0 (gEmb0.object! embBearId)).get!
  let gEmbRes := tfPickSearchByName (passBoth (tfActivateManaOnlyToStack gEmb0 ⟨0⟩ embBearId embIdx)) ⟨0⟩ "Bear Transfigure Test"
  let staticAndEmblemOk :=
    onBattlefield gStRes "Bear Transfigure Test" &&
    onBattlefield gEmbRes "Bear Transfigure Test"
  -- (ii) Equipment, Aura, and Temporary grant
  let (gEq0, eqBearId) := tfAddPerm gLib2 tfCreatureMv2 ⟨0⟩ (sick := false)
  let (gEq1, _) := gEq0.allocObject tfEquipGrant ⟨0⟩ .battlefield (some ⟨0⟩) (attachedTo := some eqBearId)
  let eqIdx := (tfTransfigureIdx? gEq1 (gEq1.object! eqBearId)).get!
  let gEqRes := tfPickSearchByName (passBoth (tfActivateManaOnlyToStack gEq1 ⟨0⟩ eqBearId eqIdx)) ⟨0⟩ "Bear Transfigure Test"
  let (gAu0, auBearId) := tfAddPerm gLib2 tfCreatureMv2 ⟨0⟩ (sick := false)
  let gAu1 := addAttachedAura gAu0 tfAuraGrant (gAu0.object! auBearId) ⟨0⟩ ⟨0⟩
  let auIdx := (tfTransfigureIdx? gAu1 (gAu1.object! auBearId)).get!
  let gAuRes := tfPickSearchByName (passBoth (tfActivateManaOnlyToStack gAu1 ⟨0⟩ auBearId auIdx)) ⟨0⟩ "Bear Transfigure Test"
  let (gTmp0, tmpBearId) := tfAddPerm (addToHand gLib2 tfTempGrantSpell ⟨0⟩) tfCreatureMv2 ⟨0⟩ (sick := false)
  let tmpCardId := (handCardNamed gTmp0 ⟨0⟩ "Instant Transfigure Test").id
  let gTmp1 := Idle.settle (mustApply (proposeTargeted gTmp0 ⟨0⟩ tmpCardId (.permanent tmpBearId)) ⟨0⟩ .pay) 20
  let tmpIdx := (tfTransfigureIdx? gTmp1 (gTmp1.object! tmpBearId)).get!
  let gTmpRes := tfPickSearchByName (passBoth (tfActivateManaOnlyToStack gTmp1 ⟨0⟩ tmpBearId tmpIdx)) ⟨0⟩ "Bear Transfigure Test"
  let equipAuraTempOk :=
    onBattlefield gEqRes "Bear Transfigure Test" &&
    onBattlefield gAuRes "Bear Transfigure Test" &&
    onBattlefield gTmpRes "Bear Transfigure Test"
  -- (iii) `Max speed — Transfigure {1}` (inactive at speed 3, active at speed 4, NOT granted off battlefield per CR 702.178b!)
  let gSp3 := addToLibraryTop (tfEveryColor (tfMain.record (GameEvent.speedSet tfMain.turnNumber ⟨0⟩ 3 (cause := .gameRule .speedIncrease))) ⟨0⟩ 4) tfCreatureMv3 ⟨0⟩
  let gSp4 := addToLibraryTop (tfEveryColor (tfMain.record (GameEvent.speedSet tfMain.turnNumber ⟨0⟩ 4 (cause := .gameRule .speedIncrease))) ⟨0⟩ 4) tfCreatureMv3 ⟨0⟩
  let (gMs3, ms3Id) := tfAddPerm gSp3 tfMaxSpeedCreature ⟨0⟩ (sick := false)
  let (gMs4, ms4Id) := tfAddPerm gSp4 tfMaxSpeedCreature ⟨0⟩ (sick := false)
  let gMsHand := addToHand gSp4 tfMaxSpeedCreature ⟨0⟩
  let gMsGy := addToGraveyard gSp4 tfMaxSpeedCreature ⟨0⟩
  let maxSpeedOk :=
    (tfTransfigureIdx? gMs3 (gMs3.object! ms3Id)).isNone &&
    !gMsHand.hasTransfigure (handCardNamed gMsHand ⟨0⟩ "Speed Transfigure Test") &&
    !gMsGy.hasTransfigure (namedGraveyardCard gMsGy ⟨0⟩ "Speed Transfigure Test") &&
    match tfTransfigureIdx? gMs4 (gMs4.object! ms4Id) with
    | some msIdx =>
      let gMsRes := tfPickSearchByName (passBoth (tfActivateManaOnlyToStack gMs4 ⟨0⟩ ms4Id msIdx)) ⟨0⟩ "Courser Transfigure Test"
      onBattlefield gMsRes "Courser Transfigure Test"
    | none => false
  -- (iv) `Solved —`, `∞ —`, and `Backup 1`
  let (gSol0, solBearId) := tfAddPerm (addPermanent gLib2 tfSolvedCase ⟨0⟩ ⟨0⟩) tfCreatureMv2 ⟨0⟩ (sick := false)
  let solCaseId := (namedPermanent gSol0 "Case of the Flesh Transfigure Test").id
  let gSol1 := gSol0.applyAbilityEffect ⟨0⟩ { body := .permanent (.setDesignation .this .solved true) } #[] (some solCaseId)
  let solvedOk :=
    (tfTransfigureIdx? gSol0 (gSol0.object! solBearId)).isNone &&
    match tfTransfigureIdx? gSol1 (gSol1.object! solBearId) with
    | some sIdx =>
      onBattlefield (tfPickSearchByName (passBoth (tfActivateManaOnlyToStack gSol1 ⟨0⟩ solBearId sIdx)) ⟨0⟩ "Bear Transfigure Test")
        "Bear Transfigure Test"
    | none => false
  let (gInf0, infId) := tfAddPerm (addToLibraryTop (tfEveryColor tfMain ⟨0⟩ 4) tfCreatureMv3 ⟨0⟩)
    tfInfinityCreature ⟨0⟩ (sick := false)
  let gInf1 := gInf0.applyAbilityEffect ⟨0⟩ { body := .permanent (.setDesignation .this .harnessed true) } #[] (some infId)
  let infinityOk :=
    (tfTransfigureIdx? gInf0 (gInf0.object! infId)).isNone &&
    match tfTransfigureIdx? gInf1 (gInf1.object! infId) with
    | some iIdx =>
      onBattlefield (tfPickSearchByName (passBoth (tfActivateManaOnlyToStack gInf1 ⟨0⟩ infId iIdx)) ⟨0⟩ "Courser Transfigure Test")
        "Courser Transfigure Test"
    | none => false
  let (gBk0, bkBearId) := tfAddPerm (addToHand gLib2 tfBackupCreature ⟨0⟩) tfCreatureMv2 ⟨0⟩ (sick := false)
  let bkCardId := (handCardNamed gBk0 ⟨0⟩ "Transfigure Mentor Test").id
  let gBkEtb := passBoth (mustApply (mustApply gBk0 ⟨0⟩ (.cast bkCardId)) ⟨0⟩ .pay)
  let gBkTarget :=
    match gBkEtb.pending with
    | .chooseTargets p => Idle.settle (mustApply gBkEtb p (.target (.permanent bkBearId))) 20
    | _ => Idle.settle gBkEtb 20
  let backupOk :=
    match tfTransfigureIdx? gBkTarget (gBkTarget.object! bkBearId) with
    | some bIdx =>
      onBattlefield (tfPickSearchByName (passBoth (tfActivateManaOnlyToStack gBkTarget ⟨0⟩ bkBearId bIdx)) ⟨0⟩ "Bear Transfigure Test")
        "Bear Transfigure Test"
    | none => false
  -- (v) `copyActivatedFrom` (*Necrotic Ooze* MV 3 copying Fleshwrither MV 4 from graveyard):
  -- searches for MV 3 (Ooze's own mana value!), NOT MV 4!
  let (gOoze0, oozeId) := tfAddPerm
    (addToGraveyard (addToLibraryTop (addToLibraryTop (tfEveryColor tfMain ⟨0⟩ 6) tfCreatureMv4A ⟨0⟩) tfCreatureMv3 ⟨0⟩)
      tfFleshwrither ⟨0⟩)
    tfNecroticOozeMv3 ⟨0⟩ (sick := false)
  let oozeOk :=
    match tfTransfigureIdx? gOoze0 (gOoze0.object! oozeId) with
    | some oIdx =>
      let gOozeSearch := passBoth (tfActivateManaOnlyToStack gOoze0 ⟨0⟩ oozeId oIdx)
      tfSearchCandidateNames gOozeSearch == #["Courser Transfigure Test"] &&
      onBattlefield (tfPickSearchByName gOozeSearch ⟨0⟩ "Courser Transfigure Test") "Courser Transfigure Test"
    | none => false
  staticAndEmblemOk && equipAuraTempOk && maxSpeedOk && solvedOk && infinityOk && backupOk && oozeOk

-- 5c. Layer 6 removals, CR 613.7a timestamps, CR 101.2 `cantHaveKeywords`, CR 613.8 dependencies,
-- `"with"`/`"without transfigure"` predicates, `"no abilities"` exclusion, & Morph face-down masking!
#guard
  -- (i) `loseAllAbilities`, wildcard `loseKeywords #[.transfigure CostSpec.empty]`, & selective `loseKeywords`
  let (gAll0, allId) := tfAddPerm (addPermanent tfMain tfStaticLoseAll ⟨0⟩ ⟨0⟩) tfFleshwrither ⟨0⟩
  let (gWild0, wildId) := tfAddPerm tfMain tfDualDistinct ⟨0⟩
  let gWild1 := gWild0.createEffect (.layered (.objects #[wildId]) (.abilities {} (.loseKeywords #[.transfigure CostSpec.empty])) .indefinite)
  let (gSel0, selId) := tfAddPerm (addPermanent (addToLibraryTop (tfEveryColor tfMain ⟨0⟩ 6) tfCreatureMv2 ⟨0⟩)
    tfStaticLoseTransfigure1BB ⟨0⟩ ⟨0⟩) tfDualDistinct ⟨0⟩
  let selAbs := gSel0.activatedAbilitiesOf (gSel0.object! selId)
  let removalsOk :=
    !gAll0.hasTransfigure (gAll0.object! allId) &&
    (gAll0.activatedAbilitiesOf (gAll0.object! allId)).isEmpty &&
    !gWild1.hasTransfigure (gWild1.object! wildId) &&
    (gWild1.activatedAbilitiesOf (gWild1.object! wildId)).isEmpty &&
    gSel0.hasTransfigure (gSel0.object! selId) &&
    gSel0.transfigureCosts (gSel0.object! selId) == #[CostSpec.ofMana (ManaCost.ofGenericAndColor 2 .green)] &&
    selAbs.size == 1 &&
    onBattlefield (tfPickSearchByName (passBoth (tfActivateManaOnlyToStack gSel0 ⟨0⟩ selId 0)) ⟨0⟩ "Bear Transfigure Test")
      "Bear Transfigure Test"
  -- (ii) CR 613.7a timestamps
  let (gTsA, tsAId) := tfAddPerm (addPermanent (addPermanent tfMain tfStaticLoseTransfigure1BB ⟨0⟩ ⟨0⟩) tfStaticGrant ⟨0⟩ ⟨0⟩)
    tfCreatureMv2 ⟨0⟩
  let (gTsB, tsBId) := tfAddPerm (addPermanent (addPermanent tfMain tfStaticGrant ⟨0⟩ ⟨0⟩) tfStaticLoseTransfigure1BB ⟨0⟩ ⟨0⟩)
    tfCreatureMv2 ⟨0⟩
  let timestampsOk :=
    gTsA.hasTransfigure (gTsA.object! tsAId) &&
    !gTsB.hasTransfigure (gTsB.object! tsBId)
  -- (iii) CR 101.2 `cantHaveKeywords`
  let (gCh0, chId) := tfAddPerm (addPermanent (addPermanent tfMain tfCantHaveTransfigure1BB ⟨1⟩ ⟨1⟩) tfStaticGrant ⟨0⟩ ⟨0⟩)
    tfDualDistinct ⟨0⟩
  let chAbs := gCh0.activatedAbilitiesOf (gCh0.object! chId)
  let cantHaveOk :=
    chAbs.size == 1 &&
    chAbs[0]!.cost.manaCost == ManaCost.ofGenericAndColor 2 .green
  -- (iv) CR 613.8 Layer 6 dependency
  let (gDepA, depAId) := tfAddPerm (addPermanent (addPermanent tfMain tfPredDepVigilance ⟨0⟩ ⟨0⟩) tfStaticGrant ⟨0⟩ ⟨0⟩)
    tfCreatureMv2 ⟨0⟩
  let (gDepB, depBId) := tfAddPerm (addPermanent (addPermanent tfMain tfStaticGrant ⟨0⟩ ⟨0⟩) tfPredDepVigilance ⟨0⟩ ⟨0⟩)
    tfCreatureMv2 ⟨0⟩
  let depOk :=
    gDepA.hasVigilance (gDepA.object! depAId) &&
    gDepB.hasVigilance (gDepB.object! depBId)
  -- (v) `with` / `without transfigure` predicates, `Strip Transfigure Test`, & `"no abilities"` exclusion!
  let gPred0 := addPermanent (addPermanent (addPermanent (addPermanent (addPermanent (tfEveryColor tfMain ⟨0⟩ 6)
    tfPredBuff ⟨0⟩ ⟨0⟩) tfWithoutCantBlock ⟨0⟩ ⟨0⟩) tfPetroglyphs ⟨0⟩ ⟨0⟩)
    tfFleshwrither ⟨1⟩ ⟨1⟩) tfCreatureMv2 ⟨1⟩ ⟨1⟩
  let predFw := namedPermanent gPred0 "Fleshwrither"
  let predBear := namedPermanent gPred0 "Bear Transfigure Test"
  let predBeforeOk :=
    gPred0.power predFw == 4 && -- 3 + 1 from Transfigure Anthem, NOT +2 from Petroglyphs!
    gPred0.power predBear == 4 && -- 2 + 2 from Petroglyphs (no abilities)
    gPred0.mayDeclareAsBlocker predFw &&
    !gPred0.mayDeclareAsBlocker predBear
  let gPredHand := addToHand gPred0 tfLoseTransfigureSpell ⟨0⟩
  let stripId := (handCardNamed gPredHand ⟨0⟩ "Strip Transfigure Test").id
  let gPredAfter := Idle.settle (mustApply (proposeTargeted gPredHand ⟨0⟩ stripId (.permanent predFw.id)) ⟨0⟩ .pay) 20
  let predAfterOk :=
    gPredAfter.power (gPredAfter.object! predFw.id) == 5 && -- lost Transfigure -> now has no abilities -> 3 + 2!
    !gPredAfter.mayDeclareAsBlocker (gPredAfter.object! predFw.id)
  -- (vi) Morph face-down masking (CR 708.2a / 708.8): no printed Transfigure while face down;
  -- turning face up restores Transfigure {1} with MV 5!
  let gM0 := addToHand (addToLibraryTop (tfEveryColor tfMain ⟨0⟩ 8) tfCreatureMv5 ⟨0⟩) tfMorphTransfigure ⟨0⟩
  let mCardId := (handCardNamed gM0 ⟨0⟩ "Masked Transfigure Test").id
  let gMRes := Idle.settle
    (mustApply (mustApply (mustApply gM0 ⟨0⟩ (.cast mCardId)) ⟨0⟩ (.announceAlternativeCast true)) ⟨0⟩ .pay) 20
  let mPerm := gMRes.battlefield.find? (fun o => o.status.faceDown && gMRes.controlledBy o ⟨0⟩)
  let morphOk :=
    match mPerm with
    | some mp =>
      !gMRes.hasTransfigure mp &&
      (tfTransfigureIdx? gMRes mp).isNone &&
      (let gTurnUp := Idle.settle (mustApply (mustApply gMRes ⟨0⟩ (.activate mp.id 0)) ⟨0⟩ .pay) 20
       let upObj := gTurnUp.object! mp.id
       !upObj.status.faceDown &&
       gTurnUp.hasTransfigure upObj &&
       match tfTransfigureIdx? gTurnUp upObj with
       | some mIdx =>
         onBattlefield
           (tfPickSearchByName (passBoth (tfActivateManaOnlyToStack gTurnUp ⟨0⟩ mp.id mIdx)) ⟨0⟩ "Giant Transfigure Test")
           "Giant Transfigure Test"
       | none => false)
    | none => false
  removalsOk && timestampsOk && cantHaveOk && depOk && predBeforeOk && predAfterOk && morphOk

/-! ### 6. Multiplayer (3-Player FFA & Two-Headed Giant) & `Game.replayEvents` Determinism -/

#guard
  -- (i) 3-player FFA: active player activates Transfigure -> both opponents get priority;
  -- resolving puts MV-4 creature onto battlefield; conceding mid-stack removes ability cleanly (CR 800.4a)!
  let g3p0 := skipTo miniThreePlayer .precombatMain 40
  let ap3 := g3p0.activePlayer
  let (g3p1, fw3Id) := tfAddPerm
    (addToLibraryTop (emptyLibrary (tfEveryColor g3p0 ap3 6) ap3) tfCreatureMv4A ap3)
    tfFleshwrither ap3 (sick := false)
  let idx3 := (tfTransfigureIdx? g3p1 (g3p1.object! fw3Id)).get!
  let g3pStack := tfActivateManaOnlyToStack g3p1 ap3 fw3Id idx3
  let g3pSearch := tfPassToSearch g3pStack 6
  let g3pDone := tfPickSearchByName g3pSearch ap3 "Goliath Transfigure Test"
  let g3pConcede := Idle.settle (mustApply g3pStack ap3 .concede) 20
  let threePlayerOk :=
    g3pStack.stack.size == 1 &&
    onBattlefield g3pDone "Goliath Transfigure Test" &&
    !g3pConcede.over &&
    !g3pConcede.stillInGame ap3 &&
    g3pConcede.stack.isEmpty
  -- (ii) Two-Headed Giant (CR 810.5): per-head control, mana, & library isolation!
  let g2h0 := skipTo miniTwoHeadedGiant .precombatMain 40
  let p0 := g2h0.activePlayer
  let mate := (g2h0.livingPlayers.find? fun pl => pl.id != p0 && g2h0.areTeammates p0 pl.id).get!.id
  let opp := (g2h0.livingOpponents p0)[0]!.id
  let g2hLibs :=
    addToLibraryTop (addToLibraryTop (emptyLibrary (emptyLibrary g2h0 p0) mate) tfCreatureMv4A p0)
      tfCreatureMv4B mate
  let (g2h1, p0FwId) := tfAddPerm (tfEveryColor g2hLibs p0 6) tfFleshwrither p0 (sick := false)
  let (g2h2, oppFwId) := tfAddPerm (tfEveryColor g2h1 opp 6) tfFleshwrither opp (sick := false)
  let p0Idx := (tfTransfigureIdx? g2h2 (g2h2.object! p0FwId)).get!
  let oppIdx := (tfTransfigureIdx? g2h2 (g2h2.object! oppFwId)).get!
  let g2hMatePrio := mustApply g2h2 p0 .pass
  let g2hStack := tfActivateManaOnlyToStack g2h2 p0 p0FwId p0Idx
  let g2hSearch := tfPassToSearch g2hStack 8
  let g2hRes := tfPickSearchByName g2hSearch p0 "Goliath Transfigure Test"
  let twoHgOk :=
    !(g2hMatePrio.activateAbility mate p0FwId p0Idx).isOk &&
    !(g2h2.activateAbility opp oppFwId oppIdx).isOk &&
    tfSearchCandidateNames g2hSearch == #["Goliath Transfigure Test"] &&
    onBattlefield g2hRes "Goliath Transfigure Test" &&
    !onBattlefield g2hRes "Etb Beast Transfigure Test"
  -- (iii) `Game.replayEvents` determinism across full Transfigure activation + search + ETB + shuffle!
  let (gRep0, repFwId) := tfAddPerm
    (addToLibraryTop (tfEveryColor tfMain ⟨0⟩ 6) tfCreatureMv4B ⟨0⟩)
    tfFleshwrither ⟨0⟩ (sick := true)
  let repIdx := (tfTransfigureIdx? gRep0 (gRep0.object! repFwId)).get!
  let gRepSearch := passBoth (tfActivateManaOnlyToStack gRep0 ⟨0⟩ repFwId repIdx)
  let gRepEnd := tfPickSearchByName gRepSearch ⟨0⟩ "Etb Beast Transfigure Test"
  let replayed := Game.replayEvents gRepEnd.events
  let replayOk :=
    replayed == gRepEnd &&
    !onBattlefield replayed "Fleshwrither" &&
    tfInGraveyard replayed ⟨0⟩ "Fleshwrither" &&
    onBattlefield replayed "Etb Beast Transfigure Test" &&
    tfLife replayed ⟨0⟩ == 23
  threePlayerOk && twoHgOk && replayOk

end Mtg.Engine.Tests
