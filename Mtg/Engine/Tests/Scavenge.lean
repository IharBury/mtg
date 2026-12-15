import Mtg.Engine.Catalog
import Mtg.Engine.Game
import Mtg.Engine.Tests.Common

/-!
# Scavenge (CR 702.97)

End-to-end parser, canonical `ToOracle` round-trip, and runtime gameplay tests
covering every aspect of **CR 702.97** (sole subrule **CR 702.97a**):

1. **Parser, AST, `HasTextChange`, CR 903.4 Color Identity, Negative Parse Guards,
   Explicit CR 702.97a Wording & Canonical `ToOracle` Round-Trips**:
   - Official Gatherer Scavenge cards (*Slitherhead*, *Deadbridge Goliath*, *Dreg Mangler*,
     *Sluiceway Scorpion*, *Drudge Beetle*, *Terrus Wurm*, *Zanikev Locust*, *Golgari Decoy*,
     *Korozda Monitor*), *Varolz, the Scar-Striped*, *Boneyard Wurm*, and *Force of Savagery*
   - Synthetic costs (`{0}`, `{X}{G}`, hybrid `{B/G}`, Phyrexian `{G/P}`, snow `{S}`, life,
     discard, mixed mana + discard, sacrifice Goblin, tap creature, mill, exile another graveyard
     card, put graveyard card on bottom of library, color-word discard), dual distinct Scavenge
     instances, explicit printed coexistence, static/plural/temporary equal-to-mana-cost and
     fixed-cost graveyard grants, `Max speed — Scavenge {1}{G}`, `loseKeywords`, `cantHaveKeywords`,
     and `"with"` / `"without scavenge"` predicates
   - Verbatim CR 702.97a expanded text (`"the power of the card you exiled"` and `"this card's power"`),
     CR 903.4 `Deck.keywordColors`, CR 612.2 `HasTextChange` (mana-symbol immunity vs. non-mana
     color/subtype rewriting), negative parse guards, and `KeywordAbility.expand` invariants
2. **Core CR 702.97a Gameplay, CR 307.5 Sorcery Timing, Zone/Owner Exclusivity & Targeting**:
   - *Deadbridge Goliath* (5 counters), *Slitherhead* (`{0}` -> 1 counter), *Dreg Mangler* (3),
     *Sluiceway Scorpion* (2); immediate self-exile as cost before priority (opponent cannot
     exile in response); leaves-your-graveyard trigger on cost payment; non-spell behavior
     (no Prowess / cast triggers, works under *Silence*)
   - Strict CR 307.5 sorcery timing (precombat & postcombat main empty stack only; rejected in
     upkeep, draw, combat, end step, opponent's turn, and non-empty stack)
   - Strict graveyard-only & owner-only exclusivity (CR 702.97a / 113.6b,m / 109.5: rejected on
     battlefield, hand, exile, library, stack, and opponent's graveyard)
   - Targeting legality (own & opponent's creatures incl. CR 700.13 crime & CR 702.21a Ward,
     empty-board / noncreature / uncrewed Vehicle rejection, Shroud CR 702.18a, opponent's
     Hexproof CR 702.11b, and CR 702.16b Protection from the exiled card's color vs. colorless bypass)
3. **LKI Power Edge Cases, CDAs, Special Card Layouts, Stack Copying, *Stifle* & CR 608.2b Fizzle**:
   - 0-power creature (legal target required, card exiled, 0 counters, no CR 122.6 / *Hardened Scales*
     trigger or replacement); negative-power creature (CR 107.1b -> 0 counters, existing counters preserved)
   - Layer 7a `*/*` CDA in graveyard (*Boneyard Wurm* counting itself before exile, LKI locked in
     even if opponent exiles other graveyard creatures in response; `Scavenge—Mill two cards.`
     following CR 601.2h / 602.2b by exiling self in phase 1 before phase-2 mill so LKI stays 1;
     and phase-1 `Scavenge—Discard a card.` discarding a creature card before self-exile so LKI
     rises from 1 to 2)
   - Transforming DFC front-face power (CR 712.8a), Adventurer normal-face power (CR 716.4),
     Vehicle printed power vs. plain Artifact/Instant no-PT (CR 208.3)
   - Stack-copied Scavenge ability preserving LKI power; *Stifle* countering (card stays exiled);
     CR 608.2b target fizzle (destroy, bounce, exile, blink CR 400.7, phase-out CR 702.26b,
     and gaining Protection from the exiled card's color in response)
4. ***Varolz, the Scar-Striped* & Equal-to-Mana-Cost Grants**:
   - *Death's Shadow* (`{B}` -> 13 counters), *Force of Savagery* (`{2}{G}` -> 8 counters),
     `{X}{G}` -> `{G}` and all-`{X}` -> `{0}` (CR 107.3g–h), no-mana-cost *Dryad Arbor* unpayable
     (CR 118.6 / 202.1b), noncreature & Vehicle exclusion, printed Scavenge + Varolz yielding two
     distinct Scavenge abilities, Varolz leaving / losing abilities (*Dress Down*) while stacked
     Scavenge still resolves (CR 113.7a), opponent's graveyard unaffected, plural static grant,
     and temporary until-EOT grant with CR 514.2 cleanup expiry
5. **Non-Mana & Mixed Costs, CR 118.3 Disjointness & Conflict Guards, Reversal, Counter Replacements
   & Locks/Reductions**:
   - Life, discard, mixed mana + discard, sacrifice Goblin, tap creature, mill (incl. CR 701.17b
     short library rejection), and `{X}{G}` printed Scavenge cost (paying `X = 2` still puts power)
   - CR 118.3 graveyard self-exile disjointness (`Scavenge—Exile a card from your graveyard.` and
     `Put a card from your graveyard on the bottom of your library`: succeed with another card,
     rejected when Scavenge card is sole graveyard card)
   - CR 118.3 fail-closed conflict guards (duplicate self-exile, self-exile + return-self, `{T}`,
     sacrifice-self, discard-self, `{Q}`), CR 602.2 / 734.1 proposal reversal
   - Counter replacements & SBAs (*Corpsejack Menace* / *Doubling Season*, *Hardened Scales*,
     non-commuting CR 616.1 interactive choice, *Solemnity* CR 101.2, CR 122.6 trigger,
     CR 704.5q annihilation)
   - *Pithing Needle* (CR 602.5), Split Second (CR 702.61a), *Training Grounds* non-reduction
     (CR 109.2) vs. graveyard-scoped cost reduction, *Necrotic Ooze* copying onto battlefield
     (rejected activation per CR 702.97a / 113.6b,m), and *Rest in Peace*
6. **CR 613 Layers 1a/3/6, Face-Down Morph Masking, Multiplayer (3P FFA & 2HG) & `replayEvents`**:
   - *Clone* battlefield copy (CR 707.2), CR 612.2 Layer-3 non-mana cost text change,
     static & Emblem graveyard grants, `Max speed — Scavenge {1}{G}` (CR 702.178b graveyard &
     battlefield only at speed 4, not hand/exile/library or speed 3), `loseAllAbilities`,
     wildcard & selective `loseKeywords`, CR 613.7a timestamps, CR 101.2 `cantHaveKeywords`,
     CR 613.8 dependencies, `"with"` / `"without scavenge"` predicates, `"no abilities"` exclusion,
     and Morph masking (CR 708.2a / 708.8)
   - 3-player FFA (incl. CR 800.4a departure), Two-Headed Giant per-head graveyard/mana isolation
     (CR 702.97a / 109.5 / 810.5) & targeting a teammate's Hexproof creature (CR 702.11b / 102.3),
     and `Game.replayEvents` determinism
-/

namespace Mtg.Engine.Tests.Scavenge

open Mtg.Engine
open Mtg.Engine.Catalog
open Mtg.Engine.Tests

private def scMain : Game :=
  emptyHand (emptyHand (skipTo started .precombatMain 40) ⟨0⟩) ⟨1⟩

private def scEveryColor (g : Game) (p : PlayerId) (n : Nat) : Game :=
  [Color.white, .blue, .black, .red, .green].foldl (fun acc c => withMana acc p c n) g

private def scRoundtripOk (c : CardDef) : Bool :=
  c.modellingError?.isNone &&
    match parseOracleCard c.renderFullOracle with
    | .ok c2 => c2 == c
    | .error _ => false

private def scAddPerm (g : Game) (card : CardDef) (owner : PlayerId)
    (controller : PlayerId := owner) : Game × ObjectId :=
  let (g1, obj) := g.allocObject card owner .battlefield (some controller)
    (status := { summoningSick := false })
  (g1, obj.id)

private def scAddGy (g : Game) (card : CardDef) (owner : PlayerId) : Game × ObjectId :=
  let (g1, obj) := g.allocObject card owner (.graveyard owner) none
  (g1, obj.id)

private def scInExile (g : Game) (name : String) : Bool :=
  g.objects.any (fun o => o.zone == .exile && o.name == name)

private def scInHand (g : Game) (p : PlayerId) (name : String) : Bool :=
  (g.handObjects p).any (fun o => o.name == name)

private def scInGy (g : Game) (p : PlayerId) (name : String) : Bool :=
  g.objects.any (fun o => o.zone == .graveyard p && o.name == name)

private def scInLibrary (g : Game) (p : PlayerId) (name : String) : Bool :=
  g.objects.any (fun o => o.zone == .library p && o.name == name)

private def scClearLibrary (g : Game) (p : PlayerId) : Game :=
  (g.player p).library.foldl (fun acc id => (acc.move id .exile none).1) g

private def scAdvanceToStep (g : Game) (p : PlayerId) (targetStep : Step) : Game :=
  let rec go (g : Game) : Nat → Game
    | 0 => g
    | n + 1 =>
      if g.step == targetStep && g.activePlayer == p && g.priority == p && g.pending == .none then g
      else go (applyIdle g) n
  go g 100

private def scNextMainOf (g : Game) (p : PlayerId) : Game :=
  let rec go (g : Game) : Nat → Game
    | 0 => g
    | n + 1 =>
      let g' := applyIdle g
      if g'.step == .precombatMain && g'.activePlayer == p && g'.priority == p && g'.pending == .none then
        g'
      else go g' n
  go g 100

private def scResolveDeclining (g : Game) : Game :=
  let rec go (g : Game) : Nat → Game
    | 0 => g
    | n + 1 =>
      if g.stack.isEmpty && g.pending == .none then g
      else match g.pending with
        | .resolutionChoice p _ => go (mustApply g p .decline) n
        | .payWard p .. => go (mustApply g p .decline) n
        | _ => go (applyIdle g) n
  go g 40

private def scResolveAccepting (g : Game) : Game :=
  let rec go (g : Game) : Nat → Game
    | 0 => g
    | n + 1 =>
      if g.stack.isEmpty && g.pending == .none then g
      else match g.pending with
        | .resolutionChoice p _ => go (mustApply g p .accept) n
        | .payWard p .. => go (mustApply g p .payGeneric) n
        | .activateManaAbilities p => go (mustApply g p .pay) n
        | _ => go (applyIdle g) n
  go g 40

private def scIdx? (g : Game) (o : GameObject) : Option Nat :=
  (g.activatedAbilitiesOf o).findIdx? (·.isScavenge)

private def scActivateToStack (g : Game) (p : PlayerId) (srcId : ObjectId) (abIdx : Nat)
    (targetId : ObjectId) : Game :=
  let g1 := mustApply g p (.activate srcId abIdx)
  let g2 := mustApply g1 p (.target (.permanent targetId))
  match g2.pending with
  | .activateManaAbilities q => mustApply g2 q .pay
  | _ => g2

private def scActivateXToStack (g : Game) (p : PlayerId) (srcId : ObjectId) (abIdx : Nat)
    (xVal : Nat) (targetId : ObjectId) : Game :=
  let g1 := mustApply g p (.activate srcId abIdx)
  let g2 := mustApply g1 p (.chooseX xVal)
  let g3 := mustApply g2 p (.target (.permanent targetId))
  match g3.pending with
  | .activateManaAbilities q => mustApply g3 q .pay
  | _ => g3

-- ============================================================================
-- Official Gatherer Scavenge Fixtures & Supporting Test Cards
-- ============================================================================

private def scSlitherhead : CardDef :=
  fromOracle [
    "Slitherhead Scavenge Test", "{B/G}", "Creature — Plant Zombie", "1/1",
    "Scavenge {0} ({0}, Exile this card from your graveyard: Put a number of +1/+1 counters equal to this card's power on target creature. Scavenge only as a sorcery.)"
  ]

private def scDeadbridgeGoliath : CardDef :=
  fromOracle [
    "Deadbridge Goliath Scavenge Test", "{2}{G}{G}", "Creature — Insect", "5/5",
    "Scavenge {4}{G}{G} ({4}{G}{G}, Exile this card from your graveyard: Put a number of +1/+1 counters equal to this card's power on target creature. Scavenge only as a sorcery.)"
  ]

private def scDregMangler : CardDef :=
  fromOracle [
    "Dreg Mangler Scavenge Test", "{1}{B}{G}", "Creature — Plant Zombie", "3/3",
    "Haste",
    "Scavenge {3}{B}{G} ({3}{B}{G}, Exile this card from your graveyard: Put a number of +1/+1 counters equal to this card's power on target creature. Scavenge only as a sorcery.)"
  ]

private def scSluicewayScorpion : CardDef :=
  fromOracle [
    "Sluiceway Scorpion Scavenge Test", "{2}{B}{G}", "Creature — Scorpion", "2/2",
    "Deathtouch",
    "Scavenge {1}{B}{G} ({1}{B}{G}, Exile this card from your graveyard: Put a number of +1/+1 counters equal to this card's power on target creature. Scavenge only as a sorcery.)"
  ]

private def scDrudgeBeetle : CardDef :=
  fromOracle [
    "Drudge Beetle Scavenge Test", "{1}{G}", "Creature — Insect", "2/2",
    "Scavenge {5}{G} ({5}{G}, Exile this card from your graveyard: Put a number of +1/+1 counters equal to this card's power on target creature. Scavenge only as a sorcery.)"
  ]

private def scTerrusWurm : CardDef :=
  fromOracle [
    "Terrus Wurm Scavenge Test", "{6}{B}", "Creature — Zombie Wurm", "5/5",
    "Scavenge {6}{B} ({6}{B}, Exile this card from your graveyard: Put a number of +1/+1 counters equal to this card's power on target creature. Scavenge only as a sorcery.)"
  ]

private def scZanikevLocust : CardDef :=
  fromOracle [
    "Zanikev Locust Scavenge Test", "{5}{B}", "Creature — Insect", "3/3",
    "Flying",
    "Scavenge {2}{B}{B} ({2}{B}{B}, Exile this card from your graveyard: Put a number of +1/+1 counters equal to this card's power on target creature. Scavenge only as a sorcery.)"
  ]

private def scGolgariDecoy : CardDef :=
  fromOracle [
    "Golgari Decoy Scavenge Test", "{3}{G}", "Creature — Elf Rogue", "2/2",
    "All creatures able to block this creature do so.",
    "Scavenge {3}{G}{G} ({3}{G}{G}, Exile this card from your graveyard: Put a number of +1/+1 counters equal to this card's power on target creature. Scavenge only as a sorcery.)"
  ]

private def scKorozdaMonitor : CardDef :=
  fromOracle [
    "Korozda Monitor Scavenge Test", "{2}{G}{G}", "Creature — Lizard", "3/3",
    "Trample",
    "Scavenge {5}{G}{G} ({5}{G}{G}, Exile this card from your graveyard: Put a number of +1/+1 counters equal to this card's power on target creature. Scavenge only as a sorcery.)"
  ]

private def scVarolz : CardDef :=
  fromOracle [
    "Varolz, the Scar-Striped", "{1}{B}{G}", "Legendary Creature — Troll Warrior", "2/2",
    "Each creature card in your graveyard has scavenge. The scavenge cost is equal to its mana cost. (Exile a creature card from your graveyard and pay its mana cost: Put a number of +1/+1 counters equal to that card's power on target creature. Scavenge only as a sorcery.)",
    "Sacrifice another creature: Regenerate Varolz."
  ]

private def scVarolzPlural : CardDef :=
  fromOracle [
    "Plural Scavenge Granter Test", "{2}{B}{G}", "Enchantment",
    "Creature cards in your graveyard have scavenge. The scavenge cost is equal to their mana costs."
  ]

private def scStaticFixedGrant : CardDef :=
  fromOracle [
    "Fixed Scavenge Granter Test", "{2}{G}", "Enchantment",
    "Each creature card in your graveyard has scavenge {2}{G}."
  ]

private def scTempEqualGrantSpell : CardDef :=
  fromOracle [
    "Temp Varolz Grant Spell Test", "{B}{G}", "Sorcery",
    "Target creature card in your graveyard gains scavenge until end of turn. The scavenge cost is equal to its mana cost."
  ]

private def scTempFixedGrantSpell : CardDef :=
  fromOracle [
    "Temp Fixed Scavenge Spell Test", "{1}{G}", "Sorcery",
    "Target creature card in your graveyard gains scavenge {1}{G} until end of turn."
  ]

private def scExplicitVerbatim : CardDef :=
  fromOracle [
    "Explicit CR 702.97a Scavenge Test", "{2}{G}", "Creature — Insect", "4/4",
    "{2}{G}, Exile this card from your graveyard: Put a number of +1/+1 counters equal to the power of the card you exiled on target creature. Activate only as a sorcery."
  ]

private def scExplicitThisPower : CardDef :=
  fromOracle [
    "Explicit This Power Scavenge Test", "{2}{G}", "Creature — Insect", "4/4",
    "{2}{G}, Exile this card from your graveyard: Put a number of +1/+1 counters equal to this card's power on target creature. Activate only as a sorcery."
  ]

private def scBoneyardWurm : CardDef :=
  fromOracle [
    "Boneyard Wurm", "{1}{G}", "Creature — Wurm", "*/*",
    "Boneyard Wurm's power and toughness are each equal to the number of creature cards in your graveyard."
  ]

private def scBoneyardMillScavenge : CardDef :=
  fromOracle [
    "Milling Wurm Scavenge Test", "{1}{G}", "Creature — Wurm", "*/*",
    "This creature's power and toughness are each equal to the number of creature cards in your graveyard.",
    "Scavenge—Mill two cards."
  ]

private def scBoneyardDiscardScavenge : CardDef :=
  fromOracle [
    "Discarding Wurm Scavenge Test", "{1}{G}", "Creature — Wurm", "*/*",
    "This creature's power and toughness are each equal to the number of creature cards in your graveyard.",
    "Scavenge—Discard a card."
  ]

private def scDeathsShadow : CardDef :=
  fromOracle [
    "Death's Shadow Scavenge Test", "{B}", "Creature — Avatar", "13/13",
    "Death's Shadow Scavenge Test gets -X/-X, where X is your life total."
  ]

private def scForceOfSavagery : CardDef :=
  fromOracle [
    "Force of Savagery Scavenge Test", "{2}{G}", "Creature — Elemental", "8/0",
    "Trample"
  ]

private def scHydraXG : CardDef :=
  fromOracle [
    "Hydra XG Scavenge Test", "{X}{G}", "Creature — Hydra", "4/4"
  ]

private def scAllXCreature : CardDef :=
  fromOracle [
    "All X Scavenge Test", "{X}", "Artifact Creature — Construct", "2/2"
  ]

private def scDryadArbor : CardDef :=
  fromOracle [
    "Dryad Arbor Scavenge Test", "Land Creature — Forest Dryad", "1/1",
    "Color indicator: Green"
  ]

private def scColorlessGolem : CardDef :=
  fromOracle [
    "Colorless Scavenge Golem Test", "{3}", "Artifact Creature — Golem", "3/3",
    "Scavenge {2}{B}{G}"
  ]

private def scColorlessFree : CardDef :=
  fromOracle [
    "Colorless Free Scavenge Test", "{2}", "Artifact Creature — Construct", "2/2",
    "Scavenge {1}"
  ]

private def scZeroPower : CardDef :=
  fromOracle [
    "Zero Power Scavenge Test", "{1}{G}", "Creature — Plant", "0/3",
    "Scavenge {1}{G}"
  ]

private def scNegPower : CardDef :=
  { (fromOracle [
      "Negative Power Scavenge Test", "{1}{B}", "Creature — Shade", "0/3",
      "Scavenge {1}{B}"
    ]) with
    power := some (.fixed (-2)) }

private def scDfcFront : CardDef :=
  fromOracle [
    "Front Insect Scavenge Test", "{1}{G}", "Creature — Insect", "2/2",
    "Scavenge {1}{G}",
    "//",
    "Back Horror Scavenge Test", "Creature — Horror", "6/6",
    "Color indicator: Black"
  ]

private def scAdvCreature : CardDef :=
  fromOracle [
    "Adventurer Scavenge Test", "{2}{G}", "Creature — Elf", "4/3",
    "Scavenge {2}{G}",
    "//ADV//",
    "Small Blessing Scavenge Test", "{G}", "Instant — Adventure",
    "You gain 1 life."
  ]

private def scVehicleWithScavenge : CardDef :=
  fromOracle [
    "Vehicle Scavenge Test", "{2}", "Artifact — Vehicle", "4/4",
    "Crew 2",
    "Scavenge {2}"
  ]

private def scVehiclePlain : CardDef :=
  fromOracle [
    "Plain Vehicle Scavenge Test", "{2}", "Artifact — Vehicle", "4/4",
    "Crew 2"
  ]

private def scArtifactWithScavenge : CardDef :=
  fromOracle [
    "Artifact Scavenge Test", "{2}", "Artifact",
    "Scavenge {1}"
  ]

private def scInstantWithScavenge : CardDef :=
  fromOracle [
    "Instant Scavenge Test", "{G}", "Instant",
    "You gain 1 life.",
    "Scavenge {1}"
  ]

-- Synthetic cost variants
private def scHybridCost : CardDef :=
  fromOracle [
    "Hybrid Cost Scavenge Test", "{2}", "Creature — Insect", "2/2",
    "Scavenge {B/G}"
  ]

private def scPhyrexianCost : CardDef :=
  fromOracle [
    "Phyrexian Cost Scavenge Test", "{2}", "Creature — Insect", "2/2",
    "Scavenge {G/P}"
  ]

private def scSnowCost : CardDef :=
  fromOracle [
    "Snow Cost Scavenge Test", "{2}", "Snow Creature — Insect", "2/2",
    "Scavenge {S}"
  ]

private def scPrintedXCost : CardDef :=
  fromOracle [
    "X Cost Scavenge Test", "{2}{G}", "Creature — Insect", "4/4",
    "Scavenge {X}{G}"
  ]

private def scPayLifeCost : CardDef :=
  fromOracle [
    "Pay Life Scavenge Test", "{1}{B}", "Creature — Zombie", "3/2",
    "Scavenge—Pay 2 life."
  ]

private def scDiscardCost : CardDef :=
  fromOracle [
    "Discard Scavenge Test", "{1}{B}", "Creature — Zombie", "3/2",
    "Scavenge—Discard a card."
  ]

private def scMixedManaDiscardCost : CardDef :=
  fromOracle [
    "Mixed Discard Scavenge Test", "{2}{B}", "Creature — Zombie", "3/2",
    "Scavenge—{1}{B}, Discard a card."
  ]

private def scDiscardWhiteCost : CardDef :=
  fromOracle [
    "White Discard Scavenge Test", "{1}{W}", "Creature — Spirit", "2/2",
    "Scavenge—Discard a white card."
  ]

private def scSacGoblinCost : CardDef :=
  fromOracle [
    "Sac Goblin Scavenge Test", "{1}{R}", "Creature — Goblin", "3/1",
    "Scavenge—Sacrifice a Goblin."
  ]

private def scTapCreatureCost : CardDef :=
  fromOracle [
    "Tap Creature Scavenge Test", "{1}{G}", "Creature — Elf", "2/2",
    "Scavenge—Tap an untapped creature you control."
  ]

private def scMillTwoCost : CardDef :=
  fromOracle [
    "Mill Two Scavenge Test", "{1}{B}", "Creature — Zombie", "3/3",
    "Scavenge—Mill two cards."
  ]

private def scExileOtherGyCost : CardDef :=
  fromOracle [
    "Exile Other Gy Scavenge Test", "{1}{B}", "Creature — Zombie", "3/3",
    "Scavenge—Exile a card from your graveyard."
  ]

private def scPutBottomGyCost : CardDef :=
  { (fromOracle [
      "Put Bottom Gy Scavenge Test", "{1}{G}", "Creature — Insect", "2/2"
    ]) with
    keywords := #[Keyword.scavenge (CostSpec.ofItem
      (.putOnLibrary (.exact 1) .yourGraveyard (.filter .anyObject) .bottom))] }

private def scDualDistinct : CardDef :=
  fromOracle [
    "Dual Scavenge Test", "{2}{G}", "Creature — Insect", "3/3",
    "Scavenge {1}{G}",
    "Scavenge {2}{B}"
  ]

private def scCoexistExplicit : CardDef :=
  fromOracle [
    "Coexist Scavenge Test", "{2}{G}", "Creature — Insect", "2/2",
    "{1}{G}: You gain 1 life.",
    "Scavenge {2}{G}"
  ]

-- CR 118.3 fail-closed conflict fixtures
private def scConflictDupSelfExile : CardDef :=
  fromOracle [
    "Dup Self Exile Scavenge Test", "{1}{B}", "Creature — Zombie", "2/2",
    "Scavenge—Exile this card from your graveyard."
  ]

private def scConflictReturnSelf : CardDef :=
  fromOracle [
    "Return Self Scavenge Test", "{1}{B}", "Creature — Zombie", "2/2",
    "Scavenge—Return this permanent to its owner's hand."
  ]

private def scConflictTapSelf : CardDef :=
  fromOracle [
    "Tap Self Scavenge Test", "{1}{B}", "Creature — Zombie", "2/2",
    "Scavenge—{T}."
  ]

private def scConflictSacSelf : CardDef :=
  fromOracle [
    "Sac Self Scavenge Test", "{1}{B}", "Creature — Zombie", "2/2",
    "Scavenge—Sacrifice this permanent."
  ]

private def scConflictDiscardSelf : CardDef :=
  fromOracle [
    "Discard Self Scavenge Test", "{1}{B}", "Creature — Zombie", "2/2",
    "Scavenge—Discard this card."
  ]

private def scConflictUntapQ : CardDef :=
  fromOracle [
    "Untap Q Scavenge Test", "{1}{B}", "Creature — Zombie", "2/2",
    "Scavenge—{Q}."
  ]

-- Supporting battlefield / spell / Layer 6 fixtures
private def scBear : CardDef :=
  fromOracle ["Bear Scavenge Test", "{1}{G}", "Creature — Bear", "2/2"]

private def scGoblin : CardDef :=
  fromOracle ["Goblin Scavenge Test", "{R}", "Creature — Goblin", "1/1"]

private def scBlueDummy : CardDef :=
  fromOracle ["Blue Squire Scavenge Test", "{U}", "Creature — Human", "1/1"]

private def scShroudBear : CardDef :=
  fromOracle ["Shroud Bear Scavenge Test", "{1}{G}", "Creature — Bear", "2/2", "Shroud"]

private def scHexproofBear : CardDef :=
  fromOracle ["Hexproof Bear Scavenge Test", "{1}{G}", "Creature — Bear", "2/2", "Hexproof"]

private def scProGreenBear : CardDef :=
  fromOracle ["Pro Green Bear Scavenge Test", "{1}{W}", "Creature — Knight", "2/2", "Protection from green"]

private def scWardBear : CardDef :=
  fromOracle ["Ward Bear Scavenge Test", "{1}{W}", "Creature — Bear", "2/2", "Ward {2}"]

private def scCrimeWatcher : CardDef :=
  fromOracle [
    "Crime Watcher Scavenge Test", "{1}{B}", "Enchantment",
    "Whenever you commit a crime, you gain 1 life."
  ]

private def scLeaveGyWatcher : CardDef :=
  fromOracle [
    "Leave Gy Watcher Scavenge Test", "{1}{B}", "Enchantment",
    "Whenever one or more cards leave your graveyard, you gain 2 life."
  ]

private def scCounterWatcher : CardDef :=
  fromOracle [
    "Counter Watcher Scavenge Test", "{1}{G}", "Enchantment",
    "Whenever one or more +1/+1 counters are put on a creature you control, you gain 2 life."
  ]

private def scProwessMonk : CardDef :=
  fromOracle ["Prowess Monk Scavenge Test", "{U}", "Creature — Monk", "1/1", "Prowess"]

private def scSilenceSpell : CardDef :=
  fromOracle [
    "Silence Scavenge Test", "{W}", "Instant",
    "Your opponents can't cast spells this turn."
  ]

private def scCremate : CardDef :=
  fromOracle [
    "Cremate Scavenge Test", "{B}", "Instant",
    "Exile target card from a graveyard."
  ]

private def scStifle : CardDef :=
  fromOracle [
    "Stifle Scavenge Test", "{U}", "Instant",
    "Counter target activated or triggered ability."
  ]

private def scMurder : CardDef :=
  fromOracle [
    "Murder Scavenge Test", "{1}{B}{B}", "Instant",
    "Destroy target creature."
  ]

private def scUnsummon : CardDef :=
  fromOracle [
    "Unsummon Scavenge Test", "{U}", "Instant",
    "Return target creature to its owner's hand."
  ]

private def scSwordsExile : CardDef :=
  fromOracle [
    "Exile Creature Scavenge Test", "{W}", "Instant",
    "Exile target creature."
  ]

private def scBlinkSpell : CardDef :=
  fromOracle [
    "Blink Scavenge Test", "{W}", "Instant",
    "Exile target creature you control, then return it to the battlefield under its owner's control."
  ]

private def scPhaseOutSpell : CardDef :=
  fromOracle [
    "Phase Out Scavenge Test", "{U}", "Instant",
    "Target creature phases out."
  ]

private def scGrantProGreenSpell : CardDef :=
  fromOracle [
    "Grant Pro Green Scavenge Test", "{W}", "Instant",
    "Target creature gains protection from green until end of turn."
  ]

private def scCopyActivatedSpell : CardDef :=
  fromOracle [
    "Rings Copy Scavenge Test", "{1}{U}", "Instant",
    "Copy target activated or triggered ability. You may choose new targets for the copy."
  ]

private def scCorpsejackMenace : CardDef :=
  fromOracle [
    "Corpsejack Menace Scavenge Test", "{2}{B}{G}", "Creature — Fungus", "4/4",
    "If one or more +1/+1 counters would be put on a creature you control, twice that many +1/+1 counters are put on it instead."
  ]

private def scHardenedScales : CardDef :=
  fromOracle [
    "Hardened Scales Scavenge Test", "{G}", "Enchantment",
    "If one or more +1/+1 counters would be put on a creature you control, that many plus one +1/+1 counters are put on it instead."
  ]

private def scDoublingSeason : CardDef :=
  fromOracle [
    "Doubling Season Scavenge Test", "{4}{G}", "Enchantment",
    "If an effect would put one or more counters on a permanent you control, it puts twice that many of those counters on that permanent instead."
  ]

private def scNoCountersAura : CardDef :=
  { name := "Solemnity Aura Scavenge Test"
    manaCost := ManaCost.ofGenericAndColor 2 .white
    types := #[.enchantment]
    subtypes := #[.aura]
    staticAbilities := #[
      .ruleModifying none (.game (.cantHaveCountersPutOn .enchantedPermanent none))] }

private def scDressDown : CardDef :=
  fromOracle [
    "Dress Down Scavenge Test", "{1}{U}", "Enchantment",
    "Creatures lose all abilities."
  ]

private def scSplitSecondSpell : CardDef :=
  fromOracle [
    "Split Second Scavenge Test", "{U}", "Instant",
    "Split second",
    "You gain 1 life."
  ]

private def scTrainingGrounds : CardDef :=
  fromOracle [
    "Training Grounds Scavenge Test", "{U}", "Enchantment",
    "Activated abilities of creatures you control cost {2} less to activate. This effect can't reduce the mana in that cost to less than one mana."
  ]

private def scGyReducer : CardDef :=
  { name := "Graveyard Cost Reducer Scavenge Test"
    manaCost := ManaCost.ofGenericAndColor 2 .green
    types := #[.enchantment]
    staticAbilities := #[
      .costModifier none (.abilities .you none { zones := .yourGraveyard, pred := .anyObject })
        (.reduceGeneric (.const 1))] }

private def scNecroticOoze : CardDef :=
  { name := "Necrotic Ooze Scavenge Test"
    manaCost := ManaCost.ofGenericAndColors 2 [Color.black, Color.black]
    types := #[.creature]
    subtypes := #[.ooze]
    power := some (.fixed 4)
    toughness := some (.fixed 3)
    staticAbilities := #[
      .continuous none { zones := .battlefield, pred := .sameAs .this }
        (.copyActivatedFrom { zones := { zones := #[.graveyard], owner := .any }, pred := .hasType .creature })] }

private def scRestInPeace : CardDef :=
  fromOracle [
    "Rest in Peace Scavenge Test", "{1}{W}", "Enchantment",
    "If a card or token would be put into a graveyard from anywhere, exile it instead."
  ]

private def scPithingNeedle : CardDef :=
  fromOracle [
    "Pithing Needle Scavenge Test", "{1}", "Artifact",
    "As Pithing Needle Scavenge Test enters, choose a nonland card name.",
    "Activated abilities of sources with the chosen name can't be activated unless they're mana abilities."
  ]

private def scClone : CardDef :=
  fromOracle [
    "Clone Scavenge Test", "{3}{U}", "Creature — Shapeshifter", "0/0",
    "You may have this creature enter as a copy of any creature on the battlefield."
  ]

private def scMaxSpeedCard : CardDef :=
  fromOracle [
    "Max Speed Scavenge Test", "{2}{G}", "Creature — Insect", "3/3",
    "Max speed — Scavenge {1}{G}"
  ]

private def scStaticLoseAll : CardDef :=
  { name := "Lose All Scavenge Test"
    manaCost := ManaCost.ofGeneric 2
    types := #[.enchantment]
    staticAbilities := #[
      .continuous none { zones := .yourGraveyard, pred := .anyObject } .loseAllAbilities] }

private def scStaticLoseWildcard : CardDef :=
  { name := "Lose Wildcard Scavenge Test"
    manaCost := ManaCost.ofGeneric 2
    types := #[.enchantment]
    staticAbilities := #[
      .continuous none { zones := .yourGraveyard, pred := .anyObject }
        (.loseKeywords #[Keyword.scavenge {}])] }

private def scStaticLose1G : CardDef :=
  { name := "Lose 1G Scavenge Test"
    manaCost := ManaCost.ofGeneric 2
    types := #[.enchantment]
    staticAbilities := #[
      .continuous none { zones := .yourGraveyard, pred := .anyObject }
        (.loseKeywords #[Keyword.scavenge (CostSpec.ofMana (ManaCost.ofGenericAndColor 1 .green))])] }

private def scStaticGrant1G : CardDef :=
  { name := "Grant 1G Scavenge Test"
    manaCost := ManaCost.ofGeneric 2
    types := #[.enchantment]
    staticAbilities := #[
      .continuous none { zones := .yourGraveyard, pred := .hasType .creature }
        (.grantKeywords #[Keyword.scavenge (CostSpec.ofMana (ManaCost.ofGenericAndColor 1 .green))])] }

private def scCantHave1G : CardDef :=
  { name := "Cant Have 1G Scavenge Test"
    manaCost := ManaCost.ofGeneric 2
    types := #[.enchantment]
    staticAbilities := #[
      .ruleModifying none (.game (.cantHaveKeywords
        { zones := .battlefield, pred := .anyObject }
        #[Keyword.scavenge (CostSpec.ofMana (ManaCost.ofGenericAndColor 1 .green))]))] }

private def scStaticBfGrant : CardDef :=
  { name := "Bf Scavenge Granter Test"
    manaCost := ManaCost.ofGeneric 2
    types := #[.enchantment]
    staticAbilities := #[
      .continuous none { zones := .battlefield, pred := .hasType .creature }
        (.grantKeywords #[Keyword.scavenge (CostSpec.ofMana (ManaCost.ofGenericAndColor 1 .green))])] }

private def scDepVigilance : CardDef :=
  fromOracle [
    "Dep Vigilance Scavenge Test", "{2}{W}", "Enchantment",
    "Creatures you control with scavenge have vigilance."
  ]

private def scPredBuff : CardDef :=
  fromOracle [
    "Pred Buff Scavenge Test", "{2}{G}", "Enchantment",
    "Creatures with scavenge get +2/+0."
  ]

private def scWithoutCantBlock : CardDef :=
  fromOracle [
    "Without Cant Block Scavenge Test", "{2}{B}", "Enchantment",
    "Creatures without scavenge can't block."
  ]

private def scMorphScavenge : CardDef :=
  fromOracle [
    "Morph Scavenge Test", "{2}{G}", "Creature — Insect", "3/3",
    "Morph {2}{G}",
    "Scavenge {2}{G}"
  ]

-- ============================================================================
-- 1. Parser, AST, HasTextChange, CR 903.4 Color Identity, Negative Guards,
--    Explicit CR 702.97a Equivalence & Canonical ToOracle Round-Trips
-- ============================================================================

private def scOfficialAndCostCards : Array CardDef := #[
  scSlitherhead, scDeadbridgeGoliath, scDregMangler, scSluicewayScorpion,
  scDrudgeBeetle, scTerrusWurm, scZanikevLocust, scGolgariDecoy, scKorozdaMonitor,
  scHybridCost, scPhyrexianCost, scSnowCost, scPrintedXCost,
  scPayLifeCost, scDiscardCost, scMixedManaDiscardCost, scDiscardWhiteCost,
  scSacGoblinCost, scTapCreatureCost, scMillTwoCost, scExileOtherGyCost,
  scDualDistinct, scCoexistExplicit, scColorlessGolem, scZeroPower,
  scDfcFront, scAdvCreature, scVehicleWithScavenge, scArtifactWithScavenge,
  scInstantWithScavenge, scMorphScavenge
]

private def scGrantAndRuleCards : Array CardDef := #[
  scVarolz, scVarolzPlural, scStaticFixedGrant, scTempEqualGrantSpell,
  scTempFixedGrantSpell, scExplicitVerbatim, scExplicitThisPower,
  scBoneyardWurm, scBoneyardMillScavenge, scBoneyardDiscardScavenge, scMaxSpeedCard,
  scDepVigilance, scPredBuff, scWithoutCantBlock
]

#guard scOfficialAndCostCards.all scRoundtripOk
#guard scGrantAndRuleCards.all scRoundtripOk
#guard scOfficialAndCostCards.all (fun c => KeywordAbility.hasScavenge c.keywords)
#guard
  ParamKeywordTag.ofOracle? "scavenge" == some .scavenge &&
  KeywordTag.ofOracle? "scavenge" == some (.param .scavenge) &&
  KeywordAbility.scavengeCosts scSlitherhead.keywords == #[CostSpec.ofMana ManaCost.zero] &&
  KeywordAbility.scavengeCosts scDeadbridgeGoliath.keywords ==
    #[CostSpec.ofMana (ManaCost.ofGenericAndColors 4 [Color.green, Color.green])] &&
  KeywordAbility.scavengeCosts scDualDistinct.keywords == #[
    CostSpec.ofMana (ManaCost.ofGenericAndColor 1 .green),
    CostSpec.ofMana (ManaCost.ofGenericAndColor 2 .black)]
#guard
  -- CR 702.97a: expansion, non-cumulative, sorcery speed, graveyard-only, non-mana ability
  let cs := CostSpec.ofMana (ManaCost.ofGenericAndColor 2 .green)
  let kw := Keyword.scavenge cs
  let exp := KeywordAbility.expand kw
  !kw.isCumulative &&
  exp.activatedAbilities == #[ActivatedAbility.scavengeAbility cs] &&
  exp.staticAbilities.isEmpty && exp.triggeredAbilities.isEmpty &&
  (ActivatedAbility.scavengeAbility cs).isScavenge &&
  (ActivatedAbility.scavengeAbility cs).isSorcerySpeed &&
  (ActivatedAbility.scavengeAbility cs).isFromGraveyard &&
  !(ActivatedAbility.scavengeAbility cs).isFromHand &&
  !(ActivatedAbility.scavengeAbility cs).isManaAbility &&
  (ActivatedAbility.scavengeAbility cs).cost.exileSourceFromGraveyard
#guard
  -- CR 903.4 Commander color identity includes Scavenge colored mana symbols!
  let idColors := cardFullColorIdentity scColorlessGolem
  idColors.contains .black && idColors.contains .green &&
  !idColors.contains .white && !idColors.contains .blue && !idColors.contains .red
#guard
  -- CR 612.2 Layer 3 HasTextChange: mana symbols immune, non-mana color/subtype rewritten!
  let manaKw := scDeadbridgeGoliath.keywords[0]!
  let tcMana := HasTextChange.applyTextChanges #[.replaceColorWord .green .blue] manaKw
  let whiteKw := scDiscardWhiteCost.keywords[0]!
  let tcWhite := HasTextChange.applyTextChanges #[.replaceColorWord .white .blue] whiteKw
  let gobKw := scSacGoblinCost.keywords[0]!
  let tcGob := HasTextChange.applyTextChanges #[.replaceCreatureType .goblin .elf] gobKw
  tcMana == manaKw &&
  tcWhite != whiteKw &&
  tcGob == Keyword.scavenge (CostSpec.ofItem (.sacrifice (.exact 1) (.filter (.hasSubtype (.literal .elf))))) &&
  HasTextChange.applyTextChanges #[.replaceColorWord .green .blue]
    ContinuousModification.grantScavengeEqualManaCost == .grantScavengeEqualManaCost
#guard
  -- Negative parse guards: invalid scavenge lines must not parse cleanly
  let badLines := #["Scavenge", "Scavenge 2", "Scavenge—", "Scavenge bogus"]
  badLines.all fun ln =>
    let txt := String.intercalate "\n" ["Bad Scavenge Test", "{1}{G}", "Creature — Insect", "2/2", ln]
    match parseOracleCard txt with
    | .error _ => true
    | .ok c => !KeywordAbility.hasScavenge c.keywords && c.modellingError?.isSome
#guard
  -- Explicit verbatim CR 702.97a expanded text executes identically to keyword Scavenge
  let (g0, bearId) := scAddPerm (scEveryColor scMain ⟨0⟩ 6) scBear ⟨0⟩
  let (g1, expId) := scAddGy g0 scExplicitVerbatim ⟨0⟩
  let (g2, thisId) := scAddGy g0 scExplicitThisPower ⟨0⟩
  let g1Done := Idle.settle (scActivateToStack g1 ⟨0⟩ expId 0 bearId) 20
  let g2Done := Idle.settle (scActivateToStack g2 ⟨0⟩ thisId 0 bearId) 20
  (g1Done.object! bearId).status.plusOnePlusOne == 4 &&
  scInExile g1Done "Explicit CR 702.97a Scavenge Test" &&
  (g2Done.object! bearId).status.plusOnePlusOne == 4 &&
  scInExile g2Done "Explicit This Power Scavenge Test"

-- ============================================================================
-- 2. Core CR 702.97a Gameplay, CR 307.5 Sorcery Timing, Zone/Owner Exclusivity
--    & Targeting Legality
-- ============================================================================

#guard
  -- (i) Deadbridge Goliath (5 counters), Slitherhead ({0} -> 1), Dreg Mangler (3), Sluiceway Scorpion (2);
  --     card is exiled IMMEDIATELY as cost before priority (opponent cannot Cremate it in response!),
  --     leaves-graveyard trigger fires immediately on cost payment, Prowess does NOT trigger, and Silence
  --     does NOT block Scavenge!
  let (g0, bearId) := scAddPerm
    (addPermanent (addPermanent (addPermanent (scEveryColor (scEveryColor scMain ⟨0⟩ 10) ⟨1⟩ 4)
      scLeaveGyWatcher ⟨0⟩ ⟨0⟩) scProwessMonk ⟨0⟩ ⟨0⟩) scBear ⟨0⟩ ⟨0⟩)
    scBear ⟨0⟩
  let _ := bearId
  let targetBearId := (namedPermanent g0 "Bear Scavenge Test").id
  let (g1, golId) := scAddGy (addToHand g0 scCremate ⟨1⟩) scDeadbridgeGoliath ⟨0⟩
  let golIdx := (scIdx? g1 (g1.object! golId)).get!
  let gStack := scActivateToStack g1 ⟨0⟩ golId golIdx targetBearId
  -- While Scavenge is still on the stack: Goliath is ALREADY in exile, Leave-GY trigger queued!
  let gOppPrio := mustApply gStack ⟨0⟩ .pass
  let cremId := (handCardNamed gOppPrio ⟨1⟩ "Cremate Scavenge Test").id
  let cantCremateInResponse := !(gOppPrio.castSpell ⟨1⟩ cremId).isOk
  let gResolved := Idle.settle gStack 30
  let goliathOk :=
    scInExile gStack "Deadbridge Goliath Scavenge Test" &&
    (gStack.player ⟨0⟩).graveyard.isEmpty &&
    cantCremateInResponse &&
    (gResolved.object! targetBearId).status.plusOnePlusOne == 5 &&
    gResolved.power (gResolved.object! targetBearId) == 7 &&
    (gResolved.player ⟨0⟩).life == 22 && -- Leave-GY watcher triggered!
    gResolved.power (namedPermanent gResolved "Prowess Monk Scavenge Test") == 1 -- Prowess did NOT trigger!
  -- Slitherhead ({0} with zero mana in pool!) + Silence does not block Scavenge
  let (gSl0, slBearId) := scAddPerm (scEveryColor scMain ⟨1⟩ 2) scBear ⟨0⟩
  let gSl1 := addToHand gSl0 scSilenceSpell ⟨1⟩
  let gSl1P1 := mustApply gSl1 ⟨0⟩ .pass
  let silId := (handCardNamed gSl1P1 ⟨1⟩ "Silence Scavenge Test").id
  let gSilenced := Idle.settle (mustApply (mustApply gSl1P1 ⟨1⟩ (.cast silId)) ⟨1⟩ .pay) 20
  let (gSl2, slId) := scAddGy gSilenced scSlitherhead ⟨0⟩
  let gSlDone := Idle.settle (scActivateToStack gSl2 ⟨0⟩ slId (scIdx? gSl2 (gSl2.object! slId)).get! slBearId) 20
  -- Dreg Mangler (3) & Sluiceway Scorpion (2)
  let (gDm0, dmBearId) := scAddPerm (scEveryColor scMain ⟨0⟩ 8) scBear ⟨0⟩
  let (gDm1, dmId) := scAddGy gDm0 scDregMangler ⟨0⟩
  let gDmDone := Idle.settle (scActivateToStack gDm1 ⟨0⟩ dmId (scIdx? gDm1 (gDm1.object! dmId)).get! dmBearId) 20
  let (gSs0, ssBearId) := scAddPerm (scEveryColor scMain ⟨0⟩ 8) scBear ⟨0⟩
  let (gSs1, ssId) := scAddGy gSs0 scSluicewayScorpion ⟨0⟩
  let gSsDone := Idle.settle (scActivateToStack gSs1 ⟨0⟩ ssId (scIdx? gSs1 (gSs1.object! ssId)).get! ssBearId) 20
  goliathOk &&
  (gSlDone.object! slBearId).status.plusOnePlusOne == 1 &&
  scInExile gSlDone "Slitherhead Scavenge Test" &&
  (gDmDone.object! dmBearId).status.plusOnePlusOne == 3 &&
  (gSsDone.object! ssBearId).status.plusOnePlusOne == 2

#guard
  -- (ii) Strict CR 307.5 sorcery timing: allowed in precombat & postcombat main with empty stack;
  --      rejected in upkeep, draw, combat, end step, opponent's main phase, and non-empty stack!
  let (gBase, bearId) := scAddPerm (scEveryColor scMain ⟨0⟩ 6) scBear ⟨0⟩
  let (gBase, slId) := scAddGy gBase scSlitherhead ⟨0⟩
  let slIdx := (scIdx? gBase (gBase.object! slId)).get!
  let gPostMain := scAdvanceToStep gBase ⟨0⟩ .postcombatMain
  let gPostDone := Idle.settle (scActivateToStack gPostMain ⟨0⟩ slId slIdx bearId) 20
  let gCombat := scAdvanceToStep gBase ⟨0⟩ .beginningOfCombat
  let gEnd := scAdvanceToStep gBase ⟨0⟩ .end
  let gOppMain := scNextMainOf gBase ⟨1⟩
  let gOppUpkeep := scAdvanceToStep gBase ⟨1⟩ .upkeep
  let gOwnUpkeep := scAdvanceToStep gOppMain ⟨0⟩ .upkeep
  -- Non-empty stack in own main phase
  let gWithSpell := addToHand (scEveryColor gBase ⟨0⟩ 4) scInstantWithScavenge ⟨0⟩
  let instId := (handCardNamed gWithSpell ⟨0⟩ "Instant Scavenge Test").id
  let gNonEmptyStack := mustApply (mustApply gWithSpell ⟨0⟩ (.cast instId)) ⟨0⟩ .pay
  (gPostDone.object! bearId).status.plusOnePlusOne == 1 &&
  !(gCombat.activateAbility ⟨0⟩ slId slIdx).isOk &&
  !(gEnd.activateAbility ⟨0⟩ slId slIdx).isOk &&
  !(gOppMain.activateAbility ⟨0⟩ slId slIdx).isOk &&
  !(gOppUpkeep.activateAbility ⟨0⟩ slId slIdx).isOk &&
  !(gOwnUpkeep.activateAbility ⟨0⟩ slId slIdx).isOk &&
  !(gNonEmptyStack.activateAbility ⟨0⟩ slId slIdx).isOk

#guard
  -- (iii) Strict graveyard-only & owner-only exclusivity (CR 702.97a / 113.6b,m / 109.5):
  --       rejected on battlefield, hand, exile, library, stack, and opponent's graveyard!
  let (g0, _) := scAddPerm (scEveryColor scMain ⟨0⟩ 6) scBear ⟨0⟩
  let (gBf, bfId) := scAddPerm g0 scSlitherhead ⟨0⟩
  let gHand := addToHand g0 scSlitherhead ⟨0⟩
  let handId := (handCardNamed gHand ⟨0⟩ "Slitherhead Scavenge Test").id
  let (gEx, exObj) := g0.allocObject scSlitherhead ⟨0⟩ .exile none
  let gLib := addToLibraryTop g0 scSlitherhead ⟨0⟩
  let libId := (gLib.player ⟨0⟩).library.back!
  let gStack := mustApply (mustApply gHand ⟨0⟩ (.cast handId)) ⟨0⟩ .pay
  let stId := gStack.stack.back!.objectId
  let (gOppGy, oppGyId) := scAddGy g0 scSlitherhead ⟨1⟩
  let gOppGyP0 := scEveryColor gOppGy ⟨0⟩ 6
  let checkBlocked (g : Game) (id : ObjectId) : Bool :=
    match scIdx? g (g.object! id) with
    | some idx => !(g.activateAbility ⟨0⟩ id idx).isOk
    | none => true
  checkBlocked gBf bfId &&
  checkBlocked gHand handId &&
  checkBlocked gEx exObj.id &&
  checkBlocked gLib libId &&
  checkBlocked gStack stId &&
  !(gOppGyP0.activateAbility ⟨0⟩ oppGyId (scIdx? gOppGyP0 (gOppGyP0.object! oppGyId)).get!).isOk

#guard
  -- (iv) Targeting legality: opponent's creature (fires Crime CR 700.13 & Ward CR 702.21a pay/decline),
  --      empty board / noncreature / uncrewed Vehicle rejection, Shroud (CR 702.18a), opponent's
  --      Hexproof (CR 702.11b), and CR 702.16b Protection from exiled card's color vs. colorless bypass!
  let gEmpty := scEveryColor scMain ⟨0⟩ 8
  let (gEmpty, eSlId) := scAddGy gEmpty scSlitherhead ⟨0⟩
  let eIdx := (scIdx? gEmpty (gEmpty.object! eSlId)).get!
  let (gNonCr, _) := scAddPerm (addPermanent gEmpty scArtifactWithScavenge ⟨0⟩ ⟨0⟩) scVehiclePlain ⟨0⟩
  let (gShroud, _) := scAddPerm gEmpty scShroudBear ⟨0⟩
  let (gHexOpp, _) := scAddPerm gEmpty scHexproofBear ⟨1⟩
  let (gHexOwn, hexOwnId) := scAddPerm gEmpty scHexproofBear ⟨0⟩
  let gHexOwnDone := Idle.settle (scActivateToStack gHexOwn ⟨0⟩ eSlId eIdx hexOwnId) 20
  -- Protection from green blocks green Deadbridge Goliath, but colorless Scavenge creature bypasses!
  let (gProG, proGId) := scAddPerm (scEveryColor scMain ⟨0⟩ 10) scProGreenBear ⟨1⟩
  let (gProG1, golId) := scAddGy gProG scDeadbridgeGoliath ⟨0⟩
  let (gProG2, cFreeId) := scAddGy gProG scColorlessFree ⟨0⟩
  let gProG2Done := Idle.settle
    (scActivateToStack gProG2 ⟨0⟩ cFreeId (scIdx? gProG2 (gProG2.object! cFreeId)).get! proGId) 20
  -- Opponent's Ward creature + Crime watcher (CR 700.13 + CR 702.21a)
  let (gWard0, wardId) := scAddPerm
    (addPermanent (scEveryColor scMain ⟨0⟩ 6) scCrimeWatcher ⟨0⟩ ⟨0⟩) scWardBear ⟨1⟩
  let (gWard1, wSlId) := scAddGy gWard0 scSlitherhead ⟨0⟩
  let wIdx := (scIdx? gWard1 (gWard1.object! wSlId)).get!
  let gWardPay := scResolveAccepting (scActivateToStack gWard1 ⟨0⟩ wSlId wIdx wardId)
  let gWardDecl := scResolveDeclining (scActivateToStack gWard1 ⟨0⟩ wSlId wIdx wardId)
  !(gEmpty.activateAbility ⟨0⟩ eSlId eIdx).isOk &&
  !(gNonCr.activateAbility ⟨0⟩ eSlId eIdx).isOk &&
  !(gShroud.activateAbility ⟨0⟩ eSlId eIdx).isOk &&
  !(gHexOpp.activateAbility ⟨0⟩ eSlId eIdx).isOk &&
  (gHexOwnDone.object! hexOwnId).status.plusOnePlusOne == 1 &&
  !(gProG1.activateAbility ⟨0⟩ golId (scIdx? gProG1 (gProG1.object! golId)).get!).isOk &&
  (gProG2Done.object! proGId).status.plusOnePlusOne == 2 &&
  (gWardPay.object! wardId).status.plusOnePlusOne == 1 &&
  (gWardPay.player ⟨0⟩).life == 21 && -- Crime triggered!
  (gWardDecl.object! wardId).status.plusOnePlusOne == 0 &&
  scInExile gWardDecl "Slitherhead Scavenge Test" && -- Ward countered ability, card stays exiled!
  (gWardDecl.player ⟨0⟩).life == 21 -- Crime still triggered on target!

-- ============================================================================
-- 3. LKI Power Edge Cases, CDAs, Special Card Layouts, Stack Copying,
--    Stifle & CR 608.2b Target Fizzle
-- ============================================================================

#guard
  -- (i) 0-power creature (puts 0 counters, NO Counter Watcher or Hardened Scales replacement!)
  --     and negative-power creature (CR 107.1b -> 0 counters, existing +1/+1 counter preserved!)
  let (gZ0, zBearId) := scAddPerm
    (addPermanent (addPermanent (scEveryColor scMain ⟨0⟩ 6) scHardenedScales ⟨0⟩ ⟨0⟩)
      scCounterWatcher ⟨0⟩ ⟨0⟩)
    scBear ⟨0⟩
  let (gZ1, zId) := scAddGy gZ0 scZeroPower ⟨0⟩
  let gZDone := Idle.settle (scActivateToStack gZ1 ⟨0⟩ zId (scIdx? gZ1 (gZ1.object! zId)).get! zBearId) 20
  let (gNeg0, nBearId) := scAddPerm (scEveryColor scMain ⟨0⟩ 6) scBear ⟨0⟩
  let gNeg1 := gNeg0.recordPutCounters nBearId .plusOnePlusOne 1 (byPlayer := some ⟨0⟩)
  let (gNeg2, nId) := scAddGy gNeg1 scNegPower ⟨0⟩
  let gNegDone := Idle.settle (scActivateToStack gNeg2 ⟨0⟩ nId (scIdx? gNeg2 (gNeg2.object! nId)).get! nBearId) 20
  scInExile gZDone "Zero Power Scavenge Test" &&
  (gZDone.object! zBearId).status.plusOnePlusOne == 0 &&
  (gZDone.player ⟨0⟩).life == 20 &&
  scInExile gNegDone "Negative Power Scavenge Test" &&
  (gNegDone.object! nBearId).status.plusOnePlusOne == 1

#guard
  -- (ii) Layer 7a */* CDA in graveyard (Boneyard Wurm + Varolz):
  --      With Boneyard Wurm + 2 other creature cards in graveyard (3 total), Boneyard Wurm counts
  --      ITSELF as it last existed in the graveyard before exile -> LKI power = 3, and even if
  --      opponent exiles another graveyard creature with Cremate in response, LKI stays locked at 3!
  let (gCda0, bearId) := scAddPerm
    (addPermanent (scEveryColor (scEveryColor scMain ⟨0⟩ 6) ⟨1⟩ 4) scVarolz ⟨0⟩ ⟨0⟩)
    scBear ⟨0⟩
  let (gCda1, bwId) := scAddGy gCda0 scBoneyardWurm ⟨0⟩
  let (gCda2, other1) := scAddGy gCda1 scBear ⟨0⟩
  let (gCda3, _) := scAddGy (addToHand gCda2 scCremate ⟨1⟩) scGoblin ⟨0⟩
  let bwIdx := (scIdx? gCda3 (gCda3.object! bwId)).get!
  let gCdaStack := scActivateToStack gCda3 ⟨0⟩ bwId bwIdx bearId
  let gCdaP1 := mustApply gCdaStack ⟨0⟩ .pass
  let cremId := (handCardNamed gCdaP1 ⟨1⟩ "Cremate Scavenge Test").id
  let gCdaDone := Idle.settle
    (mustApply (proposeTargeted gCdaP1 ⟨1⟩ cremId (.card other1)) ⟨1⟩ .pay) 30
  -- (iii) Layer 7a */* CDA + `Scavenge—Mill two cards.` (CR 601.2h / 602.2b):
  --       self-exile is paid in phase 1 before phase-2 library mill, so a solo */* wurm has
  --       graveyard last-known power 1 (not 3), while the 2 milled cards enter the graveyard after.
  --       By contrast, `Scavenge—Discard a card.` discards a creature card in phase 1 BEFORE
  --       self-exile, raising the solo */* wurm's pre-exile graveyard power from 1 to 2!
  let gMill0 := scClearLibrary (scEveryColor scMain ⟨0⟩ 4) ⟨0⟩
  let gMill1 := addToLibraryTop (addToLibraryTop gMill0 scBear ⟨0⟩) scGoblin ⟨0⟩
  let (gMill2, mBearId) := scAddPerm gMill1 scBear ⟨0⟩
  let (gMill3, mwId) := scAddGy gMill2 scBoneyardMillScavenge ⟨0⟩
  let mwIdx := (scIdx? gMill3 (gMill3.object! mwId)).get!
  let gMillDone := Idle.settle (scActivateToStack gMill3 ⟨0⟩ mwId mwIdx mBearId) 20
  let (gDw0, dBearId) := scAddPerm (addToHand (scEveryColor scMain ⟨0⟩ 4) scGoblin ⟨0⟩) scBear ⟨0⟩
  let (gDw1, dwId) := scAddGy gDw0 scBoneyardDiscardScavenge ⟨0⟩
  let dwIdx := (scIdx? gDw1 (gDw1.object! dwId)).get!
  let dwHandGob := (handCardNamed gDw1 ⟨0⟩ "Goblin Scavenge Test").id
  let gDwStep := mustApply (mustApply gDw1 ⟨0⟩ (.activate dwId dwIdx)) ⟨0⟩ (.target (.permanent dBearId))
  let gDwDone := Idle.settle (mustApply gDwStep ⟨0⟩ (.choosePermanents #[dwHandGob])) 20
  (gCdaDone.object! bearId).status.plusOnePlusOne == 3 &&
  scInExile gCdaDone "Bear Scavenge Test" &&
  (gMillDone.object! mBearId).status.plusOnePlusOne == 1 &&
  scInExile gMillDone "Milling Wurm Scavenge Test" &&
  (gMillDone.player ⟨0⟩).graveyard.size == 2 &&
  (gDwDone.object! dBearId).status.plusOnePlusOne == 2 &&
  scInExile gDwDone "Discarding Wurm Scavenge Test" &&
  scInGy gDwDone ⟨0⟩ "Goblin Scavenge Test"

#guard
  -- (iv) Special card layouts & CR 208.3:
  --      Transforming DFC uses front-face power (2, not back-face 6; CR 712.8a);
  --      Adventurer uses normal-face power (4; CR 716.4);
  --      Vehicle (noncreature with printed P/T) uses printed power (4; CR 208.3);
  --      Plain Artifact / Instant (no P/T box) puts 0 counters (CR 208.3)!
  let (g0, bearId) := scAddPerm (scEveryColor scMain ⟨0⟩ 10) scBear ⟨0⟩
  let (gDfc, dfcId) := scAddGy g0 scDfcFront ⟨0⟩
  let gDfcDone := Idle.settle (scActivateToStack gDfc ⟨0⟩ dfcId (scIdx? gDfc (gDfc.object! dfcId)).get! bearId) 20
  let (gAdv, advId) := scAddGy g0 scAdvCreature ⟨0⟩
  let gAdvDone := Idle.settle (scActivateToStack gAdv ⟨0⟩ advId (scIdx? gAdv (gAdv.object! advId)).get! bearId) 20
  let (gVeh, vehId) := scAddGy g0 scVehicleWithScavenge ⟨0⟩
  let gVehDone := Idle.settle (scActivateToStack gVeh ⟨0⟩ vehId (scIdx? gVeh (gVeh.object! vehId)).get! bearId) 20
  let (gArt, artId) := scAddGy g0 scArtifactWithScavenge ⟨0⟩
  let gArtDone := Idle.settle (scActivateToStack gArt ⟨0⟩ artId (scIdx? gArt (gArt.object! artId)).get! bearId) 20
  let (gInst, instId) := scAddGy g0 scInstantWithScavenge ⟨0⟩
  let gInstDone := Idle.settle (scActivateToStack gInst ⟨0⟩ instId (scIdx? gInst (gInst.object! instId)).get! bearId) 20
  (gDfcDone.object! bearId).status.plusOnePlusOne == 2 &&
  (gAdvDone.object! bearId).status.plusOnePlusOne == 4 &&
  (gVehDone.object! bearId).status.plusOnePlusOne == 4 &&
  (gArtDone.object! bearId).status.plusOnePlusOne == 0 &&
  scInExile gArtDone "Artifact Scavenge Test" &&
  (gInstDone.object! bearId).status.plusOnePlusOne == 0 &&
  scInExile gInstDone "Instant Scavenge Test"

#guard
  -- (v) Stack-copied Scavenge ability preserves LKI power (5 + 5 = 10 counters),
  --     Stifle counters Scavenge (card stays exiled, 0 counters), and CR 608.2b target fizzle
  --     (destroy, bounce, exile, blink CR 400.7, phase-out CR 702.26b, protection from green)!
  let (g0, bearId) := scAddPerm (scEveryColor (scEveryColor scMain ⟨0⟩ 10) ⟨1⟩ 6) scBear ⟨0⟩
  let (g1, golId) := scAddGy g0 scDeadbridgeGoliath ⟨0⟩
  let golIdx := (scIdx? g1 (g1.object! golId)).get!
  -- Copy on stack
  let gCp0 := addToHand g1 scCopyActivatedSpell ⟨0⟩
  let gCpStack := scActivateToStack gCp0 ⟨0⟩ golId golIdx bearId
  let abStackId := gCpStack.stack.back!.objectId
  let cpCardId := (handCardNamed gCpStack ⟨0⟩ "Rings Copy Scavenge Test").id
  let gCpCast := mustApply (proposeTargeted gCpStack ⟨0⟩ cpCardId (.card abStackId)) ⟨0⟩ .pay
  let gCpDone := scResolveDeclining gCpCast
  -- Stifle
  let gSt0 := addToHand g1 scStifle ⟨1⟩
  let gStStack := mustApply (scActivateToStack gSt0 ⟨0⟩ golId golIdx bearId) ⟨0⟩ .pass
  let stAbId := gStStack.stack.back!.objectId
  let stifleId := (handCardNamed gStStack ⟨1⟩ "Stifle Scavenge Test").id
  let gStDone := Idle.settle (mustApply (proposeTargeted gStStack ⟨1⟩ stifleId (.card stAbId)) ⟨1⟩ .pay) 20
  -- Fizzle helper: opponent responds with instant targeting bearId
  let fizzleWith (resp : CardDef) (caster : PlayerId := ⟨1⟩) : Game :=
    let gF0 := addToHand g1 resp caster
    let gFStack := scActivateToStack gF0 ⟨0⟩ golId golIdx bearId
    let gFP := if caster == ⟨1⟩ then mustApply gFStack ⟨0⟩ .pass else gFStack
    let rId := (handCardNamed gFP caster resp.name).id
    Idle.settle (mustApply (proposeTargeted gFP caster rId (.permanent bearId)) caster .pay) 25
  let gKill := fizzleWith scMurder
  let gBounce := fizzleWith scUnsummon
  let gExile := fizzleWith scSwordsExile
  let gBlink := fizzleWith scBlinkSpell ⟨0⟩
  let gPhase := fizzleWith scPhaseOutSpell
  let gProG := fizzleWith scGrantProGreenSpell
  let blinkBear? := gBlink.battlefield.find? (fun o => o.name == "Bear Scavenge Test")
  (gCpDone.object! bearId).status.plusOnePlusOne == 10 &&
  (gStDone.object! bearId).status.plusOnePlusOne == 0 &&
  scInExile gStDone "Deadbridge Goliath Scavenge Test" &&
  scInExile gKill "Deadbridge Goliath Scavenge Test" && !onBattlefield gKill "Bear Scavenge Test" &&
  scInExile gBounce "Deadbridge Goliath Scavenge Test" && scInHand gBounce ⟨0⟩ "Bear Scavenge Test" &&
  scInExile gExile "Deadbridge Goliath Scavenge Test" && scInExile gExile "Bear Scavenge Test" &&
  scInExile gBlink "Deadbridge Goliath Scavenge Test" &&
    (blinkBear?.any (fun o => o.status.plusOnePlusOne == 0)) &&
  scInExile gPhase "Deadbridge Goliath Scavenge Test" && (gPhase.object! bearId).status.phasedOut &&
    (gPhase.object! bearId).status.plusOnePlusOne == 0 &&
  scInExile gProG "Deadbridge Goliath Scavenge Test" && (gProG.object! bearId).status.plusOnePlusOne == 0

-- ============================================================================
-- 4. Varolz, the Scar-Striped & Equal-to-Mana-Cost Grants
-- ============================================================================

#guard
  -- (i) Death's Shadow ({B}, 13/13 -> 13 counters for {B}!), Force of Savagery ({2}{G}, 8/0 -> 8),
  --     {X}{G} -> {G} (CR 107.3g-h), all-{X} -> {0} (non-empty {0}, puts 2 counters!),
  --     Dryad Arbor (no mana cost -> unpayable CR 118.6 / 202.1b, NOT granted!),
  --     noncreature Vehicle / Artifact NOT granted by Varolz, opponent's graveyard NOT granted!
  let (g0, bearId) := scAddPerm
    (addPermanent (scEveryColor scMain ⟨0⟩ 6) scVarolz ⟨0⟩ ⟨0⟩)
    scBear ⟨0⟩
  let (gDs, dsId) := scAddGy g0 scDeathsShadow ⟨0⟩
  let gDsDone := Idle.settle (scActivateToStack gDs ⟨0⟩ dsId (scIdx? gDs (gDs.object! dsId)).get! bearId) 20
  let (gFs, fsId) := scAddGy g0 scForceOfSavagery ⟨0⟩
  let gFsDone := Idle.settle (scActivateToStack gFs ⟨0⟩ fsId (scIdx? gFs (gFs.object! fsId)).get! bearId) 20
  let (gXg, xgId) := scAddGy (withGreenMana (addPermanent (addPermanent scMain scVarolz ⟨0⟩ ⟨0⟩) scBear ⟨0⟩ ⟨0⟩) ⟨0⟩ 1) scHydraXG ⟨0⟩
  let xgBearId := (namedPermanent gXg "Bear Scavenge Test").id
  let xgCosts := gXg.scavengeCosts (gXg.object! xgId)
  let gXgDone := Idle.settle (scActivateToStack gXg ⟨0⟩ xgId (scIdx? gXg (gXg.object! xgId)).get! xgBearId) 20
  let (gAllX, axId) := scAddGy (addPermanent (addPermanent scMain scVarolz ⟨0⟩ ⟨0⟩) scBear ⟨0⟩ ⟨0⟩) scAllXCreature ⟨0⟩
  let axBearId := (namedPermanent gAllX "Bear Scavenge Test").id
  let axCosts := gAllX.scavengeCosts (gAllX.object! axId)
  let gAxDone := Idle.settle (scActivateToStack gAllX ⟨0⟩ axId (scIdx? gAllX (gAllX.object! axId)).get! axBearId) 20
  let (gArbor, arborId) := scAddGy g0 scDryadArbor ⟨0⟩
  let (gVeh, vehId) := scAddGy g0 scVehiclePlain ⟨0⟩
  let (gOpp, oppBearGyId) := scAddGy g0 scBear ⟨1⟩
  (gDsDone.object! bearId).status.plusOnePlusOne == 13 &&
  (gFsDone.object! bearId).status.plusOnePlusOne == 8 &&
  xgCosts == #[CostSpec.ofMana (ManaCost.ofColor .green)] &&
  (gXgDone.object! xgBearId).status.plusOnePlusOne == 4 &&
  axCosts == #[CostSpec.ofMana ManaCost.zero] &&
  (gAxDone.object! axBearId).status.plusOnePlusOne == 2 &&
  !gArbor.hasScavenge (gArbor.object! arborId) &&
  (scIdx? gArbor (gArbor.object! arborId)).isNone &&
  !gVeh.hasScavenge (gVeh.object! vehId) &&
  !gOpp.hasScavenge (gOpp.object! oppBearGyId)

#guard
  -- (ii) Deadbridge Goliath ({2}{G}{G}, printed Scavenge {4}{G}{G}) under Varolz has BOTH
  --      distinct Scavenge abilities ({4}{G}{G} and {2}{G}{G}) and can activate the cheaper {2}{G}{G}!
  --      Also: Varolz killed / Dress Downed while Scavenge is on stack -> ability still resolves (CR 113.7a),
  --      while unactivated graveyard cards lose granted Scavenge!
  --      Also: Plural static grant & temporary until-EOT grant with CR 514.2 cleanup expiry!
  let (g0, bearId) := scAddPerm
    (addPermanent (withGreenMana (scEveryColor scMain ⟨1⟩ 4) ⟨0⟩ 4) scVarolz ⟨0⟩ ⟨0⟩)
    scBear ⟨0⟩
  let (g1, golId) := scAddGy g0 scDeadbridgeGoliath ⟨0⟩
  let varolzId := (namedPermanent g1 "Varolz, the Scar-Striped").id
  let golCosts := g1.scavengeCosts (g1.object! golId)
  let golAbs := g1.activatedAbilitiesOf (g1.object! golId)
  let cheapIdx? := golAbs.findIdx? (fun a => a.isScavenge && a.cost.manaCost == ManaCost.ofGenericAndColors 2 [Color.green, Color.green])
  -- Only 4 green mana available -> cannot pay {4}{G}{G}, CAN pay Varolz's {2}{G}{G}!
  let gStack := scActivateToStack g1 ⟨0⟩ golId cheapIdx?.get! bearId
  -- Opponent Murders Varolz while Scavenge is on the stack!
  let gMurder := addToHand (mustApply gStack ⟨0⟩ .pass) scMurder ⟨1⟩
  let mId := (handCardNamed gMurder ⟨1⟩ "Murder Scavenge Test").id
  let gAfterMurder := Idle.settle (mustApply (proposeTargeted gMurder ⟨1⟩ mId (.permanent varolzId)) ⟨1⟩ .pay) 30
  -- Dress Down strips Varolz's static ability so unactivated Bear in GY loses Scavenge
  let (gDd, ddGyId) := scAddGy (addPermanent g0 scDressDown ⟨1⟩ ⟨1⟩) scBear ⟨0⟩
  -- Plural static grant
  let (gPl, plGyId) := scAddGy (addPermanent (scEveryColor scMain ⟨0⟩ 6) scVarolzPlural ⟨0⟩ ⟨0⟩) scBear ⟨0⟩
  let (gPl, plBfId) := scAddPerm gPl scBear ⟨0⟩
  let gPlDone := Idle.settle (scActivateToStack gPl ⟨0⟩ plGyId (scIdx? gPl (gPl.object! plGyId)).get! plBfId) 20
  -- Temporary until-EOT equal-to-mana-cost grant + cleanup expiry (CR 514.2)
  let (gTmp0, tmpBfId) := scAddPerm (addToHand (scEveryColor scMain ⟨0⟩ 8) scTempEqualGrantSpell ⟨0⟩) scBear ⟨0⟩
  let (gTmp1, tmpGyId) := scAddGy gTmp0 scForceOfSavagery ⟨0⟩
  let tmpSpId := (handCardNamed gTmp1 ⟨0⟩ "Temp Varolz Grant Spell Test").id
  let gTmpGranted := Idle.settle (mustApply (proposeTargeted gTmp1 ⟨0⟩ tmpSpId (.card tmpGyId)) ⟨0⟩ .pay) 20
  let gTmpActivated := Idle.settle
    (scActivateToStack gTmpGranted ⟨0⟩ tmpGyId (scIdx? gTmpGranted (gTmpGranted.object! tmpGyId)).get! tmpBfId) 20
  let gTmpExpired := scNextMainOf gTmpGranted ⟨0⟩
  golCosts.size == 2 &&
  cheapIdx?.isSome &&
  (gAfterMurder.object! bearId).status.plusOnePlusOne == 5 &&
  !onBattlefield gAfterMurder "Varolz, the Scar-Striped" &&
  !gDd.hasScavenge (gDd.object! ddGyId) &&
  (gPlDone.object! plBfId).status.plusOnePlusOne == 2 &&
  gTmpGranted.hasScavenge (gTmpGranted.object! tmpGyId) &&
  (gTmpActivated.object! tmpBfId).status.plusOnePlusOne == 8 &&
  !gTmpExpired.hasScavenge (gTmpExpired.object! tmpGyId)

-- ============================================================================
-- 5. Non-Mana & Mixed Costs, CR 118.3 Disjointness & Conflict Guards,
--    Proposal Reversal, Counter Replacements & Locks / Reductions
-- ============================================================================

#guard
  -- (i) Non-mana & mixed Scavenge costs: Pay 2 life, Discard a card, {1}{B} + Discard,
  --     Sacrifice a Goblin, Tap an untapped creature, Mill two cards (incl. CR 701.17b short library),
  --     and printed {X}{G} cost (paying X = 2 still puts the card's power 4, not X!)
  let (g0, bearId) := scAddPerm (scEveryColor scMain ⟨0⟩ 8) scBear ⟨0⟩
  -- Pay 2 life
  let (gLife, lifeId) := scAddGy g0 scPayLifeCost ⟨0⟩
  let gLifeDone := Idle.settle (scActivateToStack gLife ⟨0⟩ lifeId (scIdx? gLife (gLife.object! lifeId)).get! bearId) 20
  -- Discard a card (succeeds with card in hand; fails with empty hand!)
  let (gDiscEmpty, discId) := scAddGy g0 scDiscardCost ⟨0⟩
  let gDisc1 := addToHand gDiscEmpty scBlueDummy ⟨0⟩
  let blueId := (handCardNamed gDisc1 ⟨0⟩ "Blue Squire Scavenge Test").id
  let gDiscStep := mustApply (mustApply gDisc1 ⟨0⟩ (.activate discId (scIdx? gDisc1 (gDisc1.object! discId)).get!))
    ⟨0⟩ (.target (.permanent bearId))
  let gDiscDone := Idle.settle (mustApply gDiscStep ⟨0⟩ (.choosePermanents #[blueId])) 20
  -- Mixed {1}{B}, Discard a card
  let (gMix0, mixId) := scAddGy (addToHand g0 scBlueDummy ⟨0⟩) scMixedManaDiscardCost ⟨0⟩
  let mixBlueId := (handCardNamed gMix0 ⟨0⟩ "Blue Squire Scavenge Test").id
  let gMixStep := mustApply (mustApply (mustApply gMix0 ⟨0⟩ (.activate mixId (scIdx? gMix0 (gMix0.object! mixId)).get!))
    ⟨0⟩ (.target (.permanent bearId))) ⟨0⟩ .pay
  let gMixDone := Idle.settle (mustApply gMixStep ⟨0⟩ (.choosePermanents #[mixBlueId])) 20
  -- Sacrifice a Goblin
  let (gSac0, gobId) := scAddPerm g0 scGoblin ⟨0⟩
  let (gSac1, sacId) := scAddGy gSac0 scSacGoblinCost ⟨0⟩
  let gSacStep := mustApply (mustApply gSac1 ⟨0⟩ (.activate sacId (scIdx? gSac1 (gSac1.object! sacId)).get!))
    ⟨0⟩ (.target (.permanent bearId))
  let gSacDone := Idle.settle (mustApply gSacStep ⟨0⟩ (.choosePermanents #[gobId])) 20
  -- Tap an untapped creature
  let (gTap0, tapId) := scAddGy g0 scTapCreatureCost ⟨0⟩
  let gTapStep := mustApply (mustApply gTap0 ⟨0⟩ (.activate tapId (scIdx? gTap0 (gTap0.object! tapId)).get!))
    ⟨0⟩ (.target (.permanent bearId))
  let gTapDone := Idle.settle (mustApply gTapStep ⟨0⟩ (.choosePermanents #[bearId])) 20
  -- Mill two cards (succeeds with ≥ 2 library cards; rejected by CR 701.17b with 1 library card!)
  let gShortLib := addToLibraryTop (scClearLibrary g0 ⟨0⟩) scBear ⟨0⟩
  let (gShortLib, millShortId) := scAddGy gShortLib scMillTwoCost ⟨0⟩
  let (gMillOk0, millOkId) := scAddGy g0 scMillTwoCost ⟨0⟩
  let gMillOkDone := Idle.settle (scActivateToStack gMillOk0 ⟨0⟩ millOkId (scIdx? gMillOk0 (gMillOk0.object! millOkId)).get! bearId) 20
  -- Printed {X}{G} cost: pay X = 2 -> spends 3 mana, puts power = 4 counters!
  let (gX0, xId) := scAddGy g0 scPrintedXCost ⟨0⟩
  let gXDone := Idle.settle (scActivateXToStack gX0 ⟨0⟩ xId (scIdx? gX0 (gX0.object! xId)).get! 2 bearId) 20
  (gLifeDone.object! bearId).status.plusOnePlusOne == 3 && (gLifeDone.player ⟨0⟩).life == 18 &&
  !(gDiscEmpty.activateAbility ⟨0⟩ discId (scIdx? gDiscEmpty (gDiscEmpty.object! discId)).get!).isOk &&
  (gDiscDone.object! bearId).status.plusOnePlusOne == 3 && scInGy gDiscDone ⟨0⟩ "Blue Squire Scavenge Test" &&
  (gMixDone.object! bearId).status.plusOnePlusOne == 3 && scInGy gMixDone ⟨0⟩ "Blue Squire Scavenge Test" &&
  (gSacDone.object! bearId).status.plusOnePlusOne == 3 && !onBattlefield gSacDone "Goblin Scavenge Test" &&
  (gTapDone.object! bearId).status.plusOnePlusOne == 2 && (gTapDone.object! bearId).status.tapped &&
  !(gShortLib.activateAbility ⟨0⟩ millShortId (scIdx? gShortLib (gShortLib.object! millShortId)).get!).isOk &&
  (gMillOkDone.object! bearId).status.plusOnePlusOne == 3 &&
  (gXDone.object! bearId).status.plusOnePlusOne == 4

#guard
  -- (ii) CR 118.3 graveyard self-exile disjointness + fail-closed conflict guards + CR 734.1 reversal:
  --      `Scavenge—Exile a card from your graveyard.` and `Put a card from your graveyard on bottom`
  --      MUST be rejected when the Scavenge card is the SOLE card in graveyard, and MUST succeed
  --      when another graveyard card exists (exiling / tucking that other card AND exiling self)!
  let (g0, bearId) := scAddPerm (scEveryColor scMain ⟨0⟩ 6) scBear ⟨0⟩
  let (gSoloEx, soloExId) := scAddGy g0 scExileOtherGyCost ⟨0⟩
  let soloExIdx := (scIdx? gSoloEx (gSoloEx.object! soloExId)).get!
  let (gPairEx, otherGyId) := scAddGy gSoloEx scBlueDummy ⟨0⟩
  let gPairExStep := mustApply (mustApply gPairEx ⟨0⟩ (.activate soloExId soloExIdx))
    ⟨0⟩ (.target (.permanent bearId))
  let gPairExDone := Idle.settle (mustApply gPairExStep ⟨0⟩ (.choosePermanents #[otherGyId])) 20
  let (gSoloBot, soloBotId) := scAddGy g0 scPutBottomGyCost ⟨0⟩
  let soloBotIdx := (scIdx? gSoloBot (gSoloBot.object! soloBotId)).get!
  let (gPairBot, otherBotId) := scAddGy gSoloBot scBlueDummy ⟨0⟩
  let gPairBotStep := mustApply (mustApply gPairBot ⟨0⟩ (.activate soloBotId soloBotIdx))
    ⟨0⟩ (.target (.permanent bearId))
  let gPairBotDone := Idle.settle (mustApply gPairBotStep ⟨0⟩ (.choosePermanents #[otherBotId])) 20
  -- CR 118.3 fail-closed conflict cards
  let conflicts := #[
    scConflictDupSelfExile, scConflictReturnSelf, scConflictTapSelf,
    scConflictSacSelf, scConflictDiscardSelf, scConflictUntapQ
  ]
  let conflictsRejected := conflicts.all fun card =>
    let (gc, cid) := scAddGy g0 card ⟨0⟩
    match scIdx? gc (gc.object! cid) with
    | some idx => !(gc.activateAbility ⟨0⟩ cid idx).isOk
    | none => true
  -- CR 602.2 / 734.1 proposal reversal: activate Goliath with insufficient mana -> fails & card stays in GY
  let (gRev0, revBearId) := scAddPerm (withGreenMana scMain ⟨0⟩ 2) scBear ⟨0⟩
  let (gRev1, revGolId) := scAddGy gRev0 scDeadbridgeGoliath ⟨0⟩
  let gRevProposed := mustApply (mustApply gRev1 ⟨0⟩ (.activate revGolId (scIdx? gRev1 (gRev1.object! revGolId)).get!))
    ⟨0⟩ (.target (.permanent revBearId))
  let gRevDone := mustApply gRevProposed ⟨0⟩ .pay -- insufficient mana reverses proposal!
  !(gSoloEx.activateAbility ⟨0⟩ soloExId soloExIdx).isOk &&
  (gPairExDone.object! bearId).status.plusOnePlusOne == 3 &&
  scInExile gPairExDone "Blue Squire Scavenge Test" &&
  scInExile gPairExDone "Exile Other Gy Scavenge Test" &&
  !(gSoloBot.activateAbility ⟨0⟩ soloBotId soloBotIdx).isOk &&
  (gPairBotDone.object! bearId).status.plusOnePlusOne == 2 &&
  scInLibrary gPairBotDone ⟨0⟩ "Blue Squire Scavenge Test" &&
  scInExile gPairBotDone "Put Bottom Gy Scavenge Test" &&
  conflictsRejected &&
  scInGy gRevDone ⟨0⟩ "Deadbridge Goliath Scavenge Test" &&
  gRevDone.stack.isEmpty

#guard
  -- (iii) Counter replacements & SBAs: Corpsejack Menace (5 -> 10), Hardened Scales + Doubling Season
  --       non-commuting CR 616.1 choice (Dreg Mangler 3: Scales first -> (3+1)*2 = 8; Doubling first -> (3*2)+1 = 7),
  --       Solemnity CR 101.2 (card exiled, 0 counters), CR 122.6 trigger, CR 704.5q annihilation!
  let (gCj0, cjBearId) := scAddPerm (addPermanent (scEveryColor scMain ⟨0⟩ 8) scCorpsejackMenace ⟨0⟩ ⟨0⟩) scBear ⟨0⟩
  let (gCj1, cjGolId) := scAddGy gCj0 scDeadbridgeGoliath ⟨0⟩
  let gCjDone := Idle.settle (scActivateToStack gCj1 ⟨0⟩ cjGolId (scIdx? gCj1 (gCj1.object! cjGolId)).get! cjBearId) 20
  let (gRep0, repBearId) := scAddPerm
    (addPermanent (addPermanent (scEveryColor scMain ⟨0⟩ 8) scHardenedScales ⟨0⟩ ⟨0⟩)
      scDoublingSeason ⟨0⟩ ⟨0⟩)
    scBear ⟨0⟩
  let (gRep1, repDmId) := scAddGy gRep0 scDregMangler ⟨0⟩
  let gRepStack := scActivateToStack gRep1 ⟨0⟩ repDmId (scIdx? gRep1 (gRep1.object! repDmId)).get! repBearId
  let gRepPaused := mustApply (mustApply gRepStack ⟨0⟩ .pass) ⟨1⟩ .pass
  let nonCommOk :=
    match gRepPaused.pending with
    | .chooseReplacement p choices =>
      match choices.find? (·.kind == .extraPlusOneCounter), choices.find? (·.kind == .multiplyCountersPut) with
      | some scId, some dsId =>
        let gScFirst := Idle.settle (mustApply gRepPaused p (.chooseReplacement scId)) 20
        let gDsFirst := Idle.settle (mustApply gRepPaused p (.chooseReplacement dsId)) 20
        (gScFirst.object! repBearId).status.plusOnePlusOne == 8 &&
        (gDsFirst.object! repBearId).status.plusOnePlusOne == 7
      | _, _ => false
    | _ => false
  let (gSol0, solBearId) := scAddPerm (scEveryColor scMain ⟨0⟩ 6) scBear ⟨0⟩
  let gSol1 := addAttachedAura gSol0 scNoCountersAura (gSol0.object! solBearId) ⟨1⟩ ⟨1⟩
  let (gSol2, solDmId) := scAddGy gSol1 scDregMangler ⟨0⟩
  let gSolDone := Idle.settle (scActivateToStack gSol2 ⟨0⟩ solDmId (scIdx? gSol2 (gSol2.object! solDmId)).get! solBearId) 20
  let (gAnn0, annBearId) := scAddPerm (addPermanent (scEveryColor scMain ⟨0⟩ 6) scCounterWatcher ⟨0⟩ ⟨0⟩) scBear ⟨0⟩
  let gAnn1 := gAnn0.recordPutCounters annBearId .minusOneMinusOne 1 (byPlayer := some ⟨1⟩)
  let (gAnn2, annDmId) := scAddGy gAnn1 scDregMangler ⟨0⟩
  let gAnnDone := Idle.settle (scActivateToStack gAnn2 ⟨0⟩ annDmId (scIdx? gAnn2 (gAnn2.object! annDmId)).get! annBearId) 20
  (gCjDone.object! cjBearId).status.plusOnePlusOne == 10 &&
  nonCommOk &&
  (gSolDone.object! solBearId).status.plusOnePlusOne == 0 &&
  scInExile gSolDone "Dreg Mangler Scavenge Test" &&
  (gAnnDone.object! annBearId).status.plusOnePlusOne == 2 &&
  (gAnnDone.object! annBearId).status.minusOneMinusOne == 0 &&
  (gAnnDone.player ⟨0⟩).life == 22

#guard
  -- (iv-a) Pithing Needle blocks Scavenge from graveyard (CR 602.5)
  let (gPn0, pnBearId) := scAddPerm (scEveryColor scMain ⟨0⟩ 6) scBear ⟨0⟩
  let (gPn1, pnSlId) := scAddGy gPn0 scSlitherhead ⟨0⟩
  let (gPn2, pnId) := scAddPerm gPn1 scPithingNeedle ⟨1⟩
  let gPnNamed := gPn2.change (.object pnId (.chosenName (some "Slitherhead Scavenge Test")))
  let gPnOther := gPn2.change (.object pnId (.chosenName (some "Bear Scavenge Test")))
  let pnSlIdx := (scIdx? gPnNamed (gPnNamed.object! pnSlId)).get!
  !(gPnNamed.activateAbility ⟨0⟩ pnSlId pnSlIdx).isOk &&
  (Idle.settle (scActivateToStack gPnOther ⟨0⟩ pnSlId pnSlIdx pnBearId) 20 |>.object! pnBearId).status.plusOnePlusOne == 1

#guard
  -- (iv-b) Split Second blocks Scavenge (CR 702.61a)
  let (gSp0, _) := scAddPerm (addToHand (scEveryColor scMain ⟨0⟩ 6) scSplitSecondSpell ⟨0⟩) scBear ⟨0⟩
  let (gSp1, spSlId) := scAddGy gSp0 scSlitherhead ⟨0⟩
  let spId := (handCardNamed gSp1 ⟨0⟩ "Split Second Scavenge Test").id
  let gSpStack := mustApply (mustApply gSp1 ⟨0⟩ (.cast spId)) ⟨0⟩ .pay
  !(gSpStack.activateAbility ⟨0⟩ spSlId (scIdx? gSpStack (gSpStack.object! spSlId)).get!).isOk

#guard
  -- (iv-c) Training Grounds does NOT reduce graveyard Scavenge (CR 109.2), while graveyard-scoped reducer DOES!
  let gBg := withBlackMana (withGreenMana scMain ⟨0⟩ 1) ⟨0⟩ 1
  let (gTg0, tgBearId) := scAddPerm (addPermanent gBg scTrainingGrounds ⟨0⟩ ⟨0⟩) scBear ⟨0⟩
  let (gTg1, tgScId) := scAddGy gTg0 scSluicewayScorpion ⟨0⟩
  let gTgRev := mustApply (mustApply (mustApply gTg1 ⟨0⟩ (.activate tgScId (scIdx? gTg1 (gTg1.object! tgScId)).get!))
    ⟨0⟩ (.target (.permanent tgBearId))) ⟨0⟩ .pay
  let (gGr0, grBearId) := scAddPerm (addPermanent gBg scGyReducer ⟨0⟩ ⟨0⟩) scBear ⟨0⟩
  let (gGr1, grScId) := scAddGy gGr0 scSluicewayScorpion ⟨0⟩
  let gGrDone := Idle.settle (scActivateToStack gGr1 ⟨0⟩ grScId (scIdx? gGr1 (gGr1.object! grScId)).get! grBearId) 20
  scInGy gTgRev ⟨0⟩ "Sluiceway Scorpion Scavenge Test" &&
  (gGrDone.object! grBearId).status.plusOnePlusOne == 2

#guard
  -- (iv-d) Necrotic Ooze copies Scavenge onto battlefield (rejected activation per CR 702.97a / 113.6b,m)
  --        and Rest in Peace does not interfere with exiling a card already in graveyard!
  let (gOoze0, oozeId) := scAddPerm (scEveryColor scMain ⟨0⟩ 6) scNecroticOoze ⟨0⟩
  let (gOoze1, _) := scAddGy gOoze0 scSlitherhead ⟨0⟩
  let oozeScIdx? := scIdx? gOoze1 (gOoze1.object! oozeId)
  let oozeBlocked := match oozeScIdx? with
    | some idx => !(gOoze1.activateAbility ⟨0⟩ oozeId idx).isOk
    | none => false
  let (gRip0, ripBearId) := scAddPerm (addPermanent (scEveryColor scMain ⟨0⟩ 6) scRestInPeace ⟨1⟩ ⟨1⟩) scBear ⟨0⟩
  let (gRip1, ripSlId) := scAddGy gRip0 scSlitherhead ⟨0⟩
  let gRipDone := Idle.settle (scActivateToStack gRip1 ⟨0⟩ ripSlId (scIdx? gRip1 (gRip1.object! ripSlId)).get! ripBearId) 20
  oozeScIdx?.isSome && oozeBlocked &&
  (gRipDone.object! ripBearId).status.plusOnePlusOne == 1 && scInExile gRipDone "Slitherhead Scavenge Test"

-- ============================================================================
-- 6. CR 613 Layers 1a/3/6, Face-Down Morph Masking, Multiplayer (3P FFA & 2HG),
--    & Game.replayEvents Determinism
-- ============================================================================

#guard
  -- (i) Layer 1a Clone copies Scavenge on battlefield (cannot activate from battlefield)
  let (gCl0, golBfId) := scAddPerm (addToHand (scEveryColor scMain ⟨0⟩ 8) scClone ⟨0⟩) scDeadbridgeGoliath ⟨0⟩
  let clCardId := (handCardNamed gCl0 ⟨0⟩ "Clone Scavenge Test").id
  let gClCast := mustApply (mustApply gCl0 ⟨0⟩ (.cast clCardId)) ⟨0⟩ .pay
  let gClPaused := mustApply (mustApply gClCast ⟨0⟩ .pass) ⟨1⟩ .pass
  let gClDone :=
    match gClPaused.pending with
    | .chooseReplacement p choices =>
      match choices.find? (fun (c : ReplacementId) => c.kind == ReplacementEffectKind.entersAsCopy && c.grantor == some golBfId) with
      | some cId => Idle.settle (mustApply gClPaused p (.chooseReplacement cId)) 20
      | none => Idle.settle gClPaused 20
    | _ => Idle.settle gClPaused 20
  let cloneObj? := gClDone.battlefield.find? (fun (o : GameObject) => o.id != golBfId && gClDone.name o == "Deadbridge Goliath Scavenge Test")
  let copyOk :=
    match cloneObj? with
    | some cl =>
      gClDone.hasScavenge cl &&
      (scIdx? gClDone cl).isSome &&
      !(gClDone.activateAbility ⟨0⟩ cl.id (scIdx? gClDone cl).get!).isOk
    | none => false
  -- (ii) Layer 3 CR 612.2 text change on graveyard Scavenge non-mana cost (`white` -> `blue`)
  let (gTc0, tcBearId) := scAddPerm (addToHand scMain scBlueDummy ⟨0⟩) scBear ⟨0⟩
  let (gTc1, tcGyId) := scAddGy gTc0 scDiscardWhiteCost ⟨0⟩
  let tcBlueId := (handCardNamed gTc1 ⟨0⟩ "Blue Squire Scavenge Test").id
  let gTcChanged := gTc1.createEffect
    (.layered (.objects #[tcGyId]) (.text (.replaceColorWord .white .blue)) .indefinite)
  let gTcStep := mustApply (mustApply gTcChanged ⟨0⟩ (.activate tcGyId (scIdx? gTcChanged (gTcChanged.object! tcGyId)).get!))
    ⟨0⟩ (.target (.permanent tcBearId))
  let gTcDone := Idle.settle (mustApply gTcStep ⟨0⟩ (.choosePermanents #[tcBlueId])) 20
  let textChangeOk :=
    !(gTc1.activateAbility ⟨0⟩ tcGyId (scIdx? gTc1 (gTc1.object! tcGyId)).get!).isOk &&
    (gTcDone.object! tcBearId).status.plusOnePlusOne == 2
  -- (iii) Layer 6 grants: fixed static graveyard grant, Emblem graveyard grant,
  --       and `Max speed — Scavenge {1}{G}` (CR 702.178b: inactive at speed 3, active & activatable
  --       in graveyard at speed 4, active on battlefield at speed 4, NOT granted in hand/exile/library at speed 4!)
  let (gFg0, fgBearId) := scAddPerm (addPermanent (scEveryColor scMain ⟨0⟩ 6) scStaticFixedGrant ⟨0⟩ ⟨0⟩) scBear ⟨0⟩
  let (gFg1, fgGyId) := scAddGy gFg0 scBear ⟨0⟩
  let gFgDone := Idle.settle (scActivateToStack gFg1 ⟨0⟩ fgGyId (scIdx? gFg1 (gFg1.object! fgGyId)).get! fgBearId) 20
  let gyEmblemDef : CardDef := {
    name := "Scavenge Gy Emblem"
    types := #[]
    staticAbilities := scStaticFixedGrant.staticAbilities
  }
  let (gEmb0, embBearId) := scAddPerm ((scEveryColor scMain ⟨0⟩ 6).createCommandObject ⟨0⟩ gyEmblemDef) scBear ⟨0⟩
  let (gEmb1, embGyId) := scAddGy gEmb0 scBear ⟨0⟩
  let gEmbDone := Idle.settle (scActivateToStack gEmb1 ⟨0⟩ embGyId (scIdx? gEmb1 (gEmb1.object! embGyId)).get! embBearId) 20
  let gSp3 := scEveryColor (scMain.record (GameEvent.speedSet scMain.turnNumber ⟨0⟩ 3 (cause := .gameRule .speedIncrease))) ⟨0⟩ 6
  let gSp4 := scEveryColor (scMain.record (GameEvent.speedSet scMain.turnNumber ⟨0⟩ 4 (cause := .gameRule .speedIncrease))) ⟨0⟩ 6
  let (gMs3, _) := scAddPerm gSp3 scBear ⟨0⟩
  let (gMs3, ms3GyId) := scAddGy gMs3 scMaxSpeedCard ⟨0⟩
  let (gMs4, ms4BearId) := scAddPerm gSp4 scBear ⟨0⟩
  let (gMs4, ms4GyId) := scAddGy gMs4 scMaxSpeedCard ⟨0⟩
  let gMs4Done := Idle.settle (scActivateToStack gMs4 ⟨0⟩ ms4GyId (scIdx? gMs4 (gMs4.object! ms4GyId)).get! ms4BearId) 20
  let (gMs4Bf, ms4BfId) := scAddPerm gSp4 scMaxSpeedCard ⟨0⟩
  let gMs4Hand := addToHand gSp4 scMaxSpeedCard ⟨0⟩
  let (gMs4Ex, ms4ExObj) := gSp4.allocObject scMaxSpeedCard ⟨0⟩ .exile none
  let gMs4Lib := addToLibraryTop gSp4 scMaxSpeedCard ⟨0⟩
  -- Priority-action check (hasGameStatePriorityAction): false with no target creature, true with target creature!
  let gPrioEmpty := scEveryColor (addToGraveyard scMain scSlitherhead ⟨0⟩) ⟨0⟩ 4
  let (gPrioWithCr, _) := scAddPerm gPrioEmpty scBear ⟨0⟩
  let grantsOk :=
    (gFgDone.object! fgBearId).status.plusOnePlusOne == 2 &&
    (gEmbDone.object! embBearId).status.plusOnePlusOne == 2 &&
    !gPrioEmpty.hasGameStatePriorityAction ⟨0⟩ &&
    gPrioWithCr.hasGameStatePriorityAction ⟨0⟩ &&
    !gMs3.hasScavenge (gMs3.object! ms3GyId) &&
    (scIdx? gMs3 (gMs3.object! ms3GyId)).isNone &&
    (gMs4Done.object! ms4BearId).status.plusOnePlusOne == 3 &&
    gMs4Bf.hasScavenge (gMs4Bf.object! ms4BfId) &&
    !gMs4Hand.hasScavenge (handCardNamed gMs4Hand ⟨0⟩ "Max Speed Scavenge Test") &&
    !gMs4Ex.hasScavenge (gMs4Ex.object! ms4ExObj.id) &&
    !gMs4Lib.hasScavenge (gMs4Lib.object! (gMs4Lib.player ⟨0⟩).library.back!)
  -- (iv) Layer 6 removals (`loseAllAbilities`, wildcard `loseKeywords`, selective `loseKeywords`),
  --      CR 613.7a timestamps, CR 101.2 `cantHaveKeywords`, CR 613.8 dependencies,
  --      `"with"` / `"without scavenge"` predicates, `"no abilities"` exclusion, & Morph masking (CR 708.2a)
  let (gAll0, allId) := scAddGy (addPermanent scMain scStaticLoseAll ⟨0⟩ ⟨0⟩) scDualDistinct ⟨0⟩
  let (gWild0, wildId) := scAddGy (addPermanent scMain scStaticLoseWildcard ⟨0⟩ ⟨0⟩) scDualDistinct ⟨0⟩
  let (gSel0, selId) := scAddGy (addPermanent scMain scStaticLose1G ⟨0⟩ ⟨0⟩) scDualDistinct ⟨0⟩
  let selCosts := gSel0.scavengeCosts (gSel0.object! selId)
  let (gTsA, tsAId) := scAddGy (addPermanent (addPermanent scMain scStaticLose1G ⟨0⟩ ⟨0⟩) scStaticGrant1G ⟨0⟩ ⟨0⟩) scBear ⟨0⟩
  let (gTsB, tsBId) := scAddGy (addPermanent (addPermanent scMain scStaticGrant1G ⟨0⟩ ⟨0⟩) scStaticLose1G ⟨0⟩ ⟨0⟩) scBear ⟨0⟩
  let (gCh0, chId) := scAddPerm (addPermanent (addPermanent scMain scCantHave1G ⟨1⟩ ⟨1⟩) scStaticBfGrant ⟨0⟩ ⟨0⟩) scDualDistinct ⟨0⟩
  let chCosts := gCh0.scavengeCosts (gCh0.object! chId)
  let (gDepA, depAId) := scAddPerm (addPermanent (addPermanent scMain scDepVigilance ⟨0⟩ ⟨0⟩) scStaticBfGrant ⟨0⟩ ⟨0⟩) scBear ⟨0⟩
  let (gDepB, depBId) := scAddPerm (addPermanent (addPermanent scMain scStaticBfGrant ⟨0⟩ ⟨0⟩) scDepVigilance ⟨0⟩ ⟨0⟩) scBear ⟨0⟩
  let gPred0 := addPermanent (addPermanent (addPermanent (addPermanent scMain scPredBuff ⟨0⟩ ⟨0⟩)
    scWithoutCantBlock ⟨0⟩ ⟨0⟩) scSlitherhead ⟨1⟩ ⟨1⟩) scBear ⟨1⟩ ⟨1⟩
  let predSl := namedPermanent gPred0 "Slitherhead Scavenge Test"
  let predBear := namedPermanent gPred0 "Bear Scavenge Test"
  let gM0 := addToHand (scEveryColor scMain ⟨0⟩ 8) scMorphScavenge ⟨0⟩
  let mCardId := (handCardNamed gM0 ⟨0⟩ "Morph Scavenge Test").id
  let gMRes := Idle.settle
    (mustApply (mustApply (mustApply gM0 ⟨0⟩ (.cast mCardId)) ⟨0⟩ (.announceAlternativeCast true)) ⟨0⟩ .pay) 20
  let mPerm? := gMRes.battlefield.find? (fun o => o.status.faceDown && gMRes.controlledBy o ⟨0⟩)
  let morphOk :=
    match mPerm? with
    | some mp =>
      !gMRes.hasScavenge mp &&
      (scIdx? gMRes mp).isNone &&
      (let gMNext := scEveryColor (scNextMainOf gMRes ⟨0⟩) ⟨0⟩ 6
       let gTurnUp := Idle.settle (mustApply (mustApply gMNext ⟨0⟩ (.activate mp.id 0)) ⟨0⟩ .pay) 20
       let upObj := gTurnUp.object! mp.id
       !upObj.status.faceDown &&
       gTurnUp.hasScavenge upObj &&
       !gTurnUp.objectHasNoAbilities upObj)
    | none => false
  let layer6Ok :=
    !gAll0.hasScavenge (gAll0.object! allId) &&
    !gWild0.hasScavenge (gWild0.object! wildId) &&
    selCosts == #[CostSpec.ofMana (ManaCost.ofGenericAndColor 2 .black)] &&
    gTsA.hasScavenge (gTsA.object! tsAId) &&
    !gTsB.hasScavenge (gTsB.object! tsBId) &&
    chCosts == #[CostSpec.ofMana (ManaCost.ofGenericAndColor 2 .black)] &&
    gDepA.hasVigilance (gDepA.object! depAId) &&
    gDepB.hasVigilance (gDepB.object! depBId) &&
    gPred0.power predSl == 3 &&
    !gPred0.objectHasNoAbilities predSl &&
    gPred0.power predBear == 2 &&
    gPred0.mayDeclareAsBlocker predSl &&
    !gPred0.mayDeclareAsBlocker predBear &&
    morphOk
  -- (v) 3-player FFA multiplayer (incl. CR 800.4a departed activator's Scavenge exiled from stack)
  let g3p0 := skipTo miniThreePlayer .precombatMain 40
  let ap3 := g3p0.activePlayer
  let opp3 := (g3p0.livingOpponents ap3)[0]!.id
  let (g3p1, cr3Id) := scAddPerm (scEveryColor g3p0 ap3 6) scBear opp3
  let (g3p2, gol3Id) := scAddGy g3p1 scDeadbridgeGoliath ap3
  let g3pStack := scActivateToStack g3p2 ap3 gol3Id (scIdx? g3p2 (g3p2.object! gol3Id)).get! cr3Id
  let g3pDone := Idle.settle g3pStack 20
  let g3pConcede := Idle.settle (mustApply g3pStack ap3 .concede) 20
  let threePlayerOk :=
    g3pStack.stack.size == 1 &&
    (g3pDone.object! cr3Id).status.plusOnePlusOne == 5 &&
    !g3pConcede.over &&
    !g3pConcede.stillInGame ap3 &&
    g3pConcede.stack.isEmpty &&
    (g3pConcede.object! cr3Id).status.plusOnePlusOne == 0
  -- (vi) Two-Headed Giant: per-head graveyard & mana isolation (CR 702.97a / 109.5 / 810.5 —
  --      teammate cannot activate your graveyard's Scavenge), while you CAN target your
  --      teammate's Hexproof creature (CR 702.11b / 102.3 — a teammate is not an opponent)!
  let g2h0 := skipTo miniTwoHeadedGiant .precombatMain 40
  let p0 := g2h0.activePlayer
  let mate := (g2h0.livingPlayers.find? fun pl => pl.id != p0 && g2h0.areTeammates p0 pl.id).get!.id
  let (g2h1, mateHexId) := scAddPerm (scEveryColor (scEveryColor g2h0 p0 6) mate 6) scHexproofBear mate
  let (g2h2, p0SlId) := scAddGy g2h1 scSlitherhead p0
  let p0SlIdx := (scIdx? g2h2 (g2h2.object! p0SlId)).get!
  let g2hMatePrio := mustApply g2h2 p0 .pass
  let g2hDone := Idle.settle (scActivateToStack g2h2 p0 p0SlId p0SlIdx mateHexId) 20
  let twoHgOk :=
    !(g2hMatePrio.activateAbility mate p0SlId p0SlIdx).isOk &&
    (g2hDone.object! mateHexId).status.plusOnePlusOne == 1
  -- (vii) `Game.replayEvents` determinism across Varolz + Deadbridge Goliath + non-commuting CR 616.1!
  let (gRep0, repId) := scAddPerm
    (addPermanent (addPermanent (addPermanent (scEveryColor scMain ⟨0⟩ 8) scVarolz ⟨0⟩ ⟨0⟩)
      scHardenedScales ⟨0⟩ ⟨0⟩) scDoublingSeason ⟨0⟩ ⟨0⟩)
    scBear ⟨0⟩
  let (gRep1, repGolId) := scAddGy gRep0 scDeadbridgeGoliath ⟨0⟩
  let repCheapIdx := ((gRep1.activatedAbilitiesOf (gRep1.object! repGolId)).findIdx?
    (fun a => a.isScavenge && a.cost.manaCost == ManaCost.ofGenericAndColors 2 [Color.green, Color.green])).get!
  let gRepStack := scActivateToStack gRep1 ⟨0⟩ repGolId repCheapIdx repId
  let gRepPaused := mustApply (mustApply gRepStack ⟨0⟩ .pass) ⟨1⟩ .pass
  let gRepEnd :=
    match gRepPaused.pending with
    | .chooseReplacement p choices =>
      match choices.find? (fun (c : ReplacementId) => c.kind == ReplacementEffectKind.extraPlusOneCounter) with
      | some scId => Idle.settle (mustApply gRepPaused p (.chooseReplacement scId)) 20
      | none => Idle.settle gRepPaused 20
    | _ => Idle.settle gRepPaused 20
  let replayed := Game.replayEvents gRepEnd.events
  let replayOk :=
    (gRepEnd.object! repId).status.plusOnePlusOne == 12 &&
    (replayed.object! repId).status.plusOnePlusOne == 12 &&
    scInExile gRepEnd "Deadbridge Goliath Scavenge Test" &&
    scInExile replayed "Deadbridge Goliath Scavenge Test" &&
    replayed.events.size == gRepEnd.events.size
  copyOk && textChangeOk && grantsOk && layer6Ok && threePlayerOk && twoHgOk && replayOk

end Mtg.Engine.Tests.Scavenge
