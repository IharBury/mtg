import Mtg.Engine.Tests.CardModelGuards
import Mtg.Engine.Tests.CardGuardsA
import Mtg.Engine.Tests.CardGuardsB
import Mtg.Engine.Tests.CatalogGuards
import Mtg.Engine.Tests.CatalogHobbitGuards
import Mtg.Engine.Tests.GameGuards
import Mtg.Engine.Tests.Fixtures
import Mtg.Engine.Tests.Events

/-!
# Compile-time smoke tests for the engine.

This module re-exports the `Mtg.Engine.Tests.*` files. Declarations stay in
`namespace Mtg.Engine.Tests`, so `import Mtg.Engine.Tests` and `Tests.started`
keep working.

- `CardModelGuards`: `Mtg.Engine.CardModel` value/AST `#guard`s (relocated out of precompiled `CardModel`)
- `CardGuardsA`, `CardGuardsB`: parallel shards of cross-abstraction `Mtg.Engine.Card` `#guard` regression tests (relocated out of precompiled `OracleParser`)
- `CatalogGuards`: core `Catalog.lean` helper and individual-card spot `#guard`s (relocated out of catalog modules)
- `CatalogHobbitGuards`: `Catalog/Hobbit.lean` & `Catalog/HobbitEternal.lean` parse `#guard`s (relocated so `Catalog/` has zero dependency on `Tests/Builders`)
- `GameGuards`: `Mtg.Engine.Game` / `Deck` / `Rng` `#guard`s (relocated out of precompiled `Game`)
- `Common`: `#guard`-free shared gameplay, FRA, MSH, and ruling helpers
- `RulingLookup`: `#guard`-free FRA, TRK, and TRC ruling lookup helpers (`fraRuling`, `trkRuling`, `trcRuling`)
- `SharedFixtures`: `#guard`-free extracted Hobbit scenario fixtures decoupling test suites from sibling `#guard` files
- `RealityFractureFixtures`, `StarTrekFixtures`, `StarTrekCommanderFixtures`: `#guard`-free per-set scenario fixtures decoupling FRA/TRK/TRC ruling suites and `Demo/RenderTestsB` from `#guard`-bearing set suites
- `Helpers`: fixtures, start-of-game setup, and idle-action helpers
- `CardText`: catalog summary and printed-text smoke tests
- `Turns`: turn structure, cleanup, and basic combat or bolt smoke tests
- `Mulligans`: London mulligans, multiplayer combat, and Brawl
- `Activation`: activated abilities, exile play, granted trample, and becomes-blocked
- `Auras`: mana helpers, counters, Auras, the legend rule, and enters triggers
- `Combat`: modal activation, combat damage assignment, and Warg Tactics
- `Equipment`: Equipment, attach choices, and Beorn's Hospitality
- `Damage`: divided damage, activated pumps, and dies triggers
- `AttackTriggers`: attack triggers that copy P/T, grant trample, or scry
- `Adventures`: adventurer cards and blocking restrictions
- `CastTriggers`: cast triggers, additional costs, and activated keyword grants
- `Elves`: Elf lords, scry pumps, and restricted-mana abilities
- `Pathmaker`: mana-payment heuristics and characteristic-defining P/T
- `Fight`: fight spells, landfall pumps, and APNAP dies triggers
- `Removal`: unblockable, exile-instead, Ferocious, and draw-and-lose-life
- `Abilities`: additional costs, graveyard activations, mass effects, and MSH smokes
- `Cycling`: typecycling, menace, cost reductions, and linked exile
- `Targets`: optional and sequential spell targets
- `Effects`: tokens, sequenced resolution effects, and Sagas
- `Leaving`: a player leaving a multiplayer game (CR 800.4)
- `Marvel`: MSH connive, teamwork, Power-up, and wards
- `ParseOracleA`, `ParseOracleB`, `ParseOracleC`: printed-card parsing, Oracle normalization, Stage 4/5 round-trips, and catalog AST checks
- `MayCast`: casting from a graveyard, from hand, and from an impulse
- `Draw`: fixed draws, counted draws, mana spent, and the opponent's draw offer
- `ReturnToHand`: graveyard cards, permanents, milled subtypes, and the source
- `Put`: linked exile, a graveyard nonland, the source, noted lands,
  a discarded land, and cards from hand via unified `ObjectExpr`
- `AddMana`: printed mana, and {G} for each charge counter on the source
- `Destroy`: opponents' artifacts and enchantments, a permanent dealt
  damage, and the announced creature noted for amass
- `Discard`: the controller's cards or hand, each opponent, the announced
  opponent, and a discard after mana was spent
- `TriggerFight`: the source fighting up to one creature, and the
  Equipment host dealing damage equal to its power
- `Grant`: double strike for equipped attackers, and protection from
  everything when the source was cast
- `GainLife`: a fixed amount, the targeted card's power, one life per
  permanent destroyed, one life per other creature, and life per attached
  Equipment via unified `ValueExpr`
- `LoseLife`: a fixed amount for the controller, the announced opponent,
  or each opponent, and one life per burden counter on the source
- `Mill`: the controller, the announced player, the player who lost life,
  remembered cards, and each opponent
- `RemoveCounters`: a hope counter from the source, and every counter
  from the enchanted creature
- `RevealFromHand`: the opponent's hand with an exile until the source
  leaves, and a counted reveal from the announced player's hand
- `RevealLibrary`: the top cards and a random creature, revealing until a
  creature, revealing until a Saga, and exiling until an instant or sorcery
- `SearchLibrary`: a Forest onto the battlefield, a basic land into hand,
  a basic land you may put on top, and a Dragon from hand or library
- `Tap`: any number of Humans, the enchanted creature, and the announced
  permanent while it is still on the battlefield
- `Lose`: indestructible until end of turn, and all abilities while the
  source remains
- `Cant`: can't be blocked this turn, and can't untap while you control
  the source
- `PutOnLibrary`: which card is put on a library via unified `ObjectExpr`
- `SetBasePT`: a fixed base power and toughness, and another creature's
  base power and toughness equal to this creature's via unified `ValueExpr`
  and `ObjectExpr`
- `Untap`: the announced permanent, the source, the enchanted creature,
  the target while the source remains, and each attacking creature
- `Modes`: Alliance, Gollum, and chosen up-to-X modes
- `Chapter`: printed Saga chapters resolved via unified `Instruction`
- `Cases`: Case cards (CR 720) and `Solved` (CR 702.169) static, triggered, and activated abilities, round-trips, LKI, mana abilities, phasing, control change, Layer 6 ability loss, and copyability
- `Evolve`: Evolve (CR 702.100a–d) power/toughness comparisons, intervening-if & LKI, `"evolves"` triggers & CR 616.1 counter replacements, noncreature guards, cumulative instances, and `Darwin, Adaptive Mutant`
- `Infinity`: `∞` (Infinity, CR 702.186a–b) and Harness (CR 701.64a–b) static Layer-6 ability granting across keywords, activated (incl. mana & Exhaust), triggered (incl. LKI, state, and mana triggers), and static abilities, explicit wording equivalence, canonical `ToOracle` round-trips, off-battlefield/unharnessed guards, idempotence, persistence, CR 613.7a timestamps, and non-copiability
- `MaxSpeed`: Max speed (CR 702.178a–b) static Layer-6 ability granting across keywords, activated (incl. mana, Exhaust, Equip with cost reduction, modal, and linked mana-spent triggers), triggered (incl. LKI, state, and mana triggers), and static abilities on the battlefield and in non-battlefield zones where granted abilities state they function (CR 702.178b), negative off-battlefield guards, explicit CR 702.178a wording equivalence, canonical `ToOracle` round-trips, control change, phasing, Layer 6 ability loss, CR 613.7a timestamps, copies, and quoted Equipment grants
- `Monstrosity`: Monstrosity (CR 701.37a–c) idempotence, `N = 0` & counter-prevention behavior, counter doubling & pause-safe CR 616.1 interactive replacement choices, noncreature permanents, non-copiable designation persistence & leave-battlefield reset, `"monstrous"`/`"non-monstrous"` predicates & activation restrictions, `"becomes monstrous"` triggers (self, controlled, batch, Aura host), linked `X` across triggered (incl. LKI, copy, divided damage, counted targets, target predicates), static, activated, and mana abilities, scope isolation, and `replayEvents` determinism
- `Afterlife`: Afterlife (CR 702.135a–b) parser & canonical `ToOracle` round-trips, exact `1/1` white and black Spirit creature tokens with flying, `Afterlife 0`, noncreature/token/stolen/face-down/phasing/exile-replacement/non-battlefield/multiplayer paths, cumulative multiple instances & batching, *Afterlife Insurance*, Layers 1a/3/6 (copies, text-change immunity, Equipment/Aura/Emblem/mechanic-label/Backup grants, removals, timestamps, `cantHaveKeywords`, dependencies), CR 603.2d death-trigger doubling, CR 616.1 token replacements, and `replayEvents` determinism
- `Intimidate`: Intimidate (CR 702.13a–c) parser & canonical `ToOracle` round-trips, `ColorSet.sharesColor` (CR 105.2c), all five colors, multicolored/colorless/Devoid/face-down/color-indicator evasion, artifact blockers, CR 702.13c redundancy, CR 509.1b–c/h combat & combined Flying/Menace/Skulk/Shadow evasions, planeswalker attacks, Two-Headed Giant CR 810.7 joint blocking, Layers 1a/3/4/5/6 (copies, text-change immunity, artifact type changes, color changes, grants, removals, timestamps, `cantHaveKeywords`, dependencies, predicates), and `replayEvents` determinism
- `Horsemanship`: Horsemanship (CR 702.31a–c) parser & canonical `ToOracle` round-trips, core evasion & blocking asymmetry (horsemanship creatures can block non-horsemanship creatures while obeying Flying/Shadow/Fear/Intimidate/Skulk/Protection), face-down Morph masking (CR 708.2a), CR 702.31c redundancy, CR 509.1b–c/h combat & combined evasions, planeswalker attacks, Two-Headed Giant CR 810.7 joint blocking, Layers 1a/3/6 (copies, text-change immunity, global/tribal/Equipment/Aura/Emblem/mechanic-label/Backup/temporary/indefinite/token/shared-keyword grants, removals, timestamps, `cantHaveKeywords`, dependencies, `"with"`/`"without horsemanship"` predicates including *Rolling Earthquake*), and `replayEvents` determinism
- `Bushido`: Bushido (CR 702.45a–b) parser & canonical `ToOracle` round-trips, core blocking & becoming-blocked trigger semantics (CR 509.3a/c, multi-blocked single trigger, APNAP ordering, planeswalker attacks, `Bushido 0`, First strike/Double strike/Trample/Lifelink combat timing), until-EOT persistence & cleanup expiry (CR 514.2), multiple combats per turn, mid-stack resolution edge cases (blocker removed, ability loss CR 113.7a, controller change, leave/blink CR 400.7, phasing CR 702.26b, crewed Vehicles), CR 702.45b cumulative multiple instances & *Stifle*, Layers 1a/3/6/7b–7d (copies, text-change immunity, global/tribal/Equipment/Aura/Emblem/token/mechanic-label/Backup grants, removals, timestamps, `cantHaveKeywords`, dependencies, `"with"`/`"without bushido"` predicates, base P/T setting & P/T switching), face-down Morph masking (CR 708.2a), CR 603.2d trigger doubling, Two-Headed Giant CR 810.7 joint blocking, and `replayEvents` determinism
- `Poisonous`: Poisonous (CR 702.70a–b) parser & canonical `ToOracle` round-trips, core combat-damage-to-player trigger semantics (fixed `N` poison counters via stack with priority before placement, non-trigger guards for blocked/0-power/planeswalker/noncombat/prevented damage, partial prevention, damage doubling, Trample incl. simultaneous lethal combat death CR 113.7a, First strike & Double strike step timing, `Poisonous 0`), CR 104.3d / 704.5c SBA timing & contrast with Toxic/Infect, life locks, *Platinum Angel*, player protection vs. unpreventable damage, *All Will Be One* & *Corrupted*, mid-stack source changes (CR 113.7a / 400.7 / 702.26b), crewed Vehicles & extra combats, CR 702.70b cumulative multiple instances (*Virulent Sliver*, *Snake Cult Initiation*, *Stifle*, temporary grants), Layers 1a/3/6 (copies, text-change immunity, global/tribal/Equipment/Aura/Emblem/token/mechanic-label/Backup grants, removals, timestamps, `cantHaveKeywords`, dependencies, `"with"`/`"without poisonous"` predicates), face-down Morph masking (CR 708.2a), CR 603.2d trigger doubling, 3-player FFA multiplayer, Two-Headed Giant CR 810.8d / 810.10 15-poison team loss, and `replayEvents` determinism
- `Ingest`: Ingest (CR 702.115a–b) parser & canonical `ToOracle` round-trips, core combat-damage-to-player trigger semantics (exiling the top card of the damaged player's library face up per CR 406.3 via the stack with priority before exile and CR 400.7 new object identity, fixed 1 card independent of damage amount, safe empty-library resolution without CR 704.5b loss, non-trigger guards for blocked/0-power/planeswalker/noncombat/prevented/redirected damage, partial prevention, damage doubling, Trample incl. simultaneous lethal combat death CR 113.7a, First strike & Double strike step timing), Infect/Toxic/Poisonous/Lifelink/Devoid-vs-protection interactions, life locks, library-to-exile trigger reactions, resolution-time top-card evaluation, mid-stack source changes (CR 113.7a / 400.7 / 702.26b), crewed Vehicles & extra combats, CR 702.115b cumulative multiple instances (printed duplicates, tribal lords + Aura, *Stifle*, temporary grants, 1-card library exhaustion), Layers 1a/3/6 (copies, text-change immunity, global/tribal/Equipment/Aura/Emblem/token/mechanic-label/Backup grants, removals, timestamps, `cantHaveKeywords`, dependencies, `"with"`/`"without ingest"` predicates), face-down Morph masking (CR 708.2a), CR 603.2d trigger doubling, 3-player FFA multiplayer (incl. CR 800.4 departed-player guard), Two-Headed Giant per-head library isolation (CR 810.5; CR 805.10b / 805.10e via CR 810.7), and `replayEvents` determinism
- `Frenzy`: Frenzy (CR 702.68a–b) parser & canonical `ToOracle` round-trips, core "attacks and isn't blocked" trigger semantics (CR 509.1h / 509.3g: `+N/+0` power-only pump via stack with priority before combat damage, non-trigger guards for blocked/multi-blocked/blocker-removed/blocking/blocked-Trample/Sneak-after-blockers, Myriad entering attacking before Declare Blockers CR 509.3g, unblocked vs. blocked planeswalker attacks, `Frenzy 0`, 0-power/First strike/Double strike/Lifelink/Infect timing), until-EOT persistence & cleanup expiry (CR 514.2), multiple combats per turn, mid-stack source changes (CR 113.7a / 400.7 / 702.26b, crewed Vehicles), CR 702.68b cumulative multiple instances (printed duplicates, mixed CR 603.3b trigger ordering, *Stifle*, dual *Frenzy Sliver*s, printed + lord + Equipment, temporary grants), Layers 1a/3/6/7b–7d (copies, text-change immunity, *Frenzy Sliver*/tribal/Aura/Emblem/token/mechanic-label/Backup grants, removals, timestamps, `cantHaveKeywords`, dependencies, `"with"`/`"without frenzy"` predicates, base P/T setting & P/T switching), face-down Morph masking (CR 708.2a), CR 603.2d trigger doubling (permanent doubler vs. attack-trigger-only non-doubling per CR 509.3g), 3-player FFA multiplayer (incl. CR 506.4c / 509.1h / 800.4 departed-defender unblocked triggers before & during Declare Blockers), Two-Headed Giant joint blocking & shared team life total (CR 810.7 / 805.10d / 810.9), and `replayEvents` determinism
- `Afflict`: Afflict (CR 702.130a–b) parser & canonical `ToOracle` round-trips, core "becomes blocked" trigger semantics (CR 509.1h / 509.3c: defending player loses `N` life via stack with priority before combat damage, single trigger on multi-block, lethal CR 704.5a SBA kill in Declare Blockers, non-trigger guards for unblocked/blocking/Sneak-after-blockers/idle creatures), loss-of-life vs. damage & targeting distinctions (CR 119.3 / 119.8 / 120.3: bypasses damage prevention & player Hexproof, no Lifelink/Infect interaction, honors `cantLoseLife` (CR 119.8) & `lifeTotalCantChange`, life-loss doubling replacement, opponent-life-loss trigger reactions, and `Afflict 0` zero-loss behavior), planeswalker attacks (CR 506.2 / 506.4c / 508.5), Myriad entering attacking before Declare Blockers, Trample/First strike/Double strike/0-power/extra-combat/Vehicle paths, mid-stack source & CR 506.4c / 508.5 defending-player handling (blocker removed, ability loss CR 113.7a, death/bounce/blink CR 400.7, 3-player FFA removal from combat/phasing CR 702.26b/control change, planeswalker-destroyed-before vs. after attacker removal, and CR 800.4a departed defending player), CR 702.130b cumulative multiple instances (printed duplicates, mixed CR 603.3b trigger ordering, *Stifle*, dual lords, printed + lord + Equipment, temporary grants with cleanup expiry), Layers 1a/3/6 (copies, text-change immunity, tribal/Aura/Emblem/token/mechanic-label/Backup grants, removals, timestamps, `cantHaveKeywords`, dependencies, `"with"`/`"without afflict"` predicates), face-down Morph masking (CR 708.2a), CR 603.2d trigger doubling (permanent doubler vs. attack-trigger-only non-doubling per CR 509.3c), 3-player FFA multiplayer, Two-Headed Giant joint blocking, shared team life total & team `cantLoseLife` (CR 810.7 / 805.10b,d,e / 810.8a / 810.9a,h), and `replayEvents` determinism
- `Rampage`: Rampage (CR 702.23a–c) parser & canonical `ToOracle` round-trips, core "becomes blocked ... beyond the first" scaling (CR 509.1h / 509.3c: single trigger on multi-block, 1/2/3/4 blockers, `Rampage 0`, non-trigger guards for unblocked/blocking/Sneak-after-blockers/idle creatures), Myriad, planeswalker attacks incl. CR 506.4c planeswalker destruction, Trample/First strike/Double strike/Menace/Lifelink/Infect/0-power/Vehicle & CR 115.10 non-targeting paths, CR 702.23b single resolution-time calculation (blockers removed/phased/de-creatured or added before vs. after resolution, locked-in bonus per CR 611.2d, zero clamp), mid-stack attacker changes (CR 113.7a ability loss, CR 400.7 leave/blink, CR 702.26b phasing, CR 506.4 removal from combat / control change / de-creaturing while blockers stay blocking creatures per CR 509.1g, CR 800.4a departed defender), cleanup expiry (CR 514.2) & multiple combats per turn, CR 702.23c cumulative multiple instances (printed duplicates, mixed CR 603.3b ordering, mid-stack blocker removal between two triggers, *Stifle*, dual lords, printed + lord + Equipment, temporary grants), Layers 1a/3/6/7b–7d (copies, text-change immunity, `setBasePT`/`switchPT`, tribal/Aura/Emblem/token/mechanic-label/Backup grants, removals, CR 613.7b timestamps, `cantHaveKeywords`, dependencies, `"with"`/`"without rampage"` predicates), face-down Morph masking (CR 708.2a / 708.8), CR 603.2d trigger doubling (permanent doubler vs. attack-trigger-only non-doubling per CR 509.3c), 3-player FFA multiplayer, Two-Headed Giant joint blocking across both defending teammates (CR 810.7 / 805.10d), and `replayEvents` determinism
- `Count`: `Condition.cmp` compares two `ValueExpr`s, including how many objects an `ObjectExpr` names
- `Step`: upkeep, end-step, and first-main triggers
- `Death`: dies triggers
- `ThisAttack`: attack triggers
- `EnterOrAttack`: enters-or-attacks triggers
- `Watch`: watch triggers
- `YouAttack`: “whenever you attack” triggers
- `Casting`: “whenever you cast …” triggers
- `Resource`: draw, discard, life, and +1/+1-counter triggers
- `Reflexive`: a reflexive queued now, after the Plan is sacrificed, after a mill, and an attack pump armed for this turn
- `Pay`: mana, and a sacrificed or discarded object, paid via unified `CostSpec`
- `Sacrifice`: who sacrifices and which permanent via unified `ObjectExpr`
- `PutCounters`: what counter is put and who receives it via unified `CounterOp` and `ObjectExpr`
- `BecomeArtifact`: who becomes an artifact until end of turn via unified `ObjectExpr`
- `BecomePrepared`: who becomes prepared via unified `ObjectExpr`
- `Exile`: which cards are exiled via unified `ObjectExpr`
- `EvalExpr`: Phase 2 pure expression algebra (`Expr`), Stage-4 sub-grammars, live + LKI `EvalExpr`, generalized `TokenSpec`, and `ManaSpec`
- `CostKeywords`: Phase 4 compositional `CostSpec`, parameterized `KeywordAbility`, CR 122.1b keyword counters, Layer 3 text changes, CR 606.5–6 net loyalty, `StaticAbility.cantBeBlocked`, and compositional `Ward`
- `ActivatedMana`: Phase 5 unified `ActivatedAbility`, CR 305.6–7 intrinsic basic-land mana & subtype-setting removal, CR 605.1a 4-criteria mana abilities, per-ability Boast/Exhaust/Power-up limits, extended `SpellRiderSpec`, declarative cost reductions, and CR 106.7 Reflecting Pool / Exotic Orchard
- `StaticAbilities`: Phase 6 stratified 6-constructor `StaticAbility`, Layer 3 text changes, Layer 6 Humility & CR 613.8 dependency, CR 707.9d copy CDA stripping, Layer 7a/7b ordering, command-zone statics, CR 303.4a Aura `enchantRestriction`, migrated keywords/Boast/split-second, and novel parsed static abilities
- `TriggeredAbilities`: Phase 7 unified `TriggerPattern` & pattern-driven `matchTriggers`, CR 603.10a–f look-back & `.or` two-pass deduplication, CR 603.4 `interveningIf?` vs. CR 603.2 `.whenCond`, CR 605.1b triggered mana abilities, CR 700.1 `BatchGrouping`, CR 715.2b/d dynamic Layer-6 Saga chapters, per-trigger modal choices (`Instruction.chooseModes`), Path of Ancestry via `triggeredAbilities`, and `CardDef.modellingError?` trigger validation
- `Interpreter`: Phase 8 unified `Instruction` AST, lexical `ContinuationFrame.stepEnv` (CR 608.2c / 614.6) across non-commuting CR 616.1 replacements, excess damage, compositional Recruit, CR 701.44a/c & CR 400.3 Explore, folded Empower Jace, unified `ModalSpec` & Layer-3 `HasTextChange`, `GrantedAbility` tokens, and compositional `Parser.parseEffectComp`
- `Events`: the game event log, conditions read from it, and trigger and replacement matching
- `StarTrek`: Star Trek (TRK) Station/Spacecraft, Beam me up, facing a dilemma, Assimilate, Discover, Sunburst, strange new worlds, and TRK static/replacement rules
- `StarTrekCommander`: Star Trek Commander (TRC) rebound, suspend, manifest, exert, goad, hideaway, multikicker, squad, replicate, undaunted, battle cry, melee, shroud, fear, extra phases, ending a phase, and TRC static/replacement rules
- `StarTrekStardates`: Star Trek Stardates (SDS) Phyrexian mana payment, static alternative costs, dual-color devotion, mill replacements, modal spell counts, opponent-hand play/reveal/ability-lock, and SDS card checks
- `MysteryBoosterCommander`: Mystery Booster Commander Edition (MBC) Rulebreaker Commander deck validation, Demonstrate, Assist, Saddle, Start your engines! / max speed, Living Weapon, player-attached Auras, named-card tokens, secret bidding, and unruled MBC card checks
- `MysteryBoosterCommanderAcorn`: Mystery Booster Commander Edition (Acorn) (MBA) Conjure (including all 13 conjured non-token cards and the Power Nine), Case (`To solve` / `Solved`), Perpetual modifiers, Forage, Celebration, once-ever triggers, second-main-phase triggers, multiple Flashback costs, and end-to-end card checks
- `SpecialGuests`: Special Guests (SPG) Darkness combat damage prevention, Dolmen Gate attacking-creature prevention, Root Maze global artifact/land enters-tapped replacement, Lord of Atlantis, Tragic Slip Morbid, Mystic Snake, Damnation, Galvanic Blast Metalcraft, Green Sun's Zenith, Warping Wail, Mind Twist, and unruled SPG card checks
- `TheZetaSet`: Secret Lair Drop: The Zeta Set (SLZ) Windfall greatest-discard draw, Price of Progress asymmetric per-player nonbasic damage, Chain of Vapor opponent-controlled copy, Soul-Guide Lantern, Split Up, Dark Ritual, Hornet Queen, Baleful Strix, Oboro, Spell Pierce, and unruled SLZ card + reprint checks
- `PromoCards`: Promo Cards (PRM) Gran-Gran tap-to-loot and Lesson cost reduction, Super Shredder leaves-the-battlefield counters, Behold the Sinister Six! distinct-name reanimation, Unlucky Cabbage Merchant Food sacrifice search, Courier of Comestibles Food search / fallback token, Sokka, Bold Boomeranger up-to-two rummage and artifact/Lesson cast counters, and PRM catalog + reprint checks
- `MarvelSuperHeroesCommander`: Marvel Super Heroes Commander (MSC) Miracle, Mayhem, Unearth, Escalate, Monstrosity, Legend-rule exemption, opponent-chosen Villainous choice, random trigger modes and targets, untargeted one-per-type sacrifice, damage redirection and prevent-all-but-N / prevent-to-counters shields, optional Behold, once-each-turn extra draw, next-spell flash, activation cost reductions, Power-up mana restriction and free first activation, and MSC catalog + ruling checks
- `MarvelUniverse`: Source Material Cards / Marvel Universe (MAR) Infect, Regenerate, Devour, Spree, Entwine, repeatable modes, Monster Role tokens and Role SBA, Populate, Nine Lives state triggers, Comeuppance reflect shields, Arachnogenesis, Opposition Agent, Dauthi Voidwalker, Primal Vigor symmetric doubling, Captain America unattach-cost divided damage, Black Panther counter movement, Saw in Half LKI halving, Lorthos/Tangle next-untap locks, and MAR card + ruling checks
- `SecretsOfStrixhaven`: Secrets of Strixhaven (SOS) Paradigm, Increment, Prepare, Casualty, Elder Dragons (Miracle, Storm, Cascade from hand, cumulative Affinity), Choreographed Sparks, Impractical Joke, Petrified Hamlet, Ral Zarek APNAP simultaneous discard and multi-coin turn skipping, Improvisation Capstone, Tester of the Tangential optional pay-`{X}` counter moving, Rubble Rouser mana-ability reflexive trigger, Pox Plague simultaneous halving, Zimone's Experiment split take, Dina's Guidance hand-or-graveyard search, Practiced Offense, Leech Collector, and SOS card + ruling checks
- `SecretsOfStrixhavenCommander`: Secrets of Strixhaven Commander (SOC) Serra Paragon, Raffine's Guidance, Quintorius, Loremaster, Ao, the Dawn Sky, Armored Skyhunter, Forgotten Ancient, Yavimaya Bloomsage // Channel, Millikin, Elementalist's Palette, Open the Way, Nils, Discipline Enforcer, Breena, the Demagogue, Defacing Duskmage // Vandal's Edit, and SOC mechanic checks
- `SecretsOfStrixhavenMysticalArchive`: Secrets of Strixhaven Mystical Archive (SOA) Royal Treatment (Royal Role token & Role SBA), Brotherhood's End, Burst Lightning, Cyclonic Rift Overload, Storm (Brain Freeze, Empty the Warrens, Flusterstorm), Pick Your Poison, Sheoldred's Edict, Subterranean Tremors, Awaken the Woods, and utility SOA card checks
- `TeenageMutantNinjaTurtles`: Teenage Mutant Ninja Turtles (TMT) Karai sneak-this-turn, Raph & Leo first-combat extra combat, Turtle Van crewed-this-turn & counter doubling, Rat King same-name reanimation, Broadcast Takeover, Raphael must-be-blocked-if-able CR 509.1c & AI blocking, Wingnut Alliance choice, Mikey & Leo once-each-turn counter draw, Dark Leo & Shredder, Renet entered-this-turn bounce, Stomped by the Foot kicker, Saved by the Shell, and Northampton Farm
- `TeenageMutantNinjaTurtlesCommander`: Teenage Mutant Ninja Turtles Commander (TMC) Split/Fuse (`Double Jump // Flying Kick`), artifact-source mana (`Coin of Mastery`), `Partner—Character select` & `Partner with` (`Bebop`/`Rocksteady`), `Leonardo, the Balance`, `Shellshock`, `Exploding Barrel`, `Continue?`, `Game Over`, `Swift Demise`, `Special Move`, `Turtle Tracks`, `Definitely Not a Turtle`, `Donnie & April`, `Study the Classics`, `Wave Goodbye`, and crowd lands
- `TeenageMutantNinjaTurtlesSourceMaterial`: Teenage Mutant Ninja Turtles Source Material / Borderless Source Material Cards (PZA) Graft (`Cytoplast Manipulator`), Modular (`Arcbound Ravager`), Riot (`Rhythm of the Wild`), `Doubling Season` effect-only counter/token doubling & Battle defense counters, `Trouble in Pairs`, `Plague of Vermin`, `All Will Be One`, `Silverclad Ferocidons`, `Ashcoat of the Shadow Swarm`, `Teleportation Circle`, `Waves of Aggression`, `Conqueror's Flail`, `Shadowspear`, `Sword of Sinew and Steel`, `Umezawa's Jitte`, and unruled `Undercity Sewers`
- `LorwynEclipsed`: Lorwyn Eclipsed (ECL) `Pyrrhic Strike` optional blight before modal choice, `Soul Immolation` mandatory blight X, `Foraging Wickermaw` color-changing mana ability, `Winnowing` per-player unshared sacrifice, `Rhys, the Evermore` variable counter removal & persist, and `Bogslither's Embrace` blight-or-pay additional cost
- `LorwynEclipsedCommander`: Lorwyn Eclipsed Commander (ECC) `Eventide's Shadow` multi-permanent variable counter removal, `Ferrafor, Young Yew` Saproling creation, `Selvala, Heart of the Wilds` strictly-greater power draw & stackless mana ability, `Slithermuse` evoke + LTB draw difference, `The Scorpion God` minus-one/minus-one death draw & end-step return, `Black Sun's Zenith` shuffle-self replacement, `Riveteers Overlook` failed-sacrifice reflexive skipping, `Fire Covenant` pay-X-life + `X = 0` divided damage, `Fertile Ground` triggered mana ability, `Kodama's Reach`, `Necroskitter`, and `Realmwalker`
- `AvatarTheLastAirbender`: Avatar: The Last Airbender (TLA) `Trusty Boomerang` grantor return, `Avatar's Wrath` airbend & non-hand cast lock, `Combustion Man` source-damage unless cost, `Diligent Zookeeper` Layer 7c per-type scaling, `The Unagi of Kyoshi Island`, and `Suki, Kyoshi Warrior` CDA power in all zones
- `AvatarTheLastAirbenderExtra`: Avatar: The Last Airbender Extra (TLE) Mentor (CR 702.134a–b & LKI), `Diaochan, Artful Beauty` opponent-chosen target slot (CR 601.2c), `Empty City Ruse` next-turn combat phase skipping (CR 614.10), `Taunting Challenge` must-be-blocked-by-all (CR 509.1c) & AI blocking, `Tectonic Split` dynamic mandatory sacrifice additional cost, `Animal Attendant` conditional mana-rider counters, `Rites of Flourishing` shared extra land play, and `Reckless Blaze`
- `MarvelsSpiderMan`: Marvel's Spider-Man (SPM) `Multiversal Passage` basic land type choice & optional 2-life payment, `Spider-Man 2099` turn-count restriction & non-hand end-step trigger, `Kraven the Hunter` greatest-power dies trigger, `Spider-Slayer, Hatred Honed`, `Shadow of the Goblin`, `With Great Power . . .` unpreventable damage redirection, `Parker Luck` mutual top-card reveal life loss, `Symbiote Spider-Man` Find New Host ability copying, `Iron Spider, Stark Upgrade` multi-artifact counter removal, and transforming MDFCs
-/
