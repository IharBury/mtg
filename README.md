# Mtg.Engine

A [Lean 4](https://lean-lang.org/) rules engine for
[*Magic: The Gathering*](https://magic.wizards.com/), built with
[Lake](https://github.com/leanprover/lean4/tree/master/src/lake).

The engine follows the *Magic: The Gathering* Comprehensive Rules **effective
6 November 2026**. The official text is published by Wizards of the Coast at:

<https://media.wizards.com/2026/downloads/MagicCompRules%2020261106.txt>

## Prerequisites

Lean is managed by [`elan`](https://github.com/leanprover/elan). Installing
`elan` and then running any Lake command inside this repository downloads the
toolchain pinned in [`lean-toolchain`](./lean-toolchain).

```sh
curl -fsSL https://elan.lean-lang.org/elan-init.sh | sh -s -- -y
export PATH="$HOME/.elan/bin:$PATH"
```

## Build

```sh
lake build
```

## Demo

`Mtg.Demo` is a console application that starts a game using the
[Hobbit Welcome Decks](https://magic.wizards.com/en/news/announcements/the-hobbit-welcome-decks)
(40-card limited) and either runs a heuristic demonstration or lets you play
interactively. Repeat `--name NAME` and `--deck COLOR` or `--deck FILE` once
per player (paired in order). COLOR is white, blue, black, red, or green
(also W, U, B, R, G). FILE is a text deck list of supported catalog card
names (optional `N` or `Nx` counts; `#` comments; `Sideboard` ignored).
Default is Chandra (red) and Nissa (green). A game needs at least two players:

```sh
lake exe mtg-demo
lake exe mtg-demo -- --name Elspeth --deck white --name Jace --deck blue
lake exe mtg-demo -- --name Alice --deck alice.txt --name Bob --deck bob.txt
lake exe mtg-demo -- --name Elspeth --deck white --name Jace --deck blue --name Liliana --deck black
lake exe mtg-demo -- --name Liliana --deck black --name Chandra --deck red --interactive
lake exe mtg-demo -- --interactive
lake exe mtg-demo -- --interactive --visible
lake exe mtg-demo -- --interactive --input opening.txt
lake exe mtg-demo -- --interactive --output session.txt
lake exe mtg-demo -- --interactive --input session.txt --output session.txt
lake exe mtg-demo -- --multiplayer
lake exe mtg-demo -- --multiplayer --visible
lake exe mtg-demo -- --multiplayer --input opening.txt
lake exe mtg-demo -- --multiplayer --output session.txt
lake exe mtg-demo -- --multiplayer --input session.txt --output session.txt
lake exe mtg-demo -- --decides Nissa
lake exe mtg-demo -- --interactive --decides Chandra
lake exe mtg-demo -- --seed 42 --fuel 200
lake exe mtg-demo -- --norandom --decides Chandra --interactive
lake exe mtg-demo -- --norandom --input opening.txt
lake exe mtg-demo -- --constructed --name Alice --deck alice.txt --name Bob --deck bob.txt
```

`--interactive` is the first named player against heuristic opponents.
`--multiplayer` lets you issue every player's actions from the console; the
prompt names who must act.
`--decides NAME` names the player who chooses who takes the first turn
(CR 103.1). By default the demo picks one at random using `--seed`.
`--constructed` validates decks as constructed play (CR 100.2a: minimum 60,
four-of except basic lands). Without it the demo is limited play (CR 100.2b),
matching the 40-card Welcome Decks.
`--norandom` stops the engine from shuffling or rolling. The demo asks who
was chosen at random to decide (unless `--decides` is set) and asks for each
later random result: `shuffle [id...]` (library order, bottom first; no ids
keeps the current order), `order [id...]` (a subset put into a zone in that
order), `pick <id>` (a randomly selected object), `random <n>` (a 0-based
index), or `flip heads` / `flip tails`. `--input` / `--output` may be used
with `--norandom` even in `--auto` so those answers can be replayed.
In `--interactive`, the first named player is prompted for `first <name>` when
they are deciding; a heuristic opponent otherwise chooses to go first.
In `--multiplayer`, the deciding player is prompted. In `--auto`, the deciding
player (heuristic) chooses to go first.
`--input FILE` (one command per line) runs those commands first in either
interactive mode, then further commands come from the console. Lines that
start with `--` are additional flags instead of commands. `--output FILE`
writes accepted game-state commands from the input file and from the console
(one per line), so a session can be replayed with `--input`. When `--output`
is a different file, flags read from `--input` are written first. Incorrect
commands and commands that do not change the game (`state`, `quit`, `help`,
`visible`) are omitted. `autopay` is written as the individual `tap` and `pay`
commands it performs. `your turn`, `my turn`, `main phase`, and `attack step`
keep passing until the named step (or until a player must take a non-pass
action). Those shortcuts and `ignore` only pass for the player who issued
them; other players may still act. Other players' pass-until shortcuts
(written as `pass` sequences) do not interrupt those commands. `ignore`
keeps passing until your next main phase and is not interrupted at all.
Those shortcuts are written as the individual `pass` commands they perform.
`your turn`, `my turn`, `main phase`, and `ignore` use `noattack` when
declaring attackers; `noblock` is used when that is the only legal declaration. When `--input` and `--output` are the same file, the
existing flags and commands are replayed and new accepted console commands
are appended. After those commands are exhausted (or when no input file is
given), a cost with only one legal payment is paid automatically; the demo
writes the individual commands (`tap`, `pay`, `sacrifice`) to `--output`.
Put `--decides NAME` among the input-file flags (or pass it on the command
line) and `first <name>` after those flags when the first named player is
the one deciding, so a replay asks the same player.

In either interactive mode, `visible` prints the board as the acting player
sees it (other players' hand sizes but not the cards themselves). `visible on`
(or the `--visible` flag) keeps `state` and later log/zone updates in that
player view. With `--interactive`, that player is the first named player; with
`--multiplayer`, the view follows whoever currently must act.

## Project layout

| Path | Purpose |
| --- | --- |
| `docs/` | Architecture documentation covering the system overview, card/ability AST, compositional Oracle parser, event-sourcing model, runtime evaluation, formal function contracts & proof suites, and a rule-by-rule Comprehensive Rules support matrix (`docs/comprehensive-rules.md`, `docs/comprehensive-rules/`). |
| `lakefile.toml` | Lake package (`Mtg.Engine` top-level library; precompiled `dynlib`s `Mtg.Engine.OracleData`, `Mtg.Engine.CardBase`, `Mtg.Engine.CardModel`, `Mtg.Engine.CardPrint`, `Mtg.Engine.OracleParserCore`, `Mtg.Engine.OracleParser`, `Mtg.Engine.GameData`, `Mtg.Engine.GameCore`, `Mtg.Engine.GameReplay`, `Mtg.Engine.ManaFlow`, `Mtg.Engine.Game`, `Mtg.Engine.Agent`, and `MtgDemoCore`; leaf `plugin`s `Mtg.Engine.Catalog` and precompiled `Mtg.Engine.Fixture`; non-precompiled `Mtg.Engine.CardRepr` and `MtgDemo`; and the `mtg-demo` and `oracle-roundtrip` executables). |
| `lean-toolchain` | Pinned Lean toolchain version. |
| `Mtg/Engine.lean`, `Mtg/Engine/` | The `Mtg.Engine` library. |
| `Mtg/Engine/Card/`, `Mtg/Engine/Card/Parser/` | Unified CR-aligned card, ability, expression, cost, keyword, and instruction ASTs, canonical `ToOracle` printer, and the 5-stage compositional Oracle parser. |
| `Mtg/Engine/Catalog/` | Oracle cards used by the demo decks (engine remains card-agnostic). Follows official Gatherer Oracle text; when Scryfall does not match Gatherer, Gatherer is authoritative. |
| `Mtg/Engine/Proofs.lean`, `Mtg/Engine/Proofs/` | Non-precompiled Tier-B kernel-checked formal proof suites covering primitives, subtypes, decks, mana, Card AST traversals, parser scanning, `StateIndex`, reducers/replay, CR 613 layers, replacement loops, `ManaSolver`, rules pipelines/trampoline, and Agent/Demo contracts. |
| `Mtg/Engine/Tests/` | Compile-time engine smoke tests, card-model guards, test builders, and regression suites. |
| `Mtg/Demo.lean`, `Mtg/Demo/` | Console demonstration, text rendering, Welcome Deck lists, and deck-list file parsing. |
| `Mtg/OracleRoundtrip.lean` | `lake exe oracle-roundtrip`: verifies full-catalog invariants, FRA/SOS/SOC prepare-face completeness, spot-check `Mtg.Demo.supportedCard?` lookups and `Mtg.Demo.parseDeckList` `hobbitRed` round-trip, catalog-to-ruling coverage, and 100% structural `BEq CardDef` round-trip (`renderFullOracle` → `parseOracleCard`) across all cards in `supportedCatalogCards`, `NamedConjuredCard.all`, `NamedCopyCard.all`, and `NamedMeldCard.all`. |

## Architecture documentation

- [`docs/architecture.md`](docs/architecture.md) — system overview, Comprehensive Rules (6 November 2026) mapping, Lake plugin hierarchy, Lean 4 build invariants, verification gates, and non-goals
- [`docs/card-and-ability-model.md`](docs/card-and-ability-model.md) — layered `Mtg.Engine.Card` AST (interned `CardSubtype`, `Primitives`, `deriving HasTextChange`, `Expr`, total `ExprFold`/`AstFold` traversals, `Targeting`, `Cost`, `ManaSpec`, `TokenSpec`, `Instruction`, CR 113.3 abilities, `KeywordAbility`, and `CardDef`)
- [`docs/oracle-parser.md`](docs/oracle-parser.md) — five-stage compositional Oracle parser (`Mtg/Engine/Card/Parser/*`), recursive quoted-ability parsing, discourse/anaphora binding, canonical `ToOracle` rendering, and full-catalog round-trip verification
- [`docs/event-architecture.md`](docs/event-architecture.md) — CR-aligned event-sourcing architecture (`RulesEvent` vs. `EngineChange`, `EventCause`, `EventObject` LKI snapshots, simultaneous batches & deterministic replay, CR 614–616 replacement/prevention loops, CR 603.10 look-back, CR 703.4/704.3 turn/TBA/SBA pipelines, CR 734.1 proposal checkpoints, and authoritative state ownership)
- [`docs/game-evaluation.md`](docs/game-evaluation.md) — runtime evaluation in `Mtg.Engine.Game` (`EvalExpr` & LKI, CR 613 layers, targeting legality, resumable `Instruction` interpreter & `stepEnv`, two-pass trigger matching, and mana/cost/replacement/Demo/Agent integration)
- [`docs/function-contracts.md`](docs/function-contracts.md) — explicit proof-carrying `Prop` pre-conditions, extrinsic kernel-checked `theorem` post-conditions, two-tier non-precompiled `Mtg.Engine.Proofs` topology, totality (`partial def`) & panic-hygiene boundaries, domain-by-domain contract map, and static soundness guardrails
- [`docs/comprehensive-rules.md`](docs/comprehensive-rules.md) — rule-by-rule support matrix and code cross-reference for every section and numbered rule of the 6 November 2026 Comprehensive Rules (Sections 1–9, including every CR 701 keyword action and CR 702 keyword ability)

## Current coverage

The first slice of the engine models the two-player game:

- colors and mana (CR 105–107, 202)
- cards, types, zones, and turn structure (CR 108–110, 205, 300, 400, 500)
- starting a game, choosing who takes the first turn, opening hands, London
  mulligans (including the free first mulligan in multiplayer and Brawl,
  CR 103.5c), first-turn skipped draw (CR 103, 103.1, 103.5, 103.8a)
- ending a game via life, empty library, or concession (CR 104, 704.5), the
  legend rule (CR 704.5j), and a player leaving a multiplayer game (CR 800.4
  and 800.4a–p: owned objects leave, control effects end, leftover
  controlled objects are exiled, leftover combat damage and costs are
  skipped, the turn continues without an active player, and until-next-turn
  effects expire when that turn would have begun)
- playing lands, including additional land plays this turn (CR 305.2b), activating mana abilities (including `{T}: Add` for each
  permanent of a listed type, and `{T}: Add` X mana of any color equal to
  power that may be spent only on Elf spells and abilities), activating other abilities of
  permanents (CR 602, including modal abilities at 601.2b / 700.2), playing
  granted cards from exile, and casting spells (CR 601.2, including choosing
  modes at 601.2b / 700.2, announcing a value for `{X}` at 107.3a / 601.2b,
  announcing additional or alternative costs at 601.2b
  before targets, announcing targets at 601.2c (every target of one instance
  of the word “target” together; each instance sequentially), then determining and paying
  costs such as sacrificing an artifact or creature at 601.2f / 601.2h or paying
  extra generic mana as an alternative additional cost, or paying
  life at 118.3b / 119.4, cost reductions if a creature died this turn or the
  target was dealt damage this turn, the target is tapped, or the target is
  an attacking nontoken creature, graveyard activations, and mana
  abilities at 601.2g)
- combat declaration and combat damage assignment (CR 510.1c–d), including
  first strike (CR 702.7b), islandwalk (CR 702.14), menace, “can't be blocked
  except by N or more”, “can't be blocked if power is N or less”, and lifelink
- static abilities that grant trample, pump other creatures of listed types,
  pump an enchanted or equipped creature,
  set power and toughness equal to the number of lands you control (in all
  zones), or restrict blocking unless you control a Goblin or Orc; an until-end-of-turn
  restriction that creatures without flying can't block; attack
  triggers that pump power, set another creature's base power and toughness,
  give another creature +2/+0 and trample, scry, scry when you attack with one
  or more Elves, or gain life while you control a creature with power 4 or
  greater (Ferocious); scry triggers that pump for each card looked at;
  becomes-blocked triggers that damage blocking
  creatures, flash, Aura spells that enchant a creature (including overwriting
  its creature types), Equipment (including
  Equip), enters triggers that scry (any number to the bottom, the rest on
  top in any order), draw a card, search the library for a Forest card, may
  discard a card to draw, make a target opponent sacrifice a creature, or deal
  damage divided as you choose among one, two, or three targets (including whenever
  a creature enters or attacks), return an Elf card from your graveyard and
  gain life equal to its power, pumps when another Elf you control enters,
  landfall triggers that
  put +1/+1 counters on a target creature you control or give this creature
  +1/+1 until end of turn, triggered abilities waiting until a player would
  receive priority and going on the stack in APNAP order with each player
  choosing the order of their own (CR 603.3b), activated pumps
  that last until end of turn (including paying life), activated abilities that put +1/+1
  counters on the source, dies triggers that deal damage equal
  to last-known power to a creature an opponent controls, cast triggers that
  deal damage to each opponent when you cast an instant or sorcery,
  `{4}, {T}` making a target creature unblockable until end of turn,
  typecycling from hand (Mountaincycling, Swampcycling: discard this card,
  search for a land of that type, put it into your hand, then shuffle), and
  adventurer cards (casting an Adventure, then the creature from exile),
  countering spells (including unless the controller pays, and exiling a
  permanent spell with a free recast), scry-then-draw, tapping one or two
  creatures,
  exchanging control, putting a creature on top or bottom of its owner's
  library, hope counters, linked exile until a source leaves, draw and
  second-card triggers, Equip Human, and instant/sorcery-restricted mana
- modal instants, destroy (including target creature, or a target artifact or land, after which
  creatures without flying can't block this turn), mass until-end-of-turn P/T
  changes, drawing and losing life (Night's Whisper), +1/+1 counters, hexproof, indestructible, deathtouch, lifelink, menace, vigilance, until-end-of-turn
  keyword grants including can't be blocked, until-end-of-turn loss of
  indestructible, replacing death with exile this turn (CR 614.6: the die
  event never happens; the modified exile may trigger leaves-the-battlefield
  abilities; impossible return instructions are ignored), destroying permanents or dealing damage with activated
  abilities, a creature you control dealing damage equal to its power to a
  creature an opponent controls, enters triggers that make each player
  sacrifice a creature, a target opponent sacrifice a creature, or each
  opponent discard a card, and lasting type-changing animations (a permanent that becomes
  a Bear creature with power and toughness equal to lands you control)
- Saga enchantments (CR 715): lore counters as a Saga enters and as the first
  main phase begins, chapter abilities on the stack with the catalog effects
  (damage, destroy, mana, tutor, landfall, pumps, discard, amass, life drain,
  hexproof and damage prevention while the Saga remains, draw, linked exile,
  delayed blink, Treasure-into-Dragon, recruit, and graveyard return), and
  sacrificing a Saga after its final chapter leaves the stack (CR 715.4)
- planeswalkers: entering with loyalty (CR 306.5b), loyalty abilities once
  per turn at sorcery speed with loyalty costs including −X (CR 606), abilities
  granted to planeswalkers you control, attacking planeswalkers (CR 506.3 /
  508.1b; demo: `attack <id> at <planeswalker id>`), damage removing loyalty
  (CR 120.3c), and the 0-loyalty state-based action (CR 704.5i); emblems and
  effects that last until your next turn in the command zone
- Reality Fracture mechanics checked against its judge rulings: Empower
  Jace, prepare, surveil (CR 701.25), split second (CR 702.61), convoke
  (CR 702.51), proliferate with a choice of permanents and players
  (CR 701.34), stun counters (CR 122.1d), exhaust (CR 702.177), and instants
  and sorceries that don't resolve when all their targets are illegal
  (CR 608.2b); every Reality Fracture card is fully parsed and modeled,
  including its activated, loyalty, and static abilities, restricted mana,
  and ward costs other than mana
- Reality Fracture Commander: every FRC card is parsed and modeled, including
  commander mana, pain and filter lands, morph, impending, cycling, monarch,
  toxic, and the set's triggered and loyalty abilities
- *Magic: The Gathering | Star Trek* (TRK): every TRK card is parsed from
  official Gatherer Oracle text and modeled, including Station and Spacecraft
  threshold striations (CR 702.184 / 722.2), Beam me up (CR 702.196), facing
  a dilemma (CR 700.17), Assimilate (CR 701.72), Discover (CR 701.57),
  Sunburst (CR 702.44), strange new worlds distinct-land-name counts, the set's
  static and replacement abilities, and its official Gatherer Oracle rulings
- *Magic: The Gathering | Star Trek Commander* (TRC): every TRC card is parsed
  from official Gatherer Oracle text and modeled, including rebound
  (CR 702.88), suspend (CR 702.62), manifest (CR 701.40), exert (CR 701.43),
  goad (CR 701.15), hideaway (CR 702.75), multikicker (CR 702.33c), squad
  (CR 702.157), replicate (CR 702.56), undaunted (CR 702.125), battle cry
  (CR 702.91), melee (CR 702.121), shroud (CR 702.18), fear (CR 702.36),
  additional combat and main phases, ending a phase (CR 725), life-gain and
  draw replacements, triggered mana abilities, and its official Gatherer
  Oracle rulings
- *Magic: The Gathering | Star Trek Stardates* (SDS): every SDS card is parsed
  from official Gatherer Oracle text and modeled, including Phyrexian mana
  symbols and life-or-mana payment (CR 107.4f), static `CostSpec` alternative
  casting costs (CR 118.9a), dual-color devotion and Layer 4 / CR 614.12
  type-changing God thresholds with CR 506.4 combat removal, mill-count
  replacement effects, modal spell mode-count triggers, opponent-hand reveal,
  play-from-opponent's-hand permissions, and ability-activation locks,
  opponent-library search and exile play, and its official Gatherer Oracle
  rulings
- *Mystery Booster Commander Edition* (MBC): every official Gatherer MBC card
  is parsed from official Gatherer Oracle text and modeled, including
  Rulebreaker Commander deck-construction validation
  (`validateCommanderDeck`), Demonstrate (CR 702.144), Assist (CR 702.132),
  Saddle (CR 702.171), Max speed and Start your engines! (CR 702.178–702.179), Living
  Weapon (CR 702.92), legendary sorcery cast restrictions (CR 205.4e),
  player-attached Auras, named-card tokens (such as *Akroma, Angel of Wrath*,
  *Baneslayer Angel*, *Black Lotus*, *Feroz's Ban*, *Giant Badger*,
  *Lord of the Pit*, *Scryb Sprites*, and *Selenia's Curse*), Powerstone
  tokens, secret number bidding, any-player activated abilities, play-from-exile
  alternative costs, charge-counter noted mana types, and its official Gatherer
  Oracle rulings
- *Mystery Booster Commander Edition (Acorn)* (MBA): every official Gatherer
  MBA card is parsed from official Gatherer Oracle text and modeled, including
  Conjure (creating non-token cards with full Gatherer Oracle text across hand,
  library, and battlefield—including the Power Nine, *Fblthp, the Lost*,
  *Stab Wound*, *Food Fight*, and *Chitterspitter*), Cases (`To solve`
  intervening-if triggers and `Solved` static, triggered, and activated
  abilities, CR 720 / 702.169), perpetual
  modifiers persisting across zone changes, Forage (CR 701.61), Celebration,
  once-ever triggers, second-main-phase-only triggers, multiple Flashback cost
  selection (CR 702.34a), acorn counters, and its official Gatherer Oracle
  rulings
- *Special Guests* (SPG): every unique official Gatherer SPG card is parsed
  from official Gatherer Oracle text and modeled, including Evoke (CR 702.74),
  Escape (CR 702.138), Champion (CR 702.72), Vanishing (CR 702.63), Partner
  Commander pairing (CR 702.124), Council's dilemma voting (CR 701.38), coin
  flipping (CR 705) and die rolling (CR 706), draw-redirection and
  discard-to-library-top / shuffle-instead / global graveyard-exile
  replacements, global artifact/land enters-tapped replacements, skipped draw
  steps and additional upkeep steps, pay-any-amount-of-life choices,
  all-zones color additions, sequential top-library picks, repeat-while mill
  loops, spell-cast and combat-attacker/blocker limit rules, combat-damage
  prevention, and its official Gatherer Oracle rulings
- *Secret Lair Drop: The Zeta Set* (SLZ): every unique official Gatherer SLZ
  card is parsed from official Gatherer Oracle text and modeled, including
  Delve (CR 702.66), Dredge (CR 702.52), Overload (CR 702.96), Storm
  (CR 702.40), Connive X (CR 701.50), ending the turn (CR 725.1), graveyard-targeting
  reanimation Auras (*Animate Dead*) and player-attached Curses (*Cruel Reality*),
  combined library-and-graveyard exile search (*Doomsday*), empty-library win
  replacements (*Laboratory Maniac*), mandatory target redirection
  (*Imp's Mischief*), opponent-controlled spell copies (*Chain of Vapor*),
  imprint copy-and-cast triggers (*Panoptic Mirror*), named card-copy creation
  and once-per-name tracking (*Garth One-Eye*), all-extreme secret bidding
  (*Wheel of Misfortune*), multi-die odd/even rolls (*Clown Car*), divided-evenly
  damage with target-count cost increases (*Fireball*), opponent life-gain
  alternative costs (*Invigorate*), any-color mana spending (*Chromatic Orrery*,
  *Quicksilver Elemental*), triggered mana abilities (*High Tide*, *Wild Growth*),
  no-abilities combat damage assignment (*Ruxa, Patient Professor*), CR 613.8
  land-subtype dependencies (*Urborg, Tomb of Yawgmoth*), and its official
  Gatherer Oracle rulings
- *Promo Cards* (PRM): every unique official Gatherer PRM card is parsed from
  official Gatherer Oracle text and modeled, including transforming modal
  double-faced back-face casting (CR 712.8b, *Peter Parker* // *Amazing
  Spider-Man*), Web-slinging (CR 702.188), Firebending and end-of-combat mana
  retention (CR 702.189, *Iroh, Grand Lotus*), static turn-scoped flashback
  grants (CR 702.34a), Suspect (CR 701.60, *J. Jonah Jameson*), Ally trigger
  doubling (*Katara, the Fearless*), ability-stripping destruction (*Day of
  Black Sun*), distinct-name multi-reanimation (*Behold the Sinister Six!*),
  Lesson-threshold cost reductions (*Gran-Gran*), Food-search and sacrifice
  triggers (*Courier of Comestibles*, *Unlucky Cabbage Merchant*, *Spicy
  Oatmeal Pizza*), and its official Gatherer Oracle rulings
- *Magic: The Gathering | Marvel Super Heroes Commander* (MSC): every unique
  official Gatherer MSC card is parsed from official Gatherer Oracle text and
  modeled, including Miracle (CR 702.94, *Molecule Man*), Mayhem (CR 702.187,
  *Abomination, World Ravager*), Unearth (CR 702.84, *Tri-Sentinel, Act of
  Vengeance*), Escalate (CR 702.120, *Collective Effort*), Monstrosity
  (CR 701.37, *Fleecemane Lion*), Evolve (CR 702.100, *Darwin, Adaptive
  Mutant*), Background commander grants (*Folk Hero*),
  creature-scoped legend-rule exemption (*Council of Reeds*), nonlegendary
  copy clones with post-copy conditional counters (*Spark Double*), damage
  redirection (*Heroic Sacrifice*), prevent-all-but-N and prevent-to-counters
  shields (*Hyperion, Supreme Hero*, *Panther Habit*), opponent-chosen
  villainous choices (*Damocles Base, Sword of Kang*), random trigger modes
  and targets (*Typhoid Mary, Fractured*, *Power Pack*), untargeted
  one-per-type sacrifice (*Tragic Arrogance*), targeted must-attack
  requirements (*Galactus, Devourer of Worlds*, *Silver Surfer, Galactus's
  Herald*), monarch exile-return (*Palace Jailer*), optional Behold
  additional costs (*Hulk's Thunderclap*), Power-up mana restrictions and
  free first activation (*Quinjet Technician*, *Advancing the Spirit*),
  next-spell flash grants (*Progenitor's Icon*), once-each-turn extra draw
  replacements (*Reed Richards, Smartest Man*), self-graveyard casting with
  extra discard costs (*Alien Symbiosis*, *Dragon Man, Reformed Robot*), and
  its official Gatherer Oracle rulings
- *Source Material Cards* / *Marvel Universe* (MAR): every unique official
  Gatherer MAR card is parsed from official Gatherer Oracle text and modeled,
  including Infect (CR 702.90, *Skithiryx, the Blight Dragon*), Regenerate
  (CR 701.19, *Skithiryx, the Blight Dragon*, *Wolverine, Best There Is*),
  Devour (CR 702.82, *Ravenous Tyrannosaurus*), Spree (CR 702.172, *Final
  Showdown*, *Three Steps Ahead*), Entwine (CR 702.42, *Savage Beating*),
  repeatable modal choices (*Mystic Confluence*), Monster Role tokens and the
  Role Aura state-based action (CR 704.5z, *Monstrous Rage*), Populate
  (CR 701.36, *Sundering Growth*), CR 603.8 state triggers and unpreventable
  damage counter placement (*Nine Lives*), damage-reflecting prevention shields
  (*Comeuppance*), source-filtered combat prevention (*Arachnogenesis*),
  unattach-Equipment activation costs with dynamic divided damage (*Captain
  America, First Avenger*), counter-moving life/draw triggers (*Black Panther,
  Wakandan King*), last-known-information halved token copies (*Saw in Half*),
  symmetric global token and `+1/+1`-counter doubling (*Primal Vigor*),
  opponent-controlled library searches with exile-and-cast permissions
  (*Opposition Agent*), opponent-graveyard void-counter exile replacements
  (*Dauthi Voidwalker*), skipped controller next-untap locks (*Lorthos, the
  Tidemaker*, *Tangle*), beginning-of-combat power/toughness doubling
  (*Unnatural Growth*), opponent counter removal (*Final Act*), same-name
  artifact win checks (*Mechanized Production*), and its official Gatherer
  Oracle rulings
- *Secrets of Strixhaven* (SOS): every unique official Gatherer SOS card is
  parsed from official Gatherer Oracle text and modeled, including Paradigm
  (CR 702.192, *Restoration Seminar*, *Echocasting Symposium*, *Improvisation
  Capstone*), Increment (CR 702.191, *Pensive Professor*, *Tester of the
  Tangential*, *Ambitious Augmenter*), Prepare (CR 723, *Elite Interceptor //
  Rejoinder*, *Emeritus of Conflict // Lightning Bolt*, *Goblin Glasswright //
  Craft with Pride*), Casualty N (CR 702.153, *Silverquill, the Disputant*),
  the five Strixhaven Elder Dragons (*Lorehold, the Historian* miracle grants,
  *Prismari, the Inspiration* storm grants, *Quandrix, the Proof* from-hand
  cascade grants, *Silverquill, the Disputant* casualty grants, and
  *Witherbloom, the Balancer* cumulative affinity for creatures), uncopyable
  spells and creature-spell copy tokens with haste and recurring end-step
  sacrifice (*Choreographed Sparks*), unpreventable-damage turn rules bypassing
  protection damage prevention (*Impractical Joke*), land-card-name ability
  locks across zones permitting mana abilities (*Petrified Hamlet*), APNAP
  simultaneous hidden-choice discard and multi-coin turn skipping (CR 614.10a,
  *Ral Zarek, Guest Lecturer*), total-mana-value exile-and-cast loops
  (*Improvisation Capstone*), optional resolution pay-`{X}` reflexive triggers
  with counted counter movement (*Tester of the Tangential*), mana-ability
  reflexive damage triggers (*Rubble Rouser*), post-target colored mana cost
  reductions (*Brush Off*), simultaneous half-life/hand/permanent halving
  (*Pox Plague*), split land/creature top-library takes (*Zimone's
  Experiment*), hand-or-graveyard library search (*Dina's Guidance*), targeted
  keyword choice (*Practiced Offense*), pay-X-life additional costs (*Fix
  What's Broken*, *Vicious Rivalry*), Converge ETB counter grants (*Wildgrowth
  Archaic*), LKI counter copying across simultaneous CR 704.5f/704.5q deaths
  (*Ambitious Augmenter*, *Scolding Administrator*), and its official Gatherer
  Oracle rulings
- *Secrets of Strixhaven Commander* (SOC): every unique official Gatherer SOC
  card is parsed from official Gatherer Oracle text and modeled, including
  Bestow (CR 702.103, *Eidolon of Countless Battles*), Class enchantments and
  leveling (CR 717, *Advanced Reconstruction*, *Intermediate Chirography*), Echo
  (CR 702.30, *Karmic Guide*), Encore (CR 702.141, *Angel of Indemnity*),
  Backup (CR 702.165, *Guardian Scalelord*), Annihilator (CR 702.86, *Eldrazi
  Conscription*), Retrace (CR 702.81, *Throes of Chaos*), Skulk (CR 702.118),
  Devoid (CR 702.114), Gravestorm (CR 702.69), Strive (*Twinflame*), command-zone
  commander casting and commander tax (CR 903.8) with commander-cast riders
  (*Opal Palace*, *Study Hall*), permanent-spell `{X}` doubling and instant/sorcery/ability
  `{X}` copying (*Unbound Flourishing*), magecraft and prowess trigger doubling
  (*Veyran, Voice of Duality*), single-target spell copying (*Mirrorwing
  Dragon*), linked leaves-the-battlefield Spirit token copies (*Hofri
  Ghostforge*), type/ability-overwriting Auras (*Darksteel Mutation*,
  *Flickering Ward*), hexproof/shroud removal and prohibition (*Arcane
  Lighthouse*), optional zero-or-two distinct-player modal combat triggers
  (*Shadrix Silverquill*), combat-damage-prevention token shields (*Inkshield*),
  batched Council's dilemma voting (*Fateful Tempest*), face-down/face-up pile
  splits (*Abstract Performance*), push-your-luck top-library exile (*Dance with
  Calamity*), opponent-excluded multi-library exile (*Plargg and Nassari*),
  once-per-turn graveyard permanent plays with exile-and-gain-life triggers
  (*Serra Paragon*), graveyard alternative costs (*Raffine's Guidance*),
  linked-exile graveyard targeting and bottom-of-library replacements
  (*Quintorius, Loremaster*), total-mana-value capped library takes (*Ao, the
  Dawn Sky*), optional Equipment entry attachment (*Armored Skyhunter*),
  upkeep counter-moving choices (*Forgotten Ancient*), pay-life-for-colorless
  mana abilities (*Yavimaya Bloomsage // Channel*), non-mana library-milling
  mana-producing abilities under 6 November 2026 CR 605.1a (*Millikin*),
  `{X}`-only mana restrictions (*Elementalist's Palette*), player-count `{X}`
  caps (*Open the Way*), counter-scaled attack taxes (*Nils, Discipline
  Enforcer*), multiplayer life-comparison attack triggers (*Breena, the
  Demagogue*, *Combat Calligrapher*), and its official Gatherer Oracle rulings
- *Secrets of Strixhaven Mystical Archive* (SOA): every unique official Gatherer
  SOA card is parsed from official Gatherer Oracle text and modeled, including
  optional push-your-luck reveal-and-lose-life loops (*Ad Nauseam*), commander-gated
  dual modal spells (*Akroma's Will*, *Jeska's Will*), turn-scoped can't-lose /
  opponents-can't-win rules and damage-clamped-at-1 replacement (*Angel's Grace*),
  pre-combat-damage-step casting restrictions and delayed end-step attacker
  destruction (*Berserk*), Converge exile-and-free-cast library searches (*Bring
  to Light*), non-targeted chosen-source damage prevention and reflection to the
  source's controller (*Deflecting Palm*), spell-cast delayed draw triggers
  (*Glimpse of Nature*), suspend-only color-indicated simultaneous graveyard-to-battlefield
  creature swaps (*Living End*), Spree instant/sorcery/ability copying (inheriting
  activation-cost choices) and mandatory single-target redirection (*Return the
  Favor*), Royal Role tokens (`+1/+1` and `ward {1}`, CR 111.10m) with CR 704.5z
  Role SBA (*Royal Treatment*), sequential simultaneous APNAP discard and sacrifice
  (*Smallpox*), twice-X top-library splits (*Stargaze*), turn-scoped
  spells-can't-be-countered rules (*Veil of Summer*), overloaded exile-with-controller
  basic-land searches (*Winds of Abandon*), and its official Gatherer Oracle rulings
- *Magic: The Gathering | Teenage Mutant Ninja Turtles* (TMT): every unique
  official Gatherer TMT card is parsed from official Gatherer Oracle text and
  modeled, including Sneak across creatures, instants, and sorceries
  (CR 702.190), graveyard-granted Sneak with multi-cost selection (*Ninja Teen*
  Level 3), turn-scoped Sneak-paid checks (*Karai, Future of the Foot*),
  Class level-up triggers (`"When this Class becomes level N"`, *Cool but Rude*,
  *Does Machines*), Mutagen tokens (CR 111.10v) and artifact-token activation
  cost reductions (*Mutagen Man, Living Ooze*), Disappear intervening-if
  abilities (*Foot Mystic*, *Krang & Shredder*, *Putrid Pals*, *Rat King,
  Verminister*), first-combat-phase-of-turn extra combat phases (*Raph & Leo,
  Sibling Rivals*), Crew-this-turn history tracking and counter doubling
  (*Turtle Van*), `"must be blocked if able"` blocking requirements (CR 509.1c,
  *Raphael, Ninja Destroyer*), non-mana sacrifice Kicker costs (*Stomped by the
  Foot*), library-top and graveyard play permissions with creature-only or
  finality entry counters (*Leonardo, Sewer Samurai*, *Mikey & Don, Party
  Planners*), delayed end-step destroy and unless-pays return triggers
  (*Old Hob, Alleycat Blues*, *Koya, Death from Above*), immediate
  entering-attacking flicker (*The Neutrinos*), first-strike reanimation
  entering tapped and attacking (*Shark Shredder, Killer Clone*), simultaneous
  one-per-type hand-to-battlefield puts (*Michelangelo, Improviser*),
  library-and-sideboard opponent-split searches (*Turtles Forever*), APNAP
  optional graveyard-and-hand wheels (*Turtles in Time*), and its official
  Gatherer Oracle rulings
- *Magic: The Gathering | Teenage Mutant Ninja Turtles Commander* (TMC): every
  unique official Gatherer TMC card is parsed from official Gatherer Oracle text
  and modeled, including Split cards (CR 709) and Fuse (CR 702.102, *Double Jump
  // Flying Kick*), Partner variants (`Partner—Character select` and `Partner
  with [name]`, CR 702.124, with ETB partner-search triggers and independent
  per-commander CR 903.8 tax tracking across *Bebop, Skull & Crossbones*,
  *Rocksteady, Mutant Marauder*, and the Character select commanders),
  full-card Commander color identity on game start (*Leonardo, the Balance*),
  protection from colors outside your commander's color identity (*Commander's
  Plate*), artifact-source mana tracking for ETB counters (*Coin of Mastery*),
  `pressure` counters and CR 605.1a side-effect mana abilities (*Exploding
  Barrel*), creature-only exile-cost dynamic mana abilities (*Food Chain*),
  optional once-each-turn triggers (`"Do this only once each turn"`, *Leonardo,
  the Balance*), draw-trigger doubling (*Krang, the All-Powerful*), damage-dealt
  Mutagen tracking (*Shellshock*), simultaneous exiled-creature and searched
  basic-land entry (*Sword of Hearth and Home*), end-of-combat attacking-copy
  sacrifice (*Shredder, Shadow Master*), distinct-player modal duo triggers
  (*Casey & Raph, Hotheads*, *Donnie & April, Adorkable Duo*, *Mikey & Mona,
  Mutant Sitters*, *Splinter & Leo, Father & Son*), half-starting-life cost
  reductions (*Game Over*), graveyard-from-anywhere shuffle triggers and
  damage-to-counters prevention (*Vigor*), and its official Gatherer Oracle
  rulings
- *Magic: The Gathering | Teenage Mutant Ninja Turtles Source Material* /
  *Borderless Source Material Cards* (PZA): every unique official Gatherer PZA
  card is parsed from official Gatherer Oracle text and modeled, including
  Graft (CR 702.58, *Cytoplast Manipulator*), Modular (CR 702.43, *Arcbound
  Ravager*), Riot (CR 702.136, *Rhythm of the Wild*, with CR 614.12 lookahead,
  counter-prevention fallback to indefinite haste, and cumulative instances),
  effect-only token and counter doubling including Battle ETB defense counters
  while skipping cost-paid loyalty additions (*Doubling Season*), opponent
  extra-turn skipping evaluated when the extra turn would begin and batched
  three-way draw/cast/multi-attacker triggers (*Trouble in Pairs*), multi-pass
  turn-order life bidding with simultaneous token creation (*Plague of Vermin*),
  permanent-and-player counter-placement damage triggers combining simultaneous
  toxic/infect poison counters (*All Will Be One*), optional resolution-cost
  milling (*Ashcoat of the Shadow Swarm*), APNAP simultaneous permanent-sacrifice
  Enrage triggers (*Silverclad Ferocidons*), LKI attached-host resolution
  (*Umezawa's Jitte*), retrace multi-combat untap loops (*Waves of Aggression*),
  and its official Gatherer Oracle rulings
- *Lorwyn Eclipsed* (ECL): every unique official Gatherer ECL card is parsed
  from official Gatherer Oracle text and modeled, including transforming
  double-faced cards with front-to-back and back-to-front transformation,
  CR 701.27g double-transform guards (stack-entry and delayed-trigger creation
  clocks), and CR 202.3b / 712.6d front-face mana values on transformed
  nonmodal faces and CR 707.8a double-faced tokens (with mana value `0` for
  copies of back faces) (*Ashling, Rekindled* // *Ashling, Rimebound*,
  *Brigid, Clachan's Heart* // *Brigid, Doun's Mind*, *Eirdu, Carrier of Dawn*
  // *Isilu, Carrier of Twilight*, *Grub, Storied Matriarch* // *Grub, Notorious
  Auntie*, *Oko, Lorwyn Liege* // *Oko, Shadowmoor Scion*, *Sygg, Wanderwine
  Wisdom* // *Sygg, Wanderbrine Shield*, *Trystan, Callous Cultivator* //
  *Trystan, Penitent Culler*), Blight across resolution effects, cast costs,
  optional pre-modal costs, and activation costs (CR 701.68, *Pyrrhic Strike*,
  *Soul Immolation*, *Bogslither's Embrace*, *Dawnhand Dissident*, *Dream
  Seizer*), Persist (CR 702.79, *Isilu, Carrier of Twilight*, *Rhys, the
  Evermore*) including simultaneous `+1/+1` and `-1/-1` lethal SBA LKI, Wither
  across combat and noncombat damage (CR 120.3d / 702.80, *Barbed Bloodletter*,
  *Spinerock Tyrant*), Conspire with cumulative instances (CR 702.78, *Raiding
  Schemes*), Vivid color-count scaling (*Prismabasher*, *Sanar, Innovative
  First-Year*), Evoke Incarnations with total colored-mana-spent triggers
  (*Catharsis*, *Deceit*, *Emptiness*, *Vibrance*, *Wistfulness*), multi-object
  and exile-paying Behold (*Celestial Reunion*, *Kindle the Inner Flame*, and
  the *Champion* cycle), static `"can't draw cards"` rules (*Mornsong Aria*),
  resolving-spell exile replacements with dream counters (*Goliath Daydreamer*),
  first-time-each-turn token-copy replacements (*Mirrormind Crown*), named
  *Mutavault* token copies (*Mutable Explorer*), color-changing mana abilities
  (*Foraging Wickermaw*), per-player unshared-creature-type sacrifice
  (*Winnowing*), spell-and-ability mass countering (*Glen Elendra's Answer*),
  CR 608.2b LKI group-target validation (*Run Away Together*, *Unbury*),
  third-resolution-this-turn triggers (*Soulbright Seeker*), toughness combat
  damage assignment (*Bark of Doran*), variable counter removal (*Rhys, the
  Evermore*), and its official Gatherer Oracle rulings
- *Lorwyn Eclipsed Commander* (ECC): every unique official Gatherer ECC card is
  parsed from official Gatherer Oracle text and modeled, including Foretell
  (CR 116.2h / 702.143, *Haunting Voyage*, with same-turn cast lock, face-down
  exile hiding, and CR 702.143c foretold-cast tracking excluding uncast stack
  copies), Companion (CR 116.2g / 702.139, *Jegantha, the Wellspring* deck
  validation across main deck and commanders, `{3}` sorcery-speed once-per-game
  special action, and non-generic mana restrictions), Compleated (CR 702.150,
  *Vraska, Betrayal's Sting* entering with two fewer loyalty counters per
  Phyrexian mana symbol paid with life, participating in CR 616.1 interactive
  ordering with *Doubling Season*), Clash (CR 701.30, *Hoarder's Greed*
  automated repeat-on-win loop with top-or-bottom library placement),
  per-permanent-type graveyard play permissions (*Muldrotha, the Gravetide*),
  granted Evoke triggers persisting if the grantor leaves before resolution
  (*Ashling, the Limitless*), Layer-7b toughness-with-life-total exchange
  (*Tree of Perdition*), opponents-only activation (*Oft-Nabbed Goat*), global
  wither damage (*Everlasting Torment*), per-counter `-1/-1` placement triggers
  (*Flourishing Defenses*), cross-permanent counter movement (*Nesting
  Grounds*), multi-permanent variable counter removal (*Eventide's Shadow*),
  battlefield-only Elemental ability mana restrictions (*Primal Beyond*,
  *Smokebraider*), CR 603.12 failed-sacrifice reflexive skipping (*Riveteers
  Overlook*), zero-target `X = 0` divided damage (*Fire Covenant*), and its
  official Gatherer Oracle rulings
- *Magic: The Gathering | Avatar: The Last Airbender* (TLA): every unique
  official Gatherer TLA card is parsed from official Gatherer Oracle text and
  modeled, including Airbend (CR 701.65, *Aang, Swift Savior*, *Airbending
  Lesson*, exiling permanents and uncounterable stack spells with indefinite
  `{2}` owner alternative-cost exile casting), Earthbend (CR 701.66, *Bumi,
  Unleashed*, *Earthbending Lesson*, animating lands into `0/0` hasty creatures
  with `+1/+1` counters and a one-shot delayed return-tapped trigger on
  dying or being exiled), Waterbend (CR 701.67, *Benevolent River Spirit*,
  *Katara, Water Tribe's Hope*, *The Unagi of Kyoshi Island*, *Waterbending
  Lesson*, tapping artifacts and creatures including summoning-sick creatures
  capped at generic waterbend mana across spell costs, optional additional
  costs, activated abilities, `Ward—Waterbend`, and resolution-time `unless`
  costs), Firebending and `Firebending X` (CR 702.189, *Avatar Aang*, *Ozai,
  the Phoenix King*), *Avatar Aang // Aang, Master of Elements* four-bending
  tracking across the whole turn, transforming Sagas enforcing CR 712.11a
  (*The Legend of Kuruk*, *The Legend of Kyoshi*, *The Legend of Roku*, *The
  Legend of Yangchen*, *The Rise of Sozin*), combat-phase-only vs. full-turn
  player control (*Secret of Bloodbending*), unspent-mana red conversion
  preserving spend restrictions (*Ozai, the Phoenix King*), fight excess damage
  with deathtouch (*The Last Agni Kai*), total-power subset sacrifice with
  negative power (*Destined Confrontation*), Layer-3 name setting (*Honest
  Work*), grantor-returning granted abilities (*Trusty Boomerang*), linked
  activated-and-triggered ability copying (*Koh, the Face Stealer*), non-hand
  casting locks (*Avatar's Wrath*), opponent own-library search triggers (*Wan
  Shi Tong, Librarian*), shared-creature-type mana scaling (*White Lotus
  Tile*), and its official Gatherer Oracle rulings
- *Magic: The Gathering | Avatar: The Last Airbender Extra* (TLE): every unique
  official Gatherer TLE card is parsed from official Gatherer Oracle text and
  modeled, including Cumulative upkeep (CR 702.24, *Mystic Remora*, putting age
  counters at upkeep with cumulative all-or-nothing scaled payment or
  sacrifice), Mentor (CR 702.134, *Iroh, Dragon of the West*, attacking
  lesser-power `+1/+1` counter trigger with CR 608.2h LKI and resolution-time
  power legality checks), opponent-chosen target slots (CR 601.2c, *Diaochan,
  Artful Beauty*, evaluating targeting legality relative to the ability's
  controller), next-turn combat-phase skipping (CR 614.10, *Empty City Ruse*),
  all-able-blockers combat requirements (CR 509.1c, *Taunting Challenge*,
  enforced across validation and `Agent.choose`), minimum-floor activated
  ability cost reduction (*Training Grounds*, reducing generic and waterbend
  costs on battlefield creatures without dropping pure-generic costs below `{1}`
  or raising `{0}`/colored costs), dynamic mandatory sacrifice additional costs
  preserving CR 601.2g mana taps (*Tectonic Split*), conditional spell-rider
  mana counters (*Animal Attendant*), legend-rule-exempt copies preserving
  other abilities (*Sakashima of a Thousand Faces*), mana-ability-stopping
  activation locks (*Koma, Cosmos Serpent*), player experience counters (*Aang,
  Airbending Master*, *Zuko, Firebending Master*), simultaneous discard-and-draw
  delta (*Dark Deal*), state-triggered *Dark Depths* / *Marit Lage* ice
  counters, land-rename return (*Princess Yue* / *Moon*), shared extra land
  plays (*Rites of Flourishing*), multi-instance next-creature flash expiry
  (*Scout's Warning*), cross-zone library-entry triggers (*Wan Shi Tong,
  All-Knowing*), and its official Gatherer Oracle rulings
- *Magic: The Gathering | Marvel's Spider-Man* (SPM): every unique official
  Gatherer SPM card (including transforming MDFC faces) is parsed from official
  Gatherer Oracle text and modeled, including chosen basic land type replacement
  with optional life payment (CR 305.7, *Multiversal Passage*), non-creature
  card-type choice (*Arachne, Psionic Weaver*), graveyard-copy entry with
  CR 603.12 reflexive exile (*Superior Spider-Man*), Web-slinging battlefield
  LKI mana-value scaling (*Scarlet Spider, Ben Reilly*), player game-turn-count
  cast restrictions and non-hand land/spell history checks (*Spider-Man 2099*),
  per-controller greatest-power dies triggers (*Kraven the Hunter*), simultaneous
  threshold damage triggers (*Spinneret and Spiderling*), non-hand land-play
  triggers (*Ghost-Spider*, *Shadow of the Goblin*), color-specific mana-pool
  retention across steps/phases/turns (*Electro, Assaulting Battery*),
  uncounterable abilities alongside spells (*Spider-Punk*), unpreventable
  damage redirection (*With Great Power . . .*), static mayhem granting and
  land mayhem play (*Green Goblin*, *Oscorp Industries*), temporary
  play-from-top-of-library with life-for-mana-value alternative payment
  (*Gwenom, Remorseless*), non-goaded attack-other-than-controller combat
  requirements (*Maximum Carnage*), non-`+1/+1` self-counter removal costs and
  linked copied stack triggers (*Peter Parker's Camera*, *The Spot, Living
  Portal*), multi-artifact counter removal (*Iron Spider, Stark Upgrade*),
  player-to-player life-total exchange with life-lost draw (*Mister Negative*),
  mutual top-card reveal life loss (*Parker Luck*), leave-battlefield delayed
  token exile (*Mysterio, Master of Illusion*), graveyard-exile other-ability
  granting (*Symbiote Spider-Man*), CR 603.6a enters-from-graveyard trigger
  classification, and its official Gatherer Oracle rulings
- *Magic: The Gathering | Marvel's Spider-Man* (SPE): every unique
  official Gatherer SPE card is parsed from official Gatherer Oracle text and
  modeled, including CR 701.10a–c per-creature power doubling (*Double Trouble*),
  capped cross-permanent stun-counter removal and counter-removed draw
  (*Sensational Spider-Man*), fuse counters and CR 608.2h departed-source
  counter LKI (*Pumpkin Bombs*), turn-history attacker cost reduction even
  after attackers leave the battlefield (*The Mary Janes*), reflexive
  graveyard-exile toughness scaling (*Venom, Deadly Devourer*), and its
  official Gatherer Oracle rulings
- *Through the Omenpaths* (OM1): every unique official Gatherer OM1 card face
  (including transforming MDFC faces) is parsed from official Gatherer Oracle
  text and modeled, including the Arena Universes-Within `Enweb` keyword
  (CR 702.188a equivalent, *Darval, Whose Web Protects*, *Borys, the Spider
  Rider*, *The Clutter Cluster*, *Surris, Silk-Tech Vanguard*, *Yera and Oski,
  Weaver and Guide*), the `Terminus` artifact subtype and `Origin —` harnessed
  ability (CR 702.186 / CR 701.64 equivalent, *The Terminus of Return*),
  transforming MDFCs (*Surris*, *Goben* // *Fleem*, *Viggo*, *Nia*, *Cren*),
  and its official Gatherer Oracle rulings
- *Omenpaths Bonus Sheet* (OMB): every unique official Gatherer OMB card is
  included in the catalog and `supportedCatalogCards` (reusing the official
  Gatherer Oracle card definitions already modeled in the catalog) alongside
  its official Gatherer Oracle rulings and live gameplay checks across
  *Alibou, Ancient Witness*, *Clever Impersonator*, *Hex*, *Leyline Binding*,
  *Mindbreak Trap*, *Parallel Lives*, *Relentless Assault*, *Rest in Peace*,
  *Rite of Replication*, *Silkguard*, *Wedding Ring*, and the unruled OMB
  cards (*Arachnogenesis*, *Counterspell*, *Goblin Bombardment*, *Hunter's
  Insight*, *Infernal Grasp*, *Shock*, *Terminate*, *Traumatize*, *Unexpected
  Windfall*)
- *Edge of Eternities* (EOE): every unique official Gatherer EOE card is parsed
  from official Gatherer Oracle text and modeled, including Warp (CR 702.185a–c
  and CR 608.3g, *Quantum Riddler*, *Broodguard Elite*, *All-Fates Stalker*,
  *Astelli Reclaimer*, *Anticausal Vestige*, *Timeline Culler* graveyard warp,
  *Tannuk, Steadfast Second* hand-granted warp with multi-cost selection,
  *Full Bore* `warpPaid`, and *Blade of the Swarm* exiled-card-with-warp
  targeting), Void (CR 207.2c ability word) across printed nonland battlefield
  departure conditions and CR 702.185c warped-spell tracking even if countered
  (*Alpharael, Stonechosen*, *Chorale of the Void*,
  *Decode Transmissions*, *Elegy Acolyte*, *Roving Actuator*, *Sothera, the
  Supervoid*), Devour land (CR 702.82c, *Famished Worldsire*), Planet and
  Spacecraft stationing with toughness-over-power stationing and LKI
  (*Tapestry Warden*, *Adagia, Windswept Bastion*, *Dawnsire, Sunstar
  Dreadnought*, *Susur Secundi, Void Altar*, *Uthros, Titanic Godcore*),
  multi-card batch draw replacement ordered before per-card replacements
  (*Quantum Riddler*), combat-only unpreventable damage including CR 702.16e
  protection (*Frenzied Baloth*), grantor-exiling granted turn-control
  activation (*The Dominion Bracelet*), battlefield-or-warped-exile object
  choice cast costs with LKI (*Close Encounter*), taxed exile permissions with
  lands-enter-tapped (*Lightstall Inquisitor*), next-turn end-step delayed
  triggers (*Kav Landseeker*), dynamic subtype-gated exile permissions
  persisting after the source leaves (*Possibility Technician*), per-player
  multi-target library halving (*Singularity Rupture*), variable `Tap X`
  activation costs (*Secluded Starforge*), active-turn any-player free first
  spells (*Weftwalking*), ability-stripping reanimation (*Xu-Ifit,
  Osteoharmonist*), first-token-each-turn copy replacement (*Moonlit
  Meditation*), Layer-7b animation timestamps on Spacecraft (*Tezzeret, Cruel
  Captain*, *Synthesizer Labship*), and its official Gatherer Oracle rulings
- *Edge of Eternities Commander* (EOC): every unique official Gatherer EOC card
  is parsed from official Gatherer Oracle text and modeled, including
  Committing a crime (CR 700.13, *Patrolling Peacemaker*: single
  crime per spell, non-mana activated ability, or triggered ability targeting
  an opponent, an opponent's permanent/spell/ability, or a card in an
  opponent's graveyard, excluding uncast copies and target changes), precombat and
  postcombat main-phase extra combat phases with untap-all-controlled and
  attack-count scaling (*Moraug, Fury of Akoum*), stack-spell sunburst grants
  and cumulative sunburst stacking (*Solar Array*, *Lux Artillery*),
  multiplicative proliferate replacement and multi-permanent counter-removal
  activation costs (*Tekuthal, Inquiry Dominus*), variable `{X}` counter-removal
  modal abilities (*Moxite Refinery*), APNAP keep-six-sacrifice-rest (*Planetary
  Annihilation*), sequential discard-or-sacrifice with graveyard land-card
  filtering (*Eumidian Wastewaker*), LKI type-sharing sacrifice offers (*Braids,
  Arisen Nightmare*), nontoken-sacrifice exile permissions (*Evendo
  Brushrazer*), Station-gated once-per-turn graveyard permanent casting with an
  additional land-sacrifice cost (*Exploration Broodship*), shared land-type
  library search (*Myriad Landscape*, including *Wastes*), LTB and mixed-kind
  counter movement (*Resourceful Defense*), one-or-more land-discard reflexive
  triggers (*Loamcrafter Faun*), counter-phasing proliferate (*Ripples of
  Potential*), hatchling-counter mana abilities (*Eumidian Hatchery*), and its
  official Gatherer Oracle rulings
- *Edge of Eternities Bonus Sheet* (EOS): every unique official Gatherer EOS
  card is parsed from official Gatherer Oracle text and modeled, including
  non-starting-player pregame opening-hand battlefield placement with a luck
  counter and hand exile plus conditional mana production (*Gemstone
  Caverns*), graveyard land-card enters-tapped copy replacement (*Echoing
  Deeps*), indefinite land copying preserving its own copy ability (*Thespian's
  Stage*), colorless Eldrazi and battlefield-only artifact vs. any-zone land
  source mana spending restrictions (*Eldrazi Temple*, *Power Depot*, *Sunken
  Citadel*), controlled-permanent color mana production (*Meteor Crater*),
  Modular on an Artifact Land (*Power Depot*), `{X}{X}` charge-counter
  nonland board wipes (*Blast Zone*), linked-exile creature-card return
  (*Endless Sands*), spell and creature copying (*Mirrorpool*), combat-damage
  control-changing lands (*Contested War Zone*), opponent-lifegain mana lands
  (*Grove of the Burnwillows*), pain/any-combination/five-color lands (*Ancient
  Tomb*, *Mana Confluence*, *Cascading Cataracts*, *Crystal Quarry*), animated
  creature-lands including infect, vigilance, unblockable, `{X}` pump, and
  Layer-7d power/toughness switching (*Blinkmoth Nexus*, *Inkmoth Nexus*,
  *Celestial Colonnade*, *Creeping Tar Pit*, *Hissing Quagmire*, *Lavaclaw
  Reaches*, *Lumbering Falls*, *Needle Spires*, *Shambling Vent*, *Stirring
  Wildwood*, *Wandering Fumarole*), and its official Gatherer Oracle rulings
- *Magic: The Gathering—FINAL FANTASY* (FIN): every unique official Gatherer
  FIN card is parsed from official Gatherer Oracle text and modeled, including
  Tiered modal additional costs (CR 702.183, *Fire Magic*, *Thunder Magic*),
  Meld (CR 701.42 / 713, *Fang, Fearless l'Cie* + *Vanille, Cheerful l'Cie* →
  *Ragnarok, Divine Deliverance*, including combined front-face mana value,
  copy MV `0`, transform immunity, and face-up splitting when leaving the
  battlefield), Adventure Lands playable from exile obeying land-play timing
  (CR 716.3d, *Ishgard, the Holy See // Faith & Grief*, *Lindblum, Industrial
  Regency // Mage Siege*), Saga creatures including Sorcery-front transforming
  Saga entry with finality counters (*Esper Origins // Summon: Esper Maduin*,
  *Terra, Magical Adept // Esper Terra*, *Clive, Ifrit's Dominant // Ifrit,
  Warden of Inferno*), Job select Equipment (*Summoner's Grimoire*), player
  protection from opponents (*Absolute Virtue*), cleanup damage retention and
  damage redirection (*Ancient Adamantoise*), forced-heads first coin flips
  (*Edgar, King of Figaro*), transform emblem creation and emblem death-trigger
  doubling (*Sephiroth, Fabled SOLDIER // Sephiroth, One-Winged Angel*, *The
  Masamune*), enters-untapped lands (*The Wandering Minstrel*), uncopyable
  ability copying (*Gogo, Master of Mimicry*), opponent-death exile-with-lifegain
  replacement (*The Darkness Crystal*), blight-counter land-type stripping and
  stackless extra `{C}` mana triggers (*Ultima, Origin of Oblivion*), linked
  opponent-creature transformation (*Zenos yae Galvus // Shinryu, Transcendent
  Rival*), all-counter + LKI-Equipment transfer (*Zack Fair*), non-God
  half-sacrifice (*Zodiark, Umbral God*), additional end steps (*Y'shtola
  Rhul*), Vehicle crew-history extra combats (*Balthier and Fran*), Equipment
  token copies sacrificed at next upkeep (*Firion, Wild Rose Warrior*),
  lesser-mana-value shared exile play (*Triple Triad*), alternating
  controller/opponent card picks (*Memories Returning*), sidequests and
  equipment control-loss unattach (*Sidequest: Catch a Fish*, *Sidequest: Play
  Blitzball*, *Unexpected Request*, *Stolen Uniform*), Town lands (*Starting
  Town*, *Town Greeter*), *Vivi Ornitier*, *Traveling Chocobo*, *Quina, Qu
  Gourmet*, *Cloud, Midgar Mercenary*, and its official Gatherer Oracle rulings
- *Magic: The Gathering—FINAL FANTASY Commander* (FIC): every unique official
  Gatherer FIC card is parsed from official Gatherer Oracle text and modeled,
  including Ninjutsu (CR 702.49a and 702.49c, *Yuffie, Materia Hunter*:
  hand activation returning an unblocked attacker to enter tapped and attacking
  the same player, planeswalker, or battle—or tapped and not attacking if that
  defender is gone—honoring hand-departure fizzle and post-blockers combat-step
  timing; CR 702.49b persistent reveal on the stack remains unmodeled), Blitz
  (CR 702.152a alternative cost including graveyard blitz permissions and
  Layer-6 battlefield static granting non-copiable Haste and the dies-draw
  trigger, plus CR 608.3g end-step sacrifice delayed trigger, *Sabin, Master
  Monk*), Party full-party checks (CR 700.8, *The Destined Thief*:
  distinct-creature matching across Cleric, Rogue, Warrior, and Wizard including
  Changeling), Support (CR 701.41a, *Generous Patron*: distinct target-creature
  `+1/+1` counter placement excluding self on creature permanents), Adapt (CR
  701.46, *Incubation Druid*: conditional `+1/+1` counter placement repeatable
  after losing all `+1/+1` counters), damage-prevention `+1/+1` counter
  replacement honoring the CR 615.12 unpreventable-damage rider (*Gatta and
  Luzzu*), creature-only damage-prevention reflexive triggers (*Judgment of
  Alexander*), monarch opponent-takeover continuous-effect expiry (*Garland,
  Royal Kidnapper*), next-declare-attackers-step delayed return even with zero
  attackers declared (*Noctis, Heir Apparent*), interactive counter-stripping
  ETB entry (*Sin, Unending Cataclysm*), arbitrary number choice on entry
  (*Squall, Gunblade Duelist*), eligible-only random modal trigger selection
  (*Umaro, Raging Yeti*, *Summon: Magus Sisters*), opponent-chosen distinct-card
  reanimation (*Rejoin the Fight*), optional per-player wheel (*Snort*),
  conditional hand-or-battlefield basic-land search (*Scholar of New Horizons*),
  *Cloud, Ex-SOLDIER*, *Y'shtola, Night's Blessed*, *Celes, Rune Knight*,
  *Tidus, Yuna's Guardian*, *Terra, Herald of Hope*, *Edgar, Master Machinist*,
  *Hildibrand Manderville // Gentleman's Rise*, *Locke, Treasure Hunter*,
  *Urianger Augurelt*, *Professor Hojo*, *Kefka, Dancing Mad*, *Yuna, Grand
  Summoner*, and its official Gatherer Oracle rulings
- *FINAL FANTASY: Through the Ages* (FCA): every unique official Gatherer FCA
  card is parsed from official Gatherer Oracle text and modeled, including
  Commander ninjutsu (CR 702.49d, *Yuriko, the Tiger's Shadow*: hand and
  command-zone activation without paying or increasing commander tax, returning
  an unblocked attacker to enter tapped and attacking the same player or
  planeswalker without triggering attack triggers), Dash (CR 702.109, *Ragavan,
  Nimble Pilferer*: sorcery-speed alternative cast cost, Layer-6 battlefield
  static haste gated on retaining Dash, CR 608.3g end-step return-to-hand
  delayed trigger if still on the battlefield, and clone non-copiability),
  Spectacle (CR 702.137, *Light Up the Stage*: alternative cast cost unlocked
  when any opponent lost life this turn regardless of subsequent life gain or
  player departure while preserving original timing and mana value), colored
  mana life-payment substitution (*K'rrik, Son of Yawgmoth*: interactive
  optional 2-life substitution for `{B}` in spell and activation costs while
  preserving mana value and respecting life locks), opponent sorcery-speed cast
  restrictions overriding Flash and ignore-timing permissions (*Teferi, Mage of
  Zhalfir*), tapped-for-mana production multiplication (CR 106.12b, *Nyxbloom
  Ancient*) and nonland triggered mana abilities (CR 106.12a, *Kinnan, Bonder
  Prodigy*), top-of-library life-payment casting (*Bolas's Citadel* honoring
  CR 118.9a single-alternative-cost exclusivity), *Inalla, Archmage Ritualist*
  command-zone eminence trigger, *Vial Smasher the Fierce* first-spell-each-turn
  random-opponent damage, *Jodah, the Unifier* cascade-like legendary exile
  including MDFC back faces, *Atraxa, Grand Unifier* multi-type reveal choice,
  *Carpet of Flowers* main-phase optional trigger, *Strixhaven Stadium* point
  counters and combat-damage loss, unrestricted non-optional library searches
  requiring a card when nonempty (CR 701.23b, *Diabolic Intent*), *Varragoth,
  Bloodsky Sire*, *Syr Konrad, the Grim*, *Tymna the Weaver*, *Venser, Shaper
  Savant*, *Dovin's Veto*, *Ranger-Captain of Eos*, *Adeline, Resplendent
  Cathar*, *Winota, Joiner of Forces*, *Gix, Yawgmoth Praetor*, *Mizzix's
  Mastery*, *Urza, Lord High Artificer*, *Yawgmoth, Thran Physician*, *Kraum,
  Ludevic's Opus*, *Fatal Push*, *Rhystic Study*, *Godo, Bandit Warlord*, and
  its official Gatherer Oracle rulings
- *Tarkir: Dragonstorm* (TDM): every unique official Gatherer TDM card is parsed
  from official Gatherer Oracle text and modeled, including Omen cards
  (CR 721, *Bloomvine Regent // Claim Territory*, *Dirgur Island Dragon //
  Skimming Strike*, *Disruptive Stormbrood // Petty Revenge*, *Twinmaw
  Stormbrood // Charring Bite*: normal vs. Omen casting across hand, exile, and
  resolution free casts, main-face-only off-stack characteristics, shuffle into
  owner's library on resolution (including stack copies, which then cease to
  exist via CR 704.5e state-based actions),
  graveyard fallback when countered or fizzled, Flashback/Harmonize exile
  precedence, and Omen card-name choices), Harmonize (CR 702.180, *Channeled
  Dragonfire*, *Nature's Rhythm*, *Songcrafter Mage*: graveyard alternative cast
  with optional single untapped creature tapping—including summoning-sick
  creatures and `{X}` costs—reducing only generic mana by power, CR 734.1 untap
  reversal on illegal proposal, printed mana value preservation on the stack,
  sorcery timing enforcement, temporary Harmonize grants, and leave-stack exile
  replacement), Mobilize (CR 702.181, *Voice of Victory*, *Zurgo, Thunder's
  Decree*, *Avenger of the Fallen*: attack triggers—multiple instances
  triggering separately per CR 113.2c—creating `N` or
  `X` tapped and attacking `1/1` red Warrior tokens with interactive per-token
  player/planeswalker attack-target selection unified with CR 616.1 token
  multipliers such as *Elspeth, Storm Slayer*, and a one-shot delayed end-step
  sacrifice trigger), Endure (CR 701.63, *Fortress Kin-Guard*, *Warden of the
  Grove*, *Krumar Initiate*: resolution-time choice between `N` `+1/+1` counters
  and an `N/N` white Spirit token with automatic Spirit fallback when off the
  battlefield or counters can't be put, no-op for endure 0 per CR 701.63b, plus
  LKI counter counts), Flurry
  second-spell triggers (*Cori-Steel Cutter*, *Cori Mountain Stalwart*,
  *Highspire Bell-Ringer*, *Taigam, Master Opportunist*), Renew graveyard
  counter-granting activations (*Adorned Crocodile*, *Alchemist's Assistant*,
  *Naga Fleshcrafter*), flash-with-Behold casting (*Molten Exhale*), clan-choice
  Sieges (*Barrensteppe Siege*, *Frostcliff Siege*, *Glacierwood Siege*,
  *Hollowmurk Siege*, *Windcrag Siege*), per-color Dragon counter placement and
  distinct-Dragon win checking (*Call the Spirit Dragons*), non-targeting
  chosen-source damage reflection and draw (*New Way Forward*),
  first-counter-this-turn triggers (*Stalwart Successor*), three-color
  library-to-graveyard search (*Lotuslight Dancers*), Dragon-conditional
  land-search placement (*Embermouth Sentinel*), Dragon/Omen restricted mana
  (*Maelstrom of the Spirit Dragon*), optional free Dragon casting
  (*Dracogenesis*), combat-damage exile-and-free-cast (*Kotis, the Fangkeeper*),
  self-graveyard finality-counter casting (*Hundred-Battle Veteran*), empty-hand
  discard legality (*Reverberating Summons*, *Narset, Jeskai Waymaster*),
  *Magmatic Hellkite*, *Dragonfire Blade*, *Dragonbroods' Relic*, *Karakyk
  Guardian*, *Strategic Betrayal*, *Desperate Measures*, *Stormscale Scion*, and
  its official Gatherer Oracle rulings
- *Tarkir: Dragonstorm Commander* (TDC): every unique official Gatherer TDC card
  is parsed from official Gatherer Oracle text and modeled, including Eternalize
  (CR 702.129, *Timeless Witness*: sorcery-speed graveyard activation exiling
  itself as a cost to create a `4/4` black Zombie token copy with no mana cost
  and mana value `0`), Gold predefined tokens (CR 111.10c, *Curse of Opulence*:
  tap-free sacrifice-for-any-color mana artifacts), `-0/-1` toughness counters
  (CR 122.1a, *Wall of Roots*), the five Tarkir Commander face/backup pairs
  (*Felothar the Steadfast*, *Betor, Ancestor's Voice*, *Shiko and Narset,
  Unified*, *Elsha, Threefold Master*, *Teval, the Balanced Scale*, *Kotis,
  Sibsig Champion*, *Zurgo Stormrender*, *Neriv, Crackling Vanguard*, *Eshki,
  Temur's Roar*, *Ureni of the Unwritten*) and the five commander-gated *Will of
  the …* spells (*Will of the Abzan*, *Will of the Jeskai* including empty-hand
  discard legality, *Will of the Mardu*, *Will of the Sultai*, *Will of the
  Temur*), `Khans` / `Dragons` anchor choice gating (*Frontier Siege*),
  intrinsic basic-land mana ability copying from exiled lands (*Steward of the
  Harvest*), total-power-capped group targeting rechecked on resolution against
  graveyard CDAs (*Reunion of the House*), unspent red mana retention with
  resolution-time `payAnyMana` CR 603.12 reflexive damage (*Leyline Tyrant*),
  any-number Myr tapping with LKI defending-target damage (*Myr Battlesphere*),
  turn-order Tempting offer token scaling (*Tempt with Vengeance*),
  counter-exile immediate free casting (*Transcendent Dragon*), library-top
  creature haste grants (*Thundermane Dragon*), last-combat-excluded random
  attackers (*Territorial Hellkite*), created-token-only end-step counts
  excluding resolving permanent spell copies (*Thalisse, Reverent Medium*),
  graveyard Omen flashback (*Lier, Disciple of the Drowned*), target-count draw
  triggers (*Voracious Bibliophile*), additive black Zombie reanimation
  (*Necromantic Selection*), conditional defender attacks (*Weathered
  Sentinels*), Dragon-controlled untapped land entry (*Temple of the Dragon
  Queen*), bounded number-range choices (*Expel the Interlopers*),
  command-zone commander placement and return (*Hellkite Courser*),
  attacks-this-combat tokens (*Legion Warboss*), *Colossal Grave-Reaver*,
  *Consuming Aberration*, *Welcome the Dead*, *Selvala's Stampede*, and its
  official Gatherer Oracle rulings
- *Aetherdrift* (DFT): every unique official Gatherer DFT card is parsed from
  official Gatherer Oracle text and modeled, including Embalm (CR 702.128,
  *Cursecloth Wrappings*: graveyard sorcery-speed activation exiling the card as
  a cost to create a white Zombie token copy with no mana cost and mana value
  `0`), activated-ability Exert costs (CR 701.43, *Basri, Tomorrow's Champion*:
  exerting as an activation cost so the permanent skips its controller's next
  untap step), Equipment planeswalkers (*The Aetherspark* attaching to creatures
  without being attackable while attached), Saddle and Crew static overrides
  (Pilot additive saddle/crew power bonuses without altering actual power and
  *Interface Ace* toughness-based saddling/crewing), Exhaust reuse and triggers
  (*Elvish Refueler* once-per-turn exhaust reactivation, *Boom Scholar* exhaust
  cost reduction, *Pit Automaton* non-mana exhaust copying, *Loot, the
  Pathfinder*, *Afterburner Expert*), main-phase-only stacked extra combats
  (*Full Throttle*), speed modification (*Spikeshell Harrier*) and strict
  highest-speed comparisons (*Far Fortune, End Boss*), linked graveyard-exile
  entry counters (*Mimeoplasm, Revered One*), even/odd counter-parity predicates
  (*Sab-Sunen, Luxa Embodied*), CR 400.7h reanimation target remapping
  (*Coalstoke Gearhulk*, *Tune Up*), atomic conditional-destination library
  searches (*Guidelight Pathmaker*), step-bound mana-color choice (*Radiant
  Lotus*), opponent-owned spell cast triggers (*Gonti, Night Minister*),
  this-combat-only Pirate-and-Vehicle attack checks (*Fearless Swashbuckler*),
  the *Aetherdrift* Verge land cycle (*Bleachbone Verge*, *Riverpyre Verge*,
  *Sunbillow Verge*, *Wastewood Verge*, *Willowrush Verge*), *Ketramose, the New
  Dawn*, *Monument to Endurance*, *Vnwxt, Verbose Host*, *Mendicant Core,
  Guidelight*, *Lifecraft Engine*, *Quag Feast*, *Riverchurn Monument*, and its
  official Gatherer Oracle rulings
- *Aetherdrift Commander* (DRC): every unique official Gatherer DRC card is
  parsed from official Gatherer Oracle text and modeled, including Energy
  counters (`{E}`, CR 107.14: `CounterKind.energy`, `CostItem.payPlayerCounters`
  across mana abilities, activated abilities, static alternative costs, fixed
  optional costs including zero-energy payment for mana value `0` targets, and
  variable `"pay one or more {E}"` choices with `"that much"`/`X` bindings and
  reflexive triggers — *Aether Hub*, *Servant of the Conduit*, *Solar
  Transformer*, *Aetherwind Basker*, *Aetherworks Marvel*, *Aetherflux Conduit*,
  *Confiscation Coup*, *Nissa, Worldsoul Speaker*, *Pia Nalaar, Chief
  Mechanic*, *Rampaging Aetherhood*, *Territorial Aetherkite*, *Lightning
  Runner*, *Saheeli, Radiant Creator*, *Peema Aether-Seer*), Aftermath (CR
  702.127: graveyard-only right split-half casting via `Action.castSplitRight`
  and exiling on leaving the stack — *Dusk // Dawn*, *Never // Return*),
  player-counter and permanent-counter doubling (*Aetheric Amplifier*),
  turn-order opponent-artifact/enchantment destruction (*Druid of
  Purification*), linked creature-imprint Layer 4/7 P/T and subtype copying
  (*Duplicant*), all-zone non-battlefield creature-type granting (*Maskwood
  Nexus*), must-block-if-able combat enforcement (*Peema Aether-Seer*),
  per-event extra Thopter replacement with CR 616.1 non-commuting ordering
  (*Stridehangar Automaton*), multi-token dies creation (*Triplicate Titan*),
  conditional embalm-only copy modifications (*Vizier of Many Faces*),
  permanent-only opponent non-mana activation triggers (*Wizened Mentor*),
  *God-Pharaoh's Gift*, *Hashaton, Scarab's Fist*, *Temmet, Naktamun's Will*,
  *The Scarab God*, *Crowded Crypt*, *Bespoke Battlewagon*, *Damn*, *Forgotten
  Creation*, and its official Gatherer Oracle rulings
- *Innistrad Remastered* (INR): every unique official Gatherer INR card is
  parsed from official Gatherer Oracle text and modeled, including Madness (CR
  702.35: discard-to-exile replacement, timing-ignoring madness cast trigger,
  and static madness grants persisting after source departure — *Fiery Temper*,
  *Alchemist's Greeting*, *Falkenrath Gorger*), Emerge (CR 702.119:
  creature-sacrifice alternative cost with generic-only mana-value reduction —
  *Abundant Maw*, *Elder Deep-Fiend*), Disturb (CR 702.146: graveyard
  transformed casting with leave-stack/graveyard exile replacement — *Lunarch
  Veteran // Luminous Phantom*), Soulbond (CR 702.95: ETB creature pairing,
  paired Layer-6 ability sharing, and automatic unpairing on leave/control
  change/noncreature SBA — *Deadeye Navigator*), Exploit (CR 702.110: optional
  ETB creature sacrifice and `"when this creature exploits a creature"` triggers
  — *Overcharged Amalgam*), Splice onto Arcane (CR 702.47: hand-card reveal
  additional cost appending spliced rules text onto non-self Arcane spells —
  *Through the Breach*), Escalate discard costs (CR 702.120: *Collective
  Brutality*), Siege and non-Siege Battles (CR 310 / CR 704.5v–y: defense
  counters, protector selection per 310.9a/310.12a and 704.5x–y SBA
  reassignment, combat targeting per 310.9b and damage-to-defense removal per
  310.6/120.3h, and Siege defeated exile-and-cast-transformed trigger per
  310.12b — *Invasion of Innistrad // Deluge of the Dead*), Blood tokens (CR 111.10g: *Bloodtithe
  Harvester*), Meld pairs (CR 713 / CR 701.42: *Bruna, the Fading Light* +
  *Gisela, the Broken Blade* → *Brisela, Voice of Nightmares*, *Graf Rats* +
  *Midnight Scavengers* → *Chittering Host*, *Hanweir Battlements* + *Hanweir
  Garrison* → *Hanweir, the Writhing Township*), post-controlled extra turn
  scheduling (*Emrakul, the Promised End*), two-pile permanent sacrifice choice
  (*Liliana of the Veil*), opponent-sacrifice protection (*Sigarda, Host of
  Herons*), opponent life-payment punisher choices (*Vexing Devil*, *Killing
  Wave*), life-total immediate loss check (*Triskaidekaphobia*), stack-wide
  spell/ability exile (*Summary Dismissal*), token-and-spirit graveyard
  splitting (*Soul Separator*), equipment unattach triggers (*Stitcher's
  Graft*), Aura reattachment activation (*Bound by Moonsilver*), Werewolf and
  planeswalker TDFCs (*Archangel Avacyn*, *Arlinn Kord*, *Delver of Secrets*,
  *Garruk Relentless*, *Mayor of Avabruck*, *Westvale Abbey*), *Snapcaster
  Mage*, *Edgar Markov*, *Hermit Druid*, *Cultivator Colossus*, *Tamiyo, Field
  Researcher*, *Wedding Announcement*, and its official Gatherer Oracle rulings
- *Foundations Jumpstart* (J25): every unique official Gatherer J25 card is
  parsed from official Gatherer Oracle text and modeled, including cascade
  exiled-land placement before casting (*Averna, the Chaos Bloom*, CR 702.85),
  counter-removal damage prevention with single-counter simultaneous batching
  and CR 615.12 unpreventable-damage handling (*Undergrowth Champion*),
  opponent-effect discard-to-battlefield replacement participating in CR 616.1
  choices while preserving discard triggers (*Obstinate Baloth*),
  counter-to-owner's-hand spells respecting Flashback exile replacements
  (*Remand*), fixed-target spell copying with LKI preservation when the
  original spell leaves the stack (*Frontline Heroism*, CR 707.10c), tokens
  entering the battlefield already blocking without firing declared-blocker
  triggers (*Brimaz, King of Oreskos*, CR 509.4), can't-block-alone
  restrictions (*Mogg Flunkies*, CR 509.1b), per-blocker must-block-object
  requirements (*Maraleaf Rider*, CR 509.1c), conditional creature-subtype
  haste mana riders (*Carnelian Orb of Dragonkind*, CR 106.6), simultaneous
  APNAP opponent stack-wide counter-unless-paid (*Whirlwind Denial*),
  per-turn self-activation threshold delayed sacrifice (*Dragon Whelp*, CR
  513.2 / 603.7b), damaged-player conditional scry (*Play with Fire*),
  in-library free casting without exiling (*Treasure Keeper*), graveyard
  activated-ability triggers with LKI zone fallback (*Neerdiv, Devious Diver*),
  non-targeting combat exile with exiled-name opponent cast lock (*Godsend*),
  exact-two Legend Rule exemption (*Brothers Yamazaki*), conditional kicked
  target-count expansion (*Blood Beckoning*), long-form behold additional costs
  (*Dragon's Fire*), distinct graveyard mana-value counting (*Sudden Insight*),
  highest-mana-value artifact upkeep checks (*Padeem, Consul of Innovation*),
  toughness-exceeds-power draw and toughness combat damage (*Plagon, Lord of
  the Beach*), *Zada, Hedron Grinder*, *Time to Feed*, *Basri's Lieutenant*,
  *Goblin Rabblemaster*, *Isareth the Awakener*, *Rev, Tithe Extractor*,
  *General Kreat, the Boltbringer*, *Evereth, Viceroy of Plunder*, *Cynette,
  Jelly Drover*, *Shroofus Sproutsire*, *Bounty of Skemfar*, *Jadelight
  Ranger*, *Sandstorm Crasher*, and its official Gatherer Oracle rulings
- *Magic: The Gathering Foundations* (FDN): every unique official Gatherer FDN
  card is parsed from official Gatherer Oracle text and modeled, including
  prior-cast-only spell copying (*Thousand-Year Storm*, CR 707.10), turn-order
  opponent-may-sacrifice combat triggers (*Desecration Demon*), any-card-name
  (including land) ETB naming with non-mana ability locking (*Sorcerous
  Spyglass*, CR 201.4a / 605.1a), card-filtered exile-instead-of-graveyard
  replacements (*Dryad Militant*, CR 614.1a / 704.5g), noncombat-only peer
  damage prevention (*Crystal Barricade*, CR 615), two-way combat damage
  prevention respecting trample lethal assignment (*Fog Bank*, CR 615 /
  702.19b), spell-filtered any-type mana spending (*Vizier of the Menagerie*,
  CR 609.4b), non-linked exile play permissions across permanent instances
  (*Tinybones, Bauble Burglar*), first-time-each-of-your-turns life-gain
  triggers (*Cat Collector*), tap-grantor granted activation costs (*Fishing
  Pole*), single-permanent combat-damage prevention (*Fleeting Flight*),
  delayed end-step returns preserving LKI counter counts (*Nine-Lives
  Familiar*, CR 400.7 / 603.7b), creature-type choice followed by counted ETB
  fellowship counters (*Banner of Kinship*, CR 614.1c / 616.1e), exact-life
  resolution checks (*Hidetsugu's Second Rite*), *Blasphemous Edict*, *Curator
  of Destinies*, *Abyssal Harvester*, *Drakuseth, Maw of Flames*, *Elenda,
  Saint of Dusk*, *Etali, Primal Storm*, *Genesis Wave*, *Gratuitous Violence*,
  *Harbinger of the Tides*, *Hoarding Dragon*, *Liliana, Dreadhorde General*,
  *Ovika, Enigma Goliath*, *Perforating Artist*, *Redcap Gutter-Dweller*,
  *Soulstone Sanctuary*, *Sphinx of Forgotten Lore*, and its official Gatherer
  Oracle rulings
- *Magic: The Gathering Foundations Commander* (FDC): every unique official
  Gatherer FDC card is parsed from official Gatherer Oracle text and modeled,
  including Read ahead Sagas (CR 702.155, *The Elder Dragon War*: stackless
  as-it-enters starting-chapter lore-counter choice skipping earlier chapters
  on the turn it entered while still triggering chapters added later that turn
  and all crossed chapters on subsequent turns), full six-kind Gift support
  across instant/sorcery spells and permanent ETB triggers (CR 702.174,
  *Consumed by Greed*, *Scrapshooter*: Food, card, tapped Fish, extra turn,
  Treasure, and Octopus gifts), per-creature blocking taxes integrated with
  CR 509.1c blocking requirements and declare-blockers mana activation
  (*Archangel of Tithes*), simultaneous one-to-one token fighting (*Ezuri's
  Predation*), simultaneous all-colored-permanent sacrifice (*All Is Dust*),
  cast-time greatest-power divided damage (*Monstrous Onslaught*),
  controller-aware monarch untap exceptions (*Fall from Favor*),
  other-player-turn cast windows (*Serra Avenger*), trample excess bite damage
  (*Ram Through*), conditional Plains-or-hand landfall reanimation (*Emeria
  Shepherd*), Discover mana-value difference Treasure creation (*Hit the Mother
  Lode*), impulse-exile delayed end-step remaining-card burn (*Dragonhawk,
  Fate's Tempest*), Lieutenant commander buffs (*Angelic Field Marshal*,
  *Tyrant's Familiar*), *Endless Atlas*, *Goddric, Cloaked Reveler*, *Goreclaw,
  Terror of Qal Sisma*, *Graaz, Unstoppable Juggernaut*, *Ichor Wellspring*,
  *Kalitas, Traitor of Ghet*, *Kenrith's Transformation*, *Linvala, the
  Preserver*, *Misleading Signpost*, *Outpost Siege*, *Oversold Cemetery*,
  *Pugnacious Hammerskull*, *Spinerock Knoll*, *Surrak and Goreclaw*,
  *Tangleweave Armor*, *Thickest in the Thicket*, *Whiptongue Hydra*, *Wojek
  Investigator*, and its official Gatherer Oracle rulings
- *Mystery Booster 2* (MB2): every unique official Gatherer MB2 card (regular,
  Alchemy, and playtest cards) is parsed from official Gatherer Oracle text and
  modeled, including snow mana (`{S}`, CR 107.4h, with live snow-source mana
  provenance in `ManaPool` and `ManaSolver`), colorless Phyrexian mana
  (`{C/P}`), playtest land-drop (`{D}`) and legendary (`{L}`) mana symbols,
  per-turn draw caps (*Spirit of the Labyrinth*, *Narset, Parter of Veils*),
  life-total caps (*You Compleat Me*), delayed end-step game loss (*Final
  Fortune*), Level up (CR 702.87), multi-half split cards, `planeswalkerwalk`
  (*Plain Walker*), *Karn, the Great Creator*, *Giver of Runes*, *Urza's Saga*,
  *Pact of Negation*, *Summoner's Pact*, *Dryad Arbor*, *Chain Lightning*,
  *Goblin Charbelcher*, *Oath of Druids*, *Lim-Dûl's Vault*, *Minsc & Boo,
  Timeless Heroes*, *Rusko, Clockmaker*, *Tenacious Pup*, *Indicate*, *Kozilek,
  Compleated*, *Cleaver Blow*, *Boulder Jockey*, *The Heron Moon*, *Wowzer, the
  Aspirational*, *Flanking Licid*, *Champion of the Hareish*, *Essence of
  Ajani*, and its official Gatherer Oracle rulings
- *Mystery Booster 2: Convention Edition Eternal* (EB2): every unique official
  Gatherer EB2 card (*Mardu Outrider*, *Goblin Gang Leader*, and *Velukan
  Dragon*) is parsed from official Gatherer Oracle text and modeled, covering
  mandatory discard additional casting costs, Goblin token ETB triggers,
  six-sided die-roll attack and block power boosts (`+X/+0`, where `X` is the
  result minus 1), and its official Gatherer Oracle ruling coverage (none
  published on Gatherer)
- *Duskmourn: House of Horror* (DSK): every unique official Gatherer DSK card
  is parsed from official Gatherer Oracle text and modeled, including Room
  split enchantments (CR 709.5a–j / CR 116.2m: left- and right-door casting via
  `Action.cast` and `Action.castSplitRight`, locked-door battlefield masking for
  names, mana costs/value per CR 709.5 / CR 202.3a, and abilities,
  non-cast/copied-spell entry with both doors locked and mana value `0` per
  CR 709.5d / CR 707.10, sorcery-speed stackless `Action.unlockDoor` special
  actions per CR 709.5e / CR 116.2m honoring door-unlock cost reductions such as
  *Inquisitive Glimmer*, locking and unlocking effects per CR 709.5f–g via
  *Keys to the House* and *Ghostly Keybearer*, unlock-time static effect
  timestamps matching *Porcelain Gallery*'s Gatherer ruling on *Dollmaker's Shop
  // Porcelain Gallery*, eight differently-named unlocked Room doors win
  checking on *Central Elevator // Promising Stairs*, and graveyard play
  permissions on *Walk-In Closet // Forgotten Cellar*), Manifest
  Dread (CR 701.62: top-two look/choose-one-manifested-and-rest-to-graveyard
  with one-card direct manifest, zero-card trigger firing on *Paranormal
  Analyst*, face-down `2/2` masking and turn-face-up special actions even after
  losing abilities, and creature-only free reveals on *Hauntwoods Shrieker*),
  Eerie enchantment-ETB and fully-unlocked-Room triggers (*Entity Tracker*),
  Survival second-main-phase tapped intervening-if triggers including once-ever
  limits and strictly distinct creature power picks (*Acrobatic Cheerleader*,
  *Reluctant Role Model*, *Rip, Spawn Hunter*), Shard predefined enchantment
  tokens (CR 111.10e) and LKI exiled-creature copying (*Niko, Light of Hope*),
  Impending and the *Everywhere* all-basic-land-types token (*Overlord of the
  Hauntwoods*, *Overlord of the Mistmoors*, *Overlord of the Balemurk*,
  *Overlord of the Boilerbilges*, *Overlord of the Floodpits*), hexproof-and-ward
  bypassing (*Nowhere to Run*), face-up-turning locks (*Unable to Scream*),
  Enduring noncreature enchantment return (*Enduring Innocence*, *Enduring
  Courage*, *Enduring Curiosity*, *Enduring Tenacity*, *Enduring Vitality*),
  damage-to-mill prevention (*The Mindskinner*), *Twitching Doll*, *Trial of
  Agony*, *Doomsday Excruciator*, *Grievous Wound*, *Splitskin Doll*, *Osseous
  Sticktwister*, *Fear of Missing Out*, *Leyline of Transformation*, *The Tale
  of Tamiyo*, and its official Gatherer Oracle rulings
- `∞` (Infinity, CR 702.186) and Harness (CR 701.64, *The Mind Stone*): static
  Layer-6 ability granting for keyword, activated (including mana, Equip, and
  Exhaust), triggered (including LKI, state, and triggered mana), and static
  abilities while harnessed on the battlefield, with canonical `∞ —` `ToOracle`
  round-trip, idempotent harnessing, persistence across control change, phasing,
  and ability loss, and non-copiability
- Max speed (CR 702.178, *Tsagan, Raider Warlord*): static Layer-6 ability
  granting for keyword, activated (including mana, Equip, Exhaust, and
  non-battlefield hand/graveyard activations), triggered (including LKI, state,
  triggered mana, and non-battlefield cast/graveyard/cycle triggers), and static
  abilities while your speed is 4 on the battlefield and in non-battlefield zones
  where the granted ability states it functions (CR 702.178b), with canonical
  `Max speed —` `ToOracle` round-trip and explicit CR 702.178a wording equivalence
- Monstrosity (CR 701.37, *Fleecemane Lion*): pause-safe `Monstrosity N` /
  `Monstrosity X` execution across CR 616.1 counter replacements and `N = 0` /
  counter prevention, `"When ~ becomes monstrous"` and watcher triggers (self,
  controlled creature, batch `"one or more"`, and attached host) with canonical
  `ToOracle` round-trip, `"monstrous"` / `"non-monstrous"` predicates and
  activation restrictions, non-copiable designation persistence until leaving the
  battlefield, and CR 701.37c linked-`X` resolution across triggered (including
  LKI, divided damage, and counted/filtered targets), static, activated, and mana
  abilities
- Afterlife (CR 702.135, *Ministrant of Obligation*, *Seraph of the Scales*,
  *Afterlife Insurance*): cumulative look-back death trigger (`Afterlife N`,
  including `Afterlife 0` and multiple independent instances per CR 702.135b)
  creating `N` `1/1` white and black Spirit creature tokens with flying when the
  permanent is put into a graveyard from the battlefield, with canonical
  `ToOracle` round-trip, `afterlife` keyword-predicate matching, Layer 1a/3/6
  grants, removals, timestamps, `cantHaveKeywords`, and dependencies, CR 603.2d
  death-trigger doubling, and CR 616.1 token replacements
- Intimidate (CR 702.13, *Accursed Spirit*, *Heirs of Stromkirk*,
  *Executioner's Hood*): non-cumulative evasion ability (CR 702.13a–c)
  restricting blockers to artifact creatures and/or creatures sharing a color
  with the attacker (`ColorSet.sharesColor`, honoring CR 105.2c colorless
  exclusion, Devoid, face-down permanents, and color indicators), with canonical
  `ToOracle` round-trip, `intimidate` keyword-predicate matching, CR 509.1b–c/h
  combat requirements and already-blocked permanence, Two-Headed Giant joint
  blocking, and Layers 1a/3/4/5/6 interactions
- Horsemanship (CR 702.31, *Shu Cavalry*, *Sun Quan, Lord of Wu*, *Lu Bu,
  Master-at-Arms*, *Riding the Dilu Horse*): non-cumulative evasion ability
  (CR 702.31a–c) preventing creatures without horsemanship from blocking a
  creature with horsemanship while allowing creatures with horsemanship to block
  creatures with or without horsemanship, with canonical `ToOracle` round-trip,
  `horsemanship` / `without horsemanship` keyword-predicate matching, face-down
  Morph masking, CR 509.1b–c/h combat requirements and already-blocked
  permanence, Two-Headed Giant joint blocking, and Layers 1a/3/6 interactions
- Bushido (CR 702.45, *Devoted Retainer*, *Kitsune Blademaster*, *Konda, Lord
  of Eiganjo*, *Ronin Houndmaster*): cumulative declare-blockers triggered
  ability (`Bushido N`, including `Bushido 0` and multiple independent instances
  per CR 702.45b) giving the creature `+N/+N` until end of turn whenever it
  blocks or becomes blocked (CR 509.3a/c, once per combat even when blocked by
  multiple creatures), with canonical `ToOracle` round-trip, `bushido` /
  `without bushido` keyword-predicate matching, face-down Morph masking,
  CR 603.2d trigger doubling, Two-Headed Giant joint blocking, and
  Layers 1a/3/6/7b–7d interactions
- Poisonous (CR 702.70, *Virulent Sliver*, *Snake Cult Initiation*): cumulative
  combat-damage triggered ability (`Poisonous N`, including `Poisonous 0` and
  multiple independent instances per CR 702.70b) giving the damaged player `N`
  poison counters via the stack whenever this creature deals combat damage to a
  player (CR 702.70a / 104.3d, independent of damage amount, distinct from
  simultaneous Toxic/Infect placement), with canonical `ToOracle` round-trip,
  `poisonous` / `without poisonous` keyword-predicate matching, face-down Morph
  masking, CR 603.2d combat-damage trigger doubling, multiplayer damaged-player
  tracking, Two-Headed Giant 15-poison team loss (CR 810.8d / 810.10), and
  Layers 1a/3/6 interactions
- Ingest (CR 702.115, *Mist Intruder*, *Benthic Infiltrator*, *Culling Drone*):
  cumulative combat-damage triggered ability (`Ingest`, including multiple
  independent instances per CR 702.115b) having the damaged player exile the top
  card of their library face up via the stack whenever this creature deals combat
  damage to a player (CR 702.115a / 400.7 / 406.3, independent of damage amount,
  resolving safely on an empty library without CR 704.5b loss), with canonical
  `ToOracle` round-trip, `ingest` / `without ingest` keyword-predicate matching,
  face-down Morph masking, CR 603.2d combat-damage trigger doubling, multiplayer
  damaged-player tracking (incl. CR 800.4 departure), Two-Headed Giant per-head
  library isolation (CR 810.5; CR 805.10b / 805.10e via CR 810.7), and Layers 1a/3/6 interactions
- Frenzy (CR 702.68, *Frenzy Sliver*): cumulative declare-blockers triggered
  ability (`Frenzy N`, including `Frenzy 0` and multiple independent instances
  per CR 702.68b) giving the creature `+N/+0` until end of turn whenever it
  attacks and isn't blocked (CR 509.1h / 509.3g, including creatures entering
  attacking before Declare Blockers via Myriad and departed-defender CR 506.4c
  unblocked triggers, while excluding blocked, blocking, and post-blocker Sneak
  creatures), with canonical `ToOracle` round-trip, `frenzy` / `without frenzy`
  keyword-predicate matching, face-down Morph masking, CR 603.2d trigger
  doubling (distinct from attack-trigger-only doublers per CR 509.3g), 3-player
  FFA and Two-Headed Giant joint blocking (CR 810.7 / 805.10d / 810.9), and
  Layers 1a/3/6/7b–7d interactions
- Afflict (CR 702.130): cumulative declare-blockers triggered ability
  (`Afflict N`, including `Afflict 0` and multiple independent instances per
  CR 702.130b) causing the defending player to lose `N` life via the stack
  whenever this creature becomes blocked (CR 509.1h / 509.3c — once per combat
  even when multi-blocked, bypassing damage prevention and player Hexproof per
  CR 119.3 / 120.3 while honoring `cantLoseLife` (CR 119.8),
  `lifeTotalCantChange`, and CR 614 life-loss replacements, with exact
  CR 506.4c / 508.5 defending-player resolution across mid-stack removal from
  combat, phasing, control change, planeswalker destruction before vs. after
  attacker removal, and CR 800.4a departure), with canonical `ToOracle`
  round-trip, `afflict` / `without afflict` keyword-predicate matching,
  face-down Morph masking, CR 603.2d trigger doubling (distinct from
  attack-trigger-only doublers per CR 509.3c), 3-player FFA and Two-Headed
  Giant joint blocking, shared life, and team life-loss locks (CR 810.7 /
  805.10b,d,e / 810.8a / 810.9a,h), and Layers 1a/3/6 interactions
- Rampage (CR 702.23): cumulative declare-blockers triggered ability
  (`Rampage N`, including `Rampage 0` and multiple independent instances per
  CR 702.23c) giving the creature `+N/+N` until end of turn for each creature
  blocking it beyond the first whenever it becomes blocked (CR 509.1h / 509.3c
  — once per combat, calculated once on resolution per CR 611.2d / 702.23b so
  pre-resolution blocker changes affect the bonus while post-resolution changes
  do not, clamping at `+0/+0` when ≤ 1 blocker remains and counting 0 blockers
  if the attacker leaves combat under CR 506.4 while blockers remain blocking
  creatures per CR 509.1g), with canonical `ToOracle` round-trip, `rampage` /
  `without rampage` keyword-predicate matching, face-down Morph masking
  (CR 708.2a / 708.8), CR 603.2d trigger doubling (distinct from
  attack-trigger-only doublers per CR 509.3c), 3-player FFA and Two-Headed
  Giant joint blocking (CR 810.7 / 805.10d), cleanup expiry (CR 514.2), and
  Layers 1a/3/6/7b–7d interactions
- Job select (CR 702.182, *Warrior's Sword*, *White Mage's Staff*, *Black Mage's Rod*):
  cumulative enters-the-battlefield triggered ability (`Job select`, including
  multiple independent instances per CR 113.2c) creating a `1/1` colorless Hero
  creature token and attaching this Equipment to it via the stack (CR 702.182a
  / 603.6a / 701.3a–b — mid-resolution CR 704.3 SBA safety before SBAs check,
  CR 115.10a non-targeting through Shroud/Hexproof, CR 702.16d protection
  blocking attachment, CR 301.5c–d animated/stolen/non-Equipment handling,
  CR 400.7 blink, CR 702.26b phasing, and CR 616.1 token replacements with
  legal-host attachment pool filtering), with canonical `ToOracle` round-trip,
  `job select` / `without job select` keyword-predicate matching, face-down
  Morph masking (CR 708.2a / 708.8), CR 603.2d ETB trigger doubling and
  suppression, 3-player FFA (incl. CR 800.4a departure) and Two-Headed Giant
  per-head control isolation (CR 810.5), and Layers 1a/3/6 interactions
- Outlast (CR 702.107, *Abzan Falconer*, *Ainok Bond-Kin*, *Tuskguard Captain*):
  battlefield sorcery-speed activated ability (`Outlast [cost]`, expanding to
  `"[Cost], {T}: Put a +1/+1 counter on this creature. Activate only as a
  sorcery."` per CR 702.107a across mana, `{0}`, `{X}`, and non-mana costs,
  supporting multiple distinct Outlast instances per CR 113.2c, CR 302.6 /
  602.5a summoning sickness vs. Haste / `activateAsThoughHaste` and noncreature
  permanents per CR 700.7, CR 307.5 sorcery timing, CR 118.3 tap/untap
  fail-closed guards, CR 602.2 / 734.1 proposal reversal, CR 605.1a stack &
  *Stifle* interaction, CR 616.1 counter replacements, CR 101.2 counter
  prevention, CR 704.5q counter annihilation, activated-ability cost reductions
  and locks, and mid-stack CR 113.7a / 400.7 / 609.3 / 702.26b edge cases),
  with canonical `ToOracle` round-trip, `outlast` / `without outlast`
  keyword-predicate matching, face-down Morph masking (CR 708.2a / 708.8),
  3-player FFA (incl. CR 800.4a departure) and Two-Headed Giant per-head
  control & mana isolation (CR 810.5), and Layers 1a/3/6 interactions (incl.
  CR 612.2 non-mana cost text changes and `copyActivatedFrom` graveyard copying)
- For Mirrodin! (CR 702.163, *Hexgold Halberd*, *Dragonwing Glider*, *Barbed Batterfist*):
  cumulative enters-the-battlefield triggered ability (`For Mirrodin!`, including
  multiple independent instances per CR 113.2c) creating a `2/2` red Rebel
  creature token and attaching this Equipment to it via the stack (CR 702.163a
  / CR 603.6a / 701.3a–b — honoring CR 704.3 mid-resolution SBA safety, CR 115.10a
  non-targeting through Shroud/Hexproof, CR 702.16d protection blocking
  attachment, CR 301.5c–d animated/stolen/de-Equipmented & CR 700.7
  non-Equipment handling, CR 113.7a ability loss, CR 609.3 destroy/bounce,
  CR 400.7 blink, CR 702.26b phasing, and CR 616.1 token replacements with
  legal-host attachment pool filtering), with canonical `ToOracle` round-trip,
  `for Mirrodin!` / `without for Mirrodin!` keyword-predicate matching,
  face-down Morph masking (CR 708.2a / 708.8), CR 603.2d ETB trigger doubling
  and suppression, 3-player FFA (incl. CR 800.4a departure) and Two-Headed Giant
  per-head control isolation (CR 810.5), and Layers 1a/3/6 interactions (incl.
  CR 612.2 color-word & creature-type text-change immunity)
- Soulshift (CR 702.46, *Thief of Hope*, *Promised Kannushi*, *Forked-Branch Garami*):
  cumulative look-back dies triggered ability (`Soulshift N`, including `Soulshift 0`
  and multiple independent instances per CR 702.46b) targeting a Spirit card with
  mana value `N` or less in your graveyard (CR 115.1d / 603.3d / 603.10a) and
  optionally returning it to your hand on resolution (CR 702.46a — honoring
  Kindred Spirits CR 308, Changeling CR 702.73a / 604.3, graveyard Hexproof /
  Shroud / Protection bypass CR 702.11b / 702.16b / 702.18a, token exclusion
  CR 108.2b / 111.6 / 704.5d, `{X}` off-stack MV CR 202.3e, split combined MV
  CR 202.3d / 709.4b, transforming DFC front-face graveyard & back-face look-back
  CR 712.6a,d, Adventurer normal-face MV CR 716.4, self-targeting when MV ≤ `N`,
  simultaneous deaths & APNAP ordering CR 603.3b, noncreature / token / stolen
  permanents CR 400.3 / 603.3a / 109.5, and mid-stack CR 400.7 / 608.2b fizzle),
  with canonical `ToOracle` round-trip, `soulshift` / `without soulshift`
  keyword-predicate matching, face-down Morph masking (CR 708.2a / 708.8 / 708.9),
  CR 603.2d death-trigger doubling, 3-player FFA (incl. CR 800.4a departure) and
  Two-Headed Giant per-head graveyard isolation (CR 810.5), and Layers 1a/3/6
  interactions (incl. CR 612.2 `Spirit → Goblin` text-change immunity)
- Fading (CR 702.32, *Blastoderm*, *Skyshroud Behemoth*, *Tangle Wire*):
  cumulative ETB fade-counter replacement and upkeep triggered ability (`Fading N`,
  including `Fading 0`, `CounterKind.fade`, and multiple independent instances per
  CR 113.2c) entering with `N` fade counters (`entersWithFadingCounters`) and
  removing a fade counter at the beginning of your upkeep or sacrificing the
  permanent if you can't (CR 702.32a — non-sacrifice when removing the last fade
  counter distinct from Vanishing CR 702.63a, no intervening-if at 0 fade counters,
  reanimate / blink CR 400.7 / token / noncreature / extra-upkeep *Paradox Haze* /
  Proliferate CR 701.34 / *Nesting Grounds* paths, sacrifice bypassing Indestructible /
  Shield / Regeneration while honoring `cantSacrificeObject` and CR 701.21a mid-stack
  control changes, official CR 707.5 *Clone* + *Skyshroud Behemoth* interaction, and
  CR 614.12 / 616.1 counter replacements), with canonical `ToOracle` round-trip,
  `fading` / `without fading` keyword-predicate matching, face-down Morph masking
  (CR 708.2a / 708.8), transforming DFCs (CR 712.11a / 712.15), CR 603.2d trigger
  doubling, 3-player FFA (incl. CR 800.4a departure) and Two-Headed Giant shared
  upkeep (CR 805.4 / 810.5), and Layers 1a/3/6 interactions (incl. CR 612.2
  text-change immunity)
- Dethrone (CR 702.105, *Marchesa, the Black Rose*, *Scourge of the Throne*, *Dack's Duplicate*):
  cumulative declare-attackers triggered ability (`Dethrone`, including multiple
  independent instances per CR 702.105b) putting a `+1/+1` counter on this
  creature whenever it attacks the player with the most life or tied for most
  life (CR 702.105a / CR 508.1m / 508.3a — evaluating `PlayerPred.mostLife`
  across all living players including the attacking creature's controller and
  signed negative life totals, resolving via the stack before Declare Blockers
  with no intervening-if per CR 603.4, excluding planeswalker attacks per
  CR 508.3a and entering attacking via Myriad/Sneak per CR 508.4, honoring
  Skulk CR 702.118 blocking timing, Mentor CR 702.134 simultaneous-trigger
  ordering per CR 603.3b / 608.2b, CR 115.10a non-targeting through Shroud /
  Protection, crewed Vehicles CR 702.122, extra combats, `cantHaveCountersPutOn`
  CR 101.2, CR 616.1 counter replacements, CR 122.6 counter triggers, CR 704.5q
  counter annihilation, and mid-stack CR 113.7a / 506.4 / 700.7 / 122.1 / 400.7 /
  702.26b edge cases), with canonical `ToOracle` round-trip, explicit CR 702.105a
  wording equivalence, `dethrone` / `without dethrone` keyword-predicate matching,
  face-down Morph masking (CR 708.2 / 708.2a / 708.8), CR 603.2d permanent &
  attack trigger doubling, 3-player FFA (incl. CR 800.4a / 104.3a departed
  highest-life player exclusion) and Two-Headed Giant shared team life & combat
  (CR 805.10b via CR 810.7, CR 810.9a), and Layers 1a/3/6 interactions (incl.
  CR 612.2 text-change immunity and CR 702.178b non-battlefield guard)
- Flanking (CR 702.25, *Benalish Cavalry*, *Cavalry Master*, *Sidewinder Sliver*):
  cumulative declare-blockers triggered ability (`Flanking`, including multiple
  independent instances per CR 702.25b) giving each blocking creature without
  flanking `-1/-1` until end of turn via the stack (CR 702.25a / CR 509.1h /
  509.3d — triggering once per blocking creature without flanking via
  `TriggerPattern.becomesBlockedBy`, applying before combat damage with CR 704.5f
  0-toughness SBA kills including Indestructible CR 702.12b & First strike
  CR 702.7 blockers while keeping the attacker blocked per CR 509.1h and enabling
  Trample CR 702.19b full-damage assignment, with no intervening-if per CR 603.4,
  non-targeting per CR 115.10a through Shroud / Hexproof / Protection CR 702.16b,e,
  APNAP ordering with Bushido CR 603.3b / 101.4 / 702.45a, Myriad CR 702.116,
  planeswalker attacks incl. CR 506.4c planeswalker destruction, crewed Vehicles
  CR 702.122, Menace / First strike / Double strike / Lifelink / 0-power
  attackers, *Cavalry Master* & CR 613.8 Layer 6 dependencies, mid-stack CR 113.7a /
  400.7 / 506.4 / 702.26b edge cases, and CR 514.2 cleanup expiry, while excluding
  flanking blockers, unblocked / blocking / post-blocker-Sneak CR 508.4 creatures,
  effect-only `becameBlocked` `#[]` per CR 509.3d, and non-battlefield zones per
  CR 113.6 / 702.178b), with canonical `ToOracle` round-trip, explicit CR 702.25a
  wording equivalence, `flanking` / `without flanking` keyword-predicate matching,
  face-down Morph masking on both attackers and blockers (CR 708.2 / 708.2a /
  708.8 / 116.2b), CR 603.2d trigger doubling distinct from attack-trigger-only
  doublers, 3-player FFA (incl. CR 800.4a departure), Two-Headed Giant joint
  blocking (CR 810.7 / 805.10d), and Layers 1a/3/6/7b–7d interactions (incl.
  CR 612.2 text-change immunity)
- Fabricate (CR 702.123, *Weaponcraft Enthusiast*, *Angel of Invention*, *Glint-Sleeve Artisan*):
  cumulative enters-the-battlefield triggered ability (`Fabricate N`, including
  `Fabricate 0` and multiple independent instances per CR 702.123b) letting its
  controller choose on resolution (CR 608.2d) to pay the CR 118.12 cost of
  putting `N` `+1/+1` counters on this permanent (`CostItem.putCounters`) or, if
  they don't, create `N` `1/1` colorless Servo artifact creature tokens
  (`TokenSpec.fabricateServo`, CR 702.123a / CR 603.6a — honoring CR 614.17b /
  608.2d / 101.2 unpayable-cost fallback when the permanent left the
  battlefield, died to CR 704.5f 0-toughness SBA, blinked per CR 400.7, phased out
  per CR 702.26b, or is blocked by `cantHaveCountersPutOn`, CR 614.16 effect-only
  counter replacement semantics where *Doubling Season* does not double the
  counter cost directly but doubles declined Servos and applies after a
  non-effect-only counter replacement such as *Doc Samson*, CR 115.10a
  non-targeting through Shroud / Hexproof / Protection, noncreature permanents
  per CR 122.1, CR 603.3a / 109.5 mid-stack control changes, CR 113.7a ability
  loss, CR 704.5q counter annihilation, and CR 616.1 counter & token
  replacements), with canonical `ToOracle` round-trip, `fabricate` /
  `without fabricate` keyword-predicate matching, face-down Morph masking
  (CR 708.2 / 708.8 / 116.2b), transforming DFCs (CR 712.11a / 712.15),
  CR 603.2d ETB trigger doubling & suppression, 3-player FFA (incl. CR 800.4a
  departure) and Two-Headed Giant per-head control isolation (CR 810.5), and
  Layers 1a/3/6 interactions (incl. CR 612.2 text-change immunity and CR 702.178b
  non-battlefield guard)
- Training (CR 702.149, *Hopeful Initiate*, *Savior of Ollenbock*, *Torens, Fist of the Angels*):
  cumulative declare-attackers triggered ability (`Training`, including multiple
  independent instances per CR 702.149b) putting a `+1/+1` counter on this
  creature whenever it and at least one other creature with power greater than
  this creature's power attack (`TriggerPattern.attacksWithGreaterPower`,
  `PermanentOp.train`, CR 702.149a / CR 508.1m / 508.3a), plus CR 702.149c
  `"when/whenever <subject> trains"` triggers (`Game.finishTrain` /
  `WorkStep.finishTrain` / `PermanentEvent.trained` / `TriggerPattern.trains`)
  firing if and only if a resolving training ability actually puts one or more
  `+1/+1` counters on this creature (pause-safe across CR 616.1 counter
  replacements — honoring signed Layer 7 power comparisons incl. negative
  powers, single trigger per instance when multiple stronger allies attack,
  split player/planeswalker attack destinations, no intervening-if clause per
  CR 603.4, pre-blocker Skulk CR 702.118 & Mentor CR 702.134 stacking per
  CR 603.3b / 608.2b, CR 115.10a non-targeting through Shroud / Hexproof /
  Protection, crewed Vehicles CR 702.122, extra combats, `cantHaveCountersPutOn`
  CR 101.2 suppressing both the counter and `"trains"`, CR 614.16 / 616.1
  counter replacements, CR 122.6 counter triggers, CR 704.5q counter
  annihilation, mid-stack CR 113.7a / 506.4 / 700.7 / 122.1 / 400.7 / 702.26b /
  603.3a edge cases, and CR 508.3a exclusion of Myriad / Sneak creatures entering
  attacking), with canonical `ToOracle` round-trip, `training` / `without
  training` keyword-predicate matching, face-down Morph masking (CR 708.2 /
  708.2a / 708.8 / 116.2b), CR 603.2d attack-trigger doubling of Training
  distinct from non-attack `"trains"` triggers, 3-player FFA (incl. CR 800.4a
  departure), Two-Headed Giant combat & per-head control isolation (CR 810.5 /
  810.7 / 805.10d), Layers 1a/3/6/7a–7d interactions (incl. CR 612.2
  text-change immunity and CR 113.6 battlefield-only zone scope), and formal
  contracts in `Mtg/Engine/Proofs/RulesTrainingLayer6.lean` and
  `Mtg/Engine/Proofs/RulesTraining.lean`
- Living metal (CR 702.161, *Optimus Prime, Autobot Leader*, *Slicer, High-Speed Antagonist*, *Megatron, Destructive Force*):
  non-cumulative Layer 4 battlefield static ability (`Living metal`, redundant
  across multiple instances per CR 113.2c) making this permanent an artifact
  creature in addition to its other types during its controller's turn
  (`MechanicKeyword.livingMetal`, `KeywordAbility.livingMetalTypeMod`,
  `Game.evalLayer4Full`, CR 702.161a / CR 613.1d — animating Vehicles with
  printed P/T per CR 208.3 / 301.7b without Crew on your turn and reverting to
  noncreature on opponents' turns while allowing Crew CR 702.122 to block,
  honoring extra turns CR 500.7, CR 302.6 summoning sickness vs. Haste
  CR 702.10b & opponent-turn Flash entry, adding both `.artifact` and
  `.creature` on non-artifact permanents with CR 208.5 / 704.5f 0-toughness
  SBAs and type deduplication, turn-transition attachment SBAs per
  CR 301.5c / 303.4d / 704.5m–n,p, CR 113.6 / 702.178b non-battlefield exclusion,
  CR 613.1b → 613.1d mid-turn control changes & CR 506.4 combat removal,
  CR 614.12 ETB lookahead & CR 616.1c *Clone*, CR 702.26b phasing, CR 613.7
  timestamps & CR 613.8 Layer 4 dependencies, CR 305.7 *Blood Moon* & *Song of
  the Dryads* stripping, and CR 613.1d / 613.1f / 613.6 Layer 4 vs. Layer 6
  separation across *Dress Down* / `loseKeywords` / `cantHaveKeywords` removals
  and Layer 6 keyword grants), with canonical `ToOracle` round-trip, explicit
  CR 702.161a wording equivalence, `living metal` / `without living metal`
  keyword-predicate matching, face-down Morph masking (CR 708.2 / 708.8 /
  116.2b / 506.4 / 509.1h), transforming DFCs (CR 701.27a / 712.15),
  3-player FFA turn isolation, Two-Headed Giant shared team turns (CR 810.2 /
  805.4a), and CR 612.2 text-change immunity
- Bloodthirst (CR 702.54, *Skarrgan Pit-Skulk*, *Gorehorn Minotaurs*, *Petrified Wood-Kin*, *Bloodlord of Vaasgoth*):
  cumulative enters-the-battlefield static replacement ability (`Bloodthirst N`
  per CR 702.54a and `Bloodthirst X` per CR 702.54b, including `Bloodthirst 0`
  and multiple independently applying instances per CR 702.54c) putting `N` or
  `X` `+1/+1` counters on this permanent as it enters when an opponent was dealt
  damage this turn (`CountedKeyword.bloodthirst`, `MechanicKeyword.bloodthirstX`,
  `GameEvent.damageDealtToPlayersThisTurn`, `Game.opponentDamageDealtThisTurn`,
  `entersWithBloodthirstCounters` in `EtbReplacements.lean` — honoring combat
  and noncombat opponent damage, next-turn reset, `0/0` CR 704.5f SBA survival,
  CR 122.6 counter-placement & post-Bloodthirst ETB triggers, Infect CR 702.90a,
  `lifeTotalCantChange` & `cantLoseLife` CR 119.8, opponent self-damage,
  partially prevented damage, and same-spell damage before entry while excluding
  self-damage, non-damage life loss incl. Afflict CR 702.130, fully prevented
  damage CR 120.8, and permanent/planeswalker damage CR 120.3, across cast,
  reanimate, blink CR 400.7, token, Flash, and noncreature paths, CR 400.7a–b /
  611.2a / 611.3a–b stack spell grants incl. *Bloodlord of Vaasgoth* with exact
  CR 613.7a–b timestamps vs. *Dress Down*, full `AbilitySet` transfer, and
  source/duration-scoped battlefield persistence, CR 614.12 / 616.1
  control-change controller opponents, *Clone* CR 616.1c, transforming DFCs
  CR 616.1d / 712.11a,15, and CR 616.1g counter replacements incl. *Doubling
  Season*, *Doc Samson*, non-commuting interactive ordering, *Solemnity*
  `cantHaveCountersPutOn`, Graft/Modular/printed coexistence, and CR 704.5q
  `-1 / -1` annihilation), with canonical `ToOracle` round-trip, `bloodthirst` /
  `without bloodthirst` (matching both `Bloodthirst N` and `Bloodthirst X`) and
  `bloodthirst X` keyword-predicate matching, face-down Morph masking
  (CR 708.2a / 708.8 / 116.2b), CR 702.26b phasing, 3-player FFA incl. CR 800.4i
  departed-opponent damage, Two-Headed Giant teammate exclusion & multi-head
  opponent summation (CR 102.3 / 810.9), and CR 612.2 text-change immunity
- Absorb (CR 702.64, *Lymph Sliver*): cumulative battlefield static damage
  prevention ability (`Absorb N` per CR 702.64a, including `Absorb 0` and
  multiple independently applying instances per CR 702.64c) preventing up to `N`
  damage from any one source at any one time (`CountedKeyword.absorb`,
  `PreventionKind.preventStaticDamageToPermanent`, `ReplacementEffectKind.absorbPreventDamage`,
  `Game.absorbValues`, and `Game.replaceDamage` in `Damage.lean` — applying
  separately to simultaneous damage from multiple sources and to damage from the
  same source at different times per CR 702.64b / CR 615.10 across multi-blocker
  combat, mass damage, Double strike, repeated spells, regular fights vs.
  single-event CR 701.14c self-fights, Planeswalkers per CR 700.7 / 120.3c,
  crewed Vehicles per CR 702.122, Trample CR 702.19b & Deathtouch + Trample
  CR 702.2c lethal assignment ignoring prevention, Lifelink CR 702.15, Wither
  CR 702.80, Infect CR 702.90, excess damage CR 120.10, Indestructible CR 702.12,
  damage triggers, departed LKI sources CR 113.7a / 608.2h, CR 615.12 global and
  combat-only unpreventable damage, and full CR 616.1 non-commuting interactive
  ordering against damage multipliers incl. 3-step interleaved multi-Absorb
  choices, additive damage modifiers CR 615.6 / 614.7a, shield counters, CR 615.7
  finite prevention shields, prevent-all-but-N, damage-to-counters prevention,
  and CR 614.9 damage redirection while commuting cleanly across multiple Absorb
  instances), with canonical `ToOracle` round-trip, explicit CR 702.64a static
  wording equivalence, `absorb` / `without absorb` keyword-predicate matching,
  face-down Morph masking (CR 708.2a / 708.8 / 116.2b), transforming DFCs
  (CR 712.11a / 712.15), CR 702.26b phasing, 3-player FFA incl. CR 800.4a
  departure, Two-Headed Giant joint blocking & per-head CR 616.1 chooser
  isolation (CR 810.5 / 810.7), and Layers 1a/3/6 interactions (incl. CR 612.2
  text-change immunity and CR 702.178b non-battlefield guard)
- Renown (CR 702.112, *Topan Freeblade*, *Honored Hierarch*, *Consul's
  Lieutenant*, *Valeron Wardens*, *Relic Seeker*, *Enshrouding Mist*):
  cumulative combat-damage-to-a-player triggered ability with intervening-if
  `"if it isn't renowned"` (`CountedKeyword.renown`, `Keyword.renown`,
  `PermanentDesignation.renowned` / `PermanentDesignationTag.renowned`,
  `Status.renowned`, `EventObject.renowned`, `KeywordAbility.expand`, and
  `expandedKeywordTriggers` — putting `N` `+1/+1` counters on this permanent
  and marking it renowned via the stack per CR 702.112a / CR 603.4, with
  multiple instances triggering separately per CR 702.112c and subsequent
  instances doing nothing once renowned, `Renown 0` & *Solemnity* CR 101.2 /
  101.3 still making the permanent renowned, pause-safe CR 616.1 non-commuting
  counter replacement ordering, CR 122.6 counter triggers, CR 704.5q counter
  annihilation, First strike CR 702.7, Double strike CR 702.4, Trample
  CR 702.19b incl. simultaneous lethal combat death CR 702.112b, Infect
  CR 702.90a, Lifelink CR 702.15, Shroud CR 115.10a, CR 702.112b non-copiable
  permanent designation persisting across Layer 6 `loseAllAbilities`, control
  changes, phasing out/in CR 702.26d, DFC transformation CR 712.15, and
  de-animation CR 700.7 while resetting on leaving the battlefield per CR 400.7,
  `"becomes renowned"` watcher triggers, `"renowned"` / `"non-renowned"`
  predicates & conditions, canonical `ToOracle` round-trip, explicit CR 702.112a
  wording equivalence, `renown` / `without renown` keyword-predicate matching,
  face-down Morph masking CR 708.2a / 708.8 / 116.2b, CR 603.2d trigger
  doubling, Layers 1a/3/6 incl. CR 612.2 text-change immunity and CR 702.178b
  non-battlefield guard, 3-player FFA incl. CR 800.4a departure, and
  Two-Headed Giant per-head isolation per CR 810.5 / 810.7 / 805.10b,e)
- Reinforce (CR 702.77, *Mosquito Guard*, *Burrenton Bombardier*, *Earthbrawn*,
  *Swell of Courage*, *Hunting Triad*, *Rustic Clachan*, *Fowl Strike*):
  hand-zone instant-speed activated ability (`Reinforce N—[cost]` and
  `Reinforce X—[cost]`, expanding via `KeywordAbility.expand` /
  `ActivatedAbility.reinforceAbility` into `"[Cost], Discard this card: Put N/X
  +1/+1 counters on target creature."` per CR 702.77a while continuing to exist
  as an activated ability across all zones for effects checking activated
  abilities per CR 702.77b — supporting mana, `{0}`, `{X}`, hybrid, Phyrexian,
  and non-mana costs including life, discard-other, sacrifice, tap, and mill;
  discarding as a cost before priority passes with normal discard triggers
  distinct from cycling triggers; creature targeting honoring Shroud, Hexproof,
  Ward, crime triggers, and CR 702.16b LKI Protection from the source card;
  CR 118.3 double-discard / discard+exile / `{T}` / `{Q}` fail-closed guards;
  CR 602.2 / 734.1 proposal reversal; CR 605.1a stack, *Stifle*, CR 608.2b
  fizzle, and CR 113.7a source-exile independence; CR 616.1 counter
  replacements, CR 101.2 *Solemnity*, CR 122.6 triggers, and CR 704.5q
  annihilation; *Pithing Needle* & Split Second locks, *Necrotic Ooze* graveyard
  copying per CR 702.77b, and hand-scoped vs. battlefield-scoped cost
  reductions), with canonical `ToOracle` round-trip, `reinforce` / `without
  reinforce` keyword-predicate matching, face-down Morph masking (CR 708.2a /
  708.8), Layers 1a/3/6 (incl. static/emblem hand grants, `Max speed —`
  CR 702.178b hand-only non-battlefield grant, CR 612.2 non-mana cost text
  changes, removals, timestamps, `cantHaveKeywords`, and dependencies),
  3-player FFA incl. CR 800.4a departure, and Two-Headed Giant per-head hand
  ownership isolation & teammate targeting (CR 810.5)
- Transfigure (CR 702.71, *Fleshwrither*): battlefield sorcery-speed activated
  ability (`Transfigure [cost]`, expanding via `KeywordAbility.expand` /
  `ActivatedAbility.transfigureAbility` into `"[Cost], Sacrifice this permanent:
  Search your library for a creature card with the same mana value as this
  permanent and put it onto the battlefield. Then shuffle. Activate only as a
  sorcery."` per CR 702.71a — supporting mana, `{0}`, `{X}`, hybrid, Phyrexian,
  and non-mana costs including life, discard, `{T}`, sacrifice-other, and mill;
  summoning-sickness independence when no `{T}` cost is present; immediate
  self-sacrifice cost payment before priority passes with dies/sacrifice triggers;
  exact-mana-value creature-card library filtering including artifact/enchantment
  creatures, `{X}` off-stack MV CR 202.3e, Adventurer normal-face MV CR 716.4,
  and front-face creature DFCs CR 712.8a; direct battlefield entry without
  casting while honoring ETB triggers/replacements, fail-to-find CR 701.23b, and
  shuffling CR 701.24e; battlefield LKI mana value across stolen permanents
  CR 400.3, *Rest in Peace*, *Clone* & copy effects, token copies & 0-MV tokens,
  noncreature permanents CR 700.7, face-down Morph CR 708.2a, transformed DFCs
  CR 202.3b / 712.6d, melded permanents CR 713.5c / 713.8, `{X}`-cost permanents,
  and stack-copied Transfigure abilities; CR 118.3 fail-closed self-removal &
  `cantSacrificeObject` guards, CR 602.2 / 734.1 proposal reversal, CR 601.2g
  self-mana before self-sacrifice, *Opposition Agent*, *Pithing Needle*, Split
  Second, *Training Grounds*, and multiple distinct instances per CR 113.2c),
  with canonical `ToOracle` round-trip, `transfigure` / `without transfigure`
  keyword-predicate matching, face-down Morph masking (CR 708.2a / 708.8),
  Layers 1a/3/6 (incl. CR 612.2 non-mana cost text changes, `Max speed —`
  CR 702.178b non-battlefield guard, `copyActivatedFrom` *Necrotic Ooze*,
  removals, timestamps, `cantHaveKeywords`, and dependencies), 3-player FFA
  incl. CR 800.4a departure, and Two-Headed Giant per-head control, mana, &
  library isolation (CR 810.5)
- Transmute (CR 702.53, *Muddle the Mixture*, *Tolaria West*, *Drift of
  Phantasms*, *Dimir House Guard*, *Dizzy Spell*, *Brainspoil*, *Dimir
  Infiltrator*): hand-zone sorcery-speed activated ability (`Transmute [cost]`,
  expanding via `KeywordAbility.expand` / `ActivatedAbility.transmuteAbility`
  into `"[Cost], Discard this card: Search your library for a card with the same
  mana value as the discarded card, reveal that card, and put it into your hand.
  Then shuffle your library. Activate only as a sorcery."` per CR 702.53a while
  continuing to exist as an activated ability across all zones per CR 702.53b —
  supporting mana, `{0}`, `{X}`, hybrid, Phyrexian, and non-mana costs including
  life, discard-other, sacrifice, tap, and mill; immediate cost discard before
  priority passes with normal discard triggers distinct from cycling triggers
  and non-spell behavior under *Silence* / Prowess; exact-mana-value library
  filtering across all card types including lands at MV 0 without consuming a
  land play, `{X}` off-stack MV CR 202.3e, Adventurer normal-face MV CR 716.4,
  DFC front-face MV CR 712.8a, and split-card combined MV CR 202.3d / 709.4b;
  reveal (`PlayerEvent.revealed`, CR 701.20), put into hand, fail-to-find
  CR 701.23b, and shuffling CR 701.24e including empty libraries; CR 307.5
  sorcery timing & strict hand-zone exclusivity; CR 903.4 Commander color
  identity via `keywordColors`; LKI mana value across split cards, `{X}`
  cards, DFCs, Adventurers, *Rest in Peace*, *Library of Leng*, mid-stack
  graveyard exile CR 113.7a, stack-copied Transmute, and *Stifle*; CR 118.3
  fail-closed hand-cost guards & CR 602.2 / 734.1 proposal reversal;
  *Opposition Agent*, *Pithing Needle*, Split Second, *Necrotic Ooze* graveyard
  copying per CR 702.53b, *Training Grounds* vs. hand-scoped cost reductions,
  and multiple distinct instances per CR 113.2c), with canonical `ToOracle`
  round-trip, `transmute` / `without transmute` keyword-predicate matching,
  face-down Morph masking (CR 708.2a / 708.8), Layers 1a/3/6 (incl. static &
  emblem hand grants, `Max speed —` CR 702.178b hand-only non-battlefield
  grant, CR 612.2 non-mana cost text changes, removals, timestamps,
  `cantHaveKeywords`, and dependencies), 3-player FFA incl. CR 800.4a departure,
  and Two-Headed Giant per-head hand, mana, & library isolation (CR 810.5)
- Unleash (CR 702.98, *Rakdos Cackler*, *Gore-House Chainwalker*, *Exava, Rakdos
  Blood Witch*, *Carnival Hellsteed*, *Chaos Imps*, *Thrill-Kill Assassin*):
  cumulative dual-static keyword ability (`MechanicKeyword.unleash`,
  `Keyword.unleash`, `Game.hasUnleash`, `Game.unleashCount`,
  `ReplacementEffectKind.{unleashPlusOneCounter,unleashDecline}`,
  `ReplCommClass.unleashChoice`) representing both the optional CR 614.1c /
  616.1e enters-the-battlefield replacement (`"You may have this permanent enter
  with an additional +1/+1 counter on it"`, chosen via `Action.chooseReplacement`
  or `Action.accept` / `Action.decline` with no stack trigger, commuting cleanly
  with enters-tapped / Bloodthirst / Graft / printed counters) and the
  conditional battlefield blocking restriction (`"This permanent can't block as
  long as it has a +1/+1 counter on it"` enforced in `Game.canBlock` and
  reflected in `KeywordAbility.expand` — honoring external `+1/+1` counters vs.
  non-`+1/+1` counters, counter removal & CR 704.5q `-1 / -1` annihilation, the
  Gatherer ruling keeping an already-blocking creature in combat, Layer 6
  ability loss & late temporary grants + cleanup expiry CR 514.2, CR 509.1c /
  101.2 `mustBeBlockedIfAble` / `mustBeBlockedByAll` exemption, `0/0` CR 704.5f
  SBA survival, CR 122.6 counter & post-Unleash ETB P/T triggers, non-cast
  reanimate/blink CR 400.7/library/Flash/single & multi-token/noncreature
  Artifact & crewed Vehicle entry, CR 113.2c multiple cumulative instances,
  CR 400.7a–b / 611.2a / 611.3a–b stack spell grants incl. exact CR 613.7a–b
  timestamps vs. *Dress Down*, CR 616.1b control-change chooser, CR 616.1c
  *Clone* & CR 707.2 non-copied counters, CR 616.1d transforming DFCs CR 712.11a
  / 712.15, and CR 616.1g *Doubling Season* / *Hardened Scales* single
  application & non-commuting ordering / *Solemnity* CR 101.2 auto-decline),
  with canonical `ToOracle` round-trip, `unleash` / `without unleash`
  keyword-predicate matching, face-down Morph masking (CR 708.2a / 708.8 /
  116.2b), phasing (CR 702.26b,d), Layers 1a/3/6 (incl. CR 612.2 text-change
  immunity, `Max speed —` CR 702.178b non-battlefield guard, removals,
  timestamps, `cantHaveKeywords`, and dependencies), 3-player FFA incl.
  CR 800.4a departure, and Two-Headed Giant per-head choice isolation & joint
  blocking (CR 810.5 / 810.7 / 805.10d)
- Entwine (CR 702.42, *Savage Beating*, *Betrayal of Flesh*, *Solar Tide*,
  *Barbed Lightning*, *Kaya's Guile*): static modal-spell keyword ability
  (`Keyword.entwine`, `KeywordAbility.entwineCosts`, `CardDef.entwineCosts`,
  `OptionChoiceKind.entwine`, `AdditionalCostChoice.entwine`,
  `GameEvent.wasEntwined`) choosing all modes of a modal spell when all modes
  are legal (`CR 702.42a`) and resolving every mode strictly in printed card
  order (`CR 702.42b`, incl. mid-resolution Layer-7 updates such as *Solar
  Tide*), with full mana, non-mana, mixed, Phyrexian/hybrid/`{0}`, and `{X}`
  additional-cost support (multi-permanent sacrifice incl. CR 601.2g
  tap-then-sacrifice, life payment, discard incl. empty-hand CR 701.9c, tap
  creature, graveyard exile, return to hand, counter removal, mill CR 701.17b,
  blight, behold, opponent life gain, poison counters, waterbend, and
  sacrifice-another-creature-or-artifact), cumulative independent per-instance
  any-or-all payment for multiple identical or distinct Entwine abilities
  (`CR 113.2c / 601.2b / 601.2f`), CR 601.2f cost modifications, CR 118.9d /
  118.10 alternative-cost composition (preserving committed life and enforcing
  disjoint object picks), CR 608.2b partial target fizzle, CR 734.1
  illegal-cast reversal, pause-safe CR 616.1 replacement handling during
  payment, CR 707.10 stack-copy mode preservation, Layers 3 & 6
  grants/removals/text changes, 3-player FFA incl. CR 800.4a departure, and
  Two-Headed Giant per-head resource isolation (CR 810.5)
- Ravenous (CR 702.156, *Aberrant*, *Hormagaunt Horde*, *Termagant Swarm*,
  *Tyrant Guard*, *Zoanthrope*): cumulative dual-ability keyword
  (`MechanicKeyword.ravenous`, `Keyword.ravenous`, `Game.hasRavenous`,
  `Game.ravenousCount`, `ReplacementEffectKind.entersWithRavenousCounters`)
  representing both the CR 614.1c / 616.1e / 107.3m enters-the-battlefield
  replacement (`"This permanent enters with X +1/+1 counters on it"`, evaluated
  in `EtbReplacements.lean` across cumulative instances) and the CR 603.4 /
  107.3m intervening-if ETB triggered ability (`"When this permanent enters, if
  X is 5 or more, draw a card."`, expanded in `KeywordAbility.expand` /
  `expandedKeywordTriggers` using `ValueExpr.spellChosenX .this` — honoring `X`
  threshold boundaries `0, 1, 4, 5, 6`, `0/0` CR 704.5f SBA survival & `X = 0`
  no-`"one or more"` counter-replacement guard, post-ETB P/T visibility,
  explicit CR 702.156a wording equivalence, double-`{X}` / additional
  `Kicker {X}` / alternative `Warp {X}` costs, noncreature permanents CR 700.7
  / 122.1, cost reductions preserving chosen `X`, cast-without-paying-mana-cost
  CR 107.3b, non-cast entries incl. reanimate / blink CR 400.7 / hand put /
  battlefield token copy, countered-onto-battlefield *Desertion* CR 107.3m,
  `StackOp.setChosenX`, CR 707.10f stack spell copies, CR 616.1c *Clone* & `{X}`
  copy spells, CR 603.4 counter-count independence where `X = 4` with *Doubling
  Season*/*Doc Samson* does not draw while `X = 5` with *Solemnity* and `0/0`
  SBA death still draws, non-commuting CR 616.1 counter replacements, printed
  `entersWithXPlusOne`/Graft coexistence, CR 704.5q annihilation, draw pipeline
  incl. `cantDrawCards`/draw doubling/empty-library CR 704.5b loss, mid-stack
  LKI & independence across removal/bounce/exile/blink/phasing CR 702.26b/*Dress
  Down* CR 113.7a/control change CR 603.3a/instant-speed `Monstrosity` CR
  701.37c vs. 107.3m/*Stifle*/trigger copy, CR 603.2d *Panharmonicon* & *Torpor
  Orb*, CR 113.2c cumulative multiple instances, CR 400.7a–b stack spell grants
  with CR 613.7a–b timestamps vs. *Dress Down*, CR 616.1b control-change ETB
  *Gather Specimens*, face-down Morph masking CR 708.2a/8, transforming DFCs
  CR 712.11a/15, Layers 1a/3/6 incl. CR 612.2 text-change immunity &
  `Max speed —` CR 702.178b non-battlefield guard, 3-player FFA CR 800.4a, and
  Two-Headed Giant per-head draw isolation CR 810.5)
- Detain (CR 701.35, *Archon of the Triumvirate*, *Azorius Arrester*, *Azorius
  Justiciar*, *Inaction Injunction*, *Isperia's Skywatch*, *Lavinia of the
  Tenth*, *Lyev Decree*, *Lyev Skyknight*, *Martial Law*, *New Prahv Guildmage*,
  *Soulsworn Spirit*, *Tax Collector*): keyword action (`PermanentOp.detain`,
  `GameRule.detained`, `ContinuousEffectSpec.detainedUntilNextTurnOf`,
  `Game.isDetained`, `Game.cantAttackByEffect`, `Game.detainPermanent`,
  `Game.detainPermanents`) with canonical `ToOracle` round-trip across targeted,
  up-to-N, mass non-targeting, activated, triggered, modal (*Tax Collector*
  `Tax` / `Arrest` with `PlayerRule.spellCostMore`), and equivalent explicit CR
  701.35a wording (`GameRule.cantAttack`, `GameRule.cantBlock`,
  `GameRule.cantActivateAbilitiesOf`), blocking attacking (overriding Haste,
  Vigilance, defender-override, Goad CR 701.15, and must-attack per CR 101.2 /
  508.1c–d), blocking (overriding Flying, Reach, and must-block requirements per
  CR 101.2 / 509.1b–c), and every activated ability for all players (regular,
  creature/artifact mana, basic-land intrinsic `{T}` mana and `ManaSolver` auto-tap,
  planeswalker loyalty CR 606.2, Equip, Crew, Outlast, Saddle, and any-player
  abilities per CR 602.5 / 605.3), while preserving static abilities, triggered
  abilities (including triggered mana abilities), Convoke cost tapping, CR 116.2b
  Morph turn-face-up special actions, already-stacked abilities (CR 113.7a), and
  already attacking/blocking creatures; noncreature-later-animated detention,
  *Lavinia of the Tenth* non-targeting (CR 115.10a) & per-permanent resolution
  lock-in across control changes and tokens vs. token copies, cleanup non-expiry
  (CR 514.2) & turn-start expiry (your turn, opponent's turn, extra turns
  CR 500.7, skipped turn CR 614.10a, overlapping multi-controller), CR 400.7
  blink, CR 707.2 *Clone*, Layer-6 *Dress Down* & late-granted activated ability,
  DFC transform (CR 712.15), Phasing (CR 702.26b,d), 3-player FFA CR 800.4m
  departed-controller expiry at skipped turn slot, Two-Headed Giant shared turns
  (CR 805.4 / 810.2) & joint blocking (CR 805.10 / 810.7), CR 724 turn control,
  deterministic `Game.replayEvents` replay, and scoped kernel-checked formal
  contracts in `Mtg/Engine/Proofs/RulesDetain.lean`
- Bolster (CR 701.39, *Cached Defenses*, *Dromoka's Gift*, *Honor's Reward*,
  *Abzan Advantage*, *Map the Wastes*, *Scale Blessing*, *Abzan Skycaptain*,
  *Anafenza, Kin-Tree Spirit*, *Dromoka, the Eternal*, *Elite Scaleguard*,
  *Dragonscale General*, *Gleam of Authority*, *Optimus Prime, Autobot
  Leader*): keyword action
  (`PlayerOp.bolster`, `Game.leastToughnessCreatures`,
  `ObjectChoiceAction.chooseBolsterTarget`, two-phase CR 101.4 APNAP
  `Game.stepBolsterChoose` / `Game.stepBolsterPut`) with canonical `ToOracle`
  round-trip across imperative (`"Bolster N"`, `"Bolster X"`, `"Bolster X, where
  X is ..."`), optional (`"You may bolster N."`), and multi-player
  (`"<who> bolsters N"`, `"Each player bolsters N"`) forms, Layer-7 signed
  least-toughness evaluation (CDAs, base-P/T setting, `-1/-1` counters &
  CR 704.5q annihilation, Auras, P/T switches, negative toughness CR 107.1b /
  704.3, marked-damage invariance CR 120.3e / 208.2 / 613.4), automatic
  unique-minimum selection
  and interactive tie-breaking with candidate validation and mandatory-choice
  enforcement, non-targeting selection across Shroud/Hexproof/Protection/Ward
  (CR 115.10a), Vehicles, phasing (CR 702.26b), face-down Morph (CR 708.2a),
  Layer-6 grants & *Dress Down* (CR 113.7a), sequential/follow-up outcome
  binding (*Scale Blessing*, `"That creature gains flying"`), `Bolster 0` &
  negative-`X` clamping (CR 107.1b / 122.6 / 614.1), pause-safe non-commuting
  CR 616.1 counter replacements (*Doubling Season* / *Hardened Scales*) &
  counter prevention (*Solemnity* CR 101.2), CR 122.6 / 603.2d *Panharmonicon*
  triggers, simultaneous single-batch multi-player APNAP resolution, 3-player
  FFA CR 800.4a mid-choice departure handling, Two-Headed Giant CR 810.5
  per-head creature isolation, CR 724 player control, deterministic
  `Game.replayEvents` replay, and scoped kernel-checked formal contracts in
  `Mtg/Engine/Proofs/RulesBolster.lean`
- Umbra armor (CR 702.89, *Hyena Umbra*, *Spider Umbra*, *Boar Umbra*, *Eel
  Umbra*, *Bear Umbra*, *Snake Umbra*, *Mammoth Umbra*, *Drake Umbra*, *Eland
  Umbra*, *Crab Umbra*, *Felidar Umbra*, *Dog Umbra*, *Umbra Mystic*):
  Aura static destruction replacement (one replacement per Aura under CR 702.89a
  / 616.1 / 614.6; `MechanicKeyword.umbraArmor`, `StaticReplacementSpec.umbraArmor`,
  `ReplacementEffectKind.umbraArmorDestroy`, `ReplacementKind.umbraArmorDestroy`,
  `Game.hasUmbraArmor`, `Game.isUmbraArmorAuraFor`, `Game.umbraArmorAurasFor`)
  with canonical `ToOracle` round-trip across keyword, explicit CR 702.89a
  static wording, conditional `"As long as another player controls enchanted
  creature ... Otherwise, this Aura has umbra armor."` (*Dog Umbra*), and
  Layer-6 Aura grants (*Umbra Mystic*, emblems, temporary grants, `Max speed —`
  CR 702.178b, `Solved —`, `∞ —`), full destruction replacement clearing all
  marked damage on the enchanted permanent and destroying the Aura instead
  across single-target destroy, lethal combat/noncombat/First strike/Deathtouch
  SBAs (CR 704.5g–h), `"can't be regenerated"` (*Wrath of God* CR 701.19b),
  post-Umbra 0-toughness SBAs (CR 704.5f), non-creature hosts (Artifacts,
  Lands, Planeswalkers), non-destruction boundaries (exile, bounce, shrink,
  sacrifice, Legend rule CR 704.5j), non-sacrifice destruction triggers and
  *Rest in Peace* exile redirects, indestructible host immunity (CR 702.12b) and
  indestructible Aura dual survival, simultaneous mass destruction (*Planar
  Cleansing*, destroying the Aura once even with shield counters or
  regeneration shields via `orderDestroyIdsForUmbra` and
  `auraDestroyedByUmbraInOpenBatch`), nested Umbra Auras, non-commuting CR
  616.1 interactive choices (multiple Umbra Auras, regeneration shields, shield
  counters), Layers 1a/3/4/6 (including non-Aura Equipment guard), Morph
  (CR 708), DFCs (CR 712), Phasing (CR 702.26b), 3-player FFA (CR 800.4a),
  Two-Headed Giant per-head control isolation (CR 810.5), deterministic
  `Game.replayEvents` replay, and scoped kernel-checked formal contracts in
  `Mtg/Engine/Proofs/RulesUmbraArmorLayer6.lean` and
  `Mtg/Engine/Proofs/RulesUmbraArmor.lean`
- Jump-start (CR 702.133, *Beacon Bolt*, *Chemister's Insight*, *Dihada's Ploy*,
  *Direct Current*, *Filigree Racer*, *Gravitic Punch*, *Maximize Altitude*,
  *Maximize Velocity*, *Niv-Mizzet, Supreme*, *Quasiduplicate*, *Radical Idea*,
  *Risk Factor*, *Sonic Assault*): graveyard-and-stack static keyword ability
  (CR 702.133a; `MechanicKeyword.jumpStart`, `Keyword.jumpStart`,
  `CastContextPred.jumpStartPaid`, `GyCastOption.jumpStart`,
  `AdditionalCostChoice.jumpStart`, `ProposedSpell.needsJumpStartDiscard`,
  `ReplacementEffectKind.jumpStartExile`, `GameEvent.castWithJumpStart`,
  `Game.hasJumpStart`, `Game.canCastWithJumpStart`,
  `Game.proposalDiscardPayable`) with canonical `ToOracle` round-trip across
  printed Jump-start spells, `"Each instant and sorcery card in your graveyard
  that's exactly two colors has jump-start."` (*Niv-Mizzet, Supreme*),
  until-end-of-turn `{E}{E}` reflexive graveyard grants (*Filigree Racer*),
  `"If this spell was cast using its jump-start ability"`, `Max speed —`
  (CR 702.178b), and `"lose"`/`"can't have jump-start"` Oracle forms; full
  CR 702.133a lifecycle from hand-to-graveyard → immediate same-turn graveyard
  recast with mandatory card-discard additional cost and leave-stack exile
  across resolution, countering, CR 608.2b fizzling, stack bounce, library
  tuck, *Remand* (CR 614.6 / 616.1), and CR 707.10 stack-copy exclusion;
  instant/sorcery resulting-spell gating across permanents, split cards
  (*Fire // Ice*), Adventures (CR 716), Omens (CR 721), and MDFCs (CR 712);
  CR 118.9d alternative costs (*Fist of Suns*-style static alternative costs,
  Overload, Spectacle, CR 118.6a Suspend cards), simultaneous mandatory
  double-discard and alternative additional cost preservation, Kicker/taxes/`{X}`,
  discard triggers, Madness (CR 702.35a), *Rest in Peace*, CR 734.1 reversal,
  interactive `GyCastOption` choice alongside static graveyard permissions and
  Flashback, locks (Split Second, *Silence*, *Drannith Magistrate*), Layers 3 & 6,
  3-player FFA (CR 800.4a), Two-Headed Giant per-head graveyard/hand isolation
  (CR 810.5), deterministic `Game.replayEvents` replay, and scoped
  kernel-checked formal contracts in
  `Mtg/Engine/Proofs/RulesJumpStartLayer6.lean` and
  `Mtg/Engine/Proofs/RulesJumpStart.lean`
- Scavenge (CR 702.97, *Slitherhead*, *Deadbridge Goliath*, *Dreg Mangler*,
  *Sluiceway Scorpion*, *Drudge Beetle*, *Terrus Wurm*, *Zanikev Locust*,
  *Golgari Decoy*, *Korozda Monitor*, *Varolz, the Scar-Striped*):
  graveyard sorcery-speed activated ability (CR 702.97a;
  `ParamKeywordTag.scavenge`, `ActivationMechanicTag.scavenge`,
  `KeywordAbility.scavenge`, `ActivatedAbility.scavengeAbility`,
  `ContinuousModification.grantScavengeEqualManaCost`, `Game.hasScavenge`,
  `Game.scavengeCosts`) with canonical `ToOracle` round-trip across printed
  Scavenge cards, `"Each creature card in your graveyard has scavenge. The
  scavenge cost is equal to its mana cost."` (*Varolz, the Scar-Striped*),
  plural and temporary until-end-of-turn graveyard grants, explicit verbatim
  CR 702.97a expanded text, `Max speed —` (CR 702.178b), and
  `"with"`/`"without scavenge"` / `"lose"` / `"can't have scavenge"` Oracle
  forms; mana, `{0}`, `{X}`, hybrid, Phyrexian, snow, and non-mana/mixed costs;
  immediate self-exile as cost before priority (with leaves-graveyard trigger
  and non-spell *Silence*/Prowess behavior); strict CR 307.5 sorcery timing and
  graveyard/owner exclusivity (CR 113.6b,m / 109.5); creature targeting
  (CR 700.13 crime, CR 702.21a Ward, Shroud, Hexproof, CR 702.16b LKI
  Protection); graveyard LKI power across 0/negative power (CR 107.1b),
  Layer 7a `*/*` CDAs (*Boneyard Wurm* incl. CR 601.2h / 602.2b pre-mill
  self-exile vs. phase-1 discard-before-exile),
  transforming DFCs (CR 712.8a), Adventurers (CR 716.4), Vehicles vs. non-PT
  noncreatures (CR 208.3), stack copies, *Stifle*, and CR 608.2b fizzle;
  *Varolz* equal-to-mana-cost grants honoring CR 107.3g–h `{X} → 0` / `{0}`
  fallback and CR 118.6 / 202.1b unpayable no-mana-cost cards (*Dryad Arbor*);
  CR 118.3 disjoint graveyard cost payment and fail-closed self-zone conflict
  guards; CR 602.2 / 734.1 reversal; CR 616.1 counter replacements (*Corpsejack
  Menace*, *Hardened Scales* + *Doubling Season*, *Solemnity*, CR 704.5q);
  *Pithing Needle*, Split Second, graveyard-scoped vs. *Training Grounds* cost
  reductions, *Necrotic Ooze*, *Rest in Peace*, CR 903.4 Commander color
  identity, Layers 1a/3/6 (incl. CR 612.2 non-mana cost text changes and Morph
  CR 708.2a), 3-player FFA (CR 800.4a), Two-Headed Giant per-head graveyard/mana
  isolation (CR 702.97a / 109.5 / 810.5) & teammate Hexproof targeting
  (CR 702.11b / 102.3), deterministic `Game.replayEvents`
  replay, and scoped kernel-checked formal contracts in
  `Mtg/Engine/Proofs/RulesScavenge.lean`,
  `Mtg/Engine/Proofs/CardAstContracts.lean`, and
  `Mtg/Engine/Proofs/LayersLayer6.lean`
- Provoke (CR 702.39, *Goblin Grappler*, *Deftblade Elite*, *Hunter Sliver*,
  *Krosan Vorine*, *Lowland Tracker*, *Swooping Talon*, *Brontotherium*,
  *Crested Craghorn*): cumulative battlefield attack triggered ability
  (CR 702.39a–b; `MechanicKeyword.provoke`, `Keyword.provoke`,
  `KeywordAbility.provokeTargetDomain`, `KeywordAbility.provokeTrigger`,
  `Game.hasProvoke`, `Game.provokeCount`, `Game.mustBlockObjectTargets`,
  `Game.optimalMustBlockAssignments`) with canonical `ToOracle` round-trip
  across all official Gatherer Provoke cards (including *Deftblade Elite*'s
  `"Prevent all combat damage that would be dealt to and dealt by this creature
  this turn."` and *Hunter Sliver*'s `"All Sliver creatures have provoke."`),
  verbatim CR 702.39a expanded text, `Max speed —` (speed-4 grant CR 702.178a;
  zone inheritance CR 702.178b / 113.6), and
  `"with"`/`"without provoke"` / `"lose"` / `"can't have provoke"` Oracle
  forms; mandatory stack-entry targeting of a creature defending player
  controls (CR 115.1d / 508.5 / 603.3d, including planeswalker attacks per
  CR 506.2 / 508.5 and Siege Battle attacks per CR 310.9b,d / 508.5), Crime
  (CR 700.13), Ward (CR 702.21a), Shroud,
  Hexproof, and LKI Protection (CR 702.16b); optional `"you may"` resolution
  installing a `.untilEndOfCombat` `GameRule.mustBlockObject` continuous effect
  (expiring at End of Combat per CR 511.2, before extra combat phases) and
  untapping the targeted creature only when accepted (honoring already-untapped
  CR 701.26b, stun counters CR 122.1d, and `cantBecomeUntapped` CR 101.2 while
  still enforcing the blocking requirement); CR 509.1c per-effect multiplicity
  preservation and fuel-bounded exact joint requirement maximization across
  competing/duplicate Provoke triggers, `mustBeBlockedIfAble`,
  `mustBeBlockedByAll`, Menace, `cantBlockAlone`, Decayed/Unleash/`can't
  block`, and blocking taxes; non-triggering for creatures put onto the
  battlefield attacking (CR 508.3a / 508.4 Myriad); mid-stack source/target changes
  (CR 113.7a / 400.7 / 506.4 / 508.8 / 608.2b / 702.26b) and *Stifle*;
  CR 603.2d attack/permanent trigger doubling; Layers 1a/3/6 (including
  *Hunter Sliver* CR 612.2 `Sliver → Goblin` text change, Morph CR 708.2a, and
  DFC CR 712.15); 3-player FFA (CR 508.5); Two-Headed Giant (CR 805.10b,d,e /
  810.7); deterministic `Game.replayEvents` replay; and scoped kernel-checked
  formal contracts in `Mtg/Engine/Proofs/RulesProvokeLayer6.lean`,
  `Mtg/Engine/Proofs/RulesProvoke.lean`,
  `Mtg/Engine/Proofs/CardAstContracts.lean`, and
  `Mtg/Engine/Proofs/LayersLayer6.lean`
- Fateseal (CR 701.29, *Mesmeric Sliver*, *Spin into Myth*): keyword action
  (CR 701.29a; `PlayerOp.fateseal`, `PlayerEvent.fatesealed`,
  `Pending.fateseal`, `OptionChoiceKind.fatesealOpponent`, `Action.fateseal`,
  `Game.beginFateseal`, `Game.beginFatesealWithOpponent`,
  `Game.finishFateseal`, `execFatesealLoopStep`) with canonical `ToOracle`
  round-trip across both official Gatherer paper Fateseal cards and
  imperative (`"Fateseal N"`, `"Fateseal X"`, `"Fateseal X, where X is ..."`),
  optional (`"You may fateseal N"`), conditional (`"you fateseal N"`), and
  multi-player (`"<who> fateseals N"`, `"Each player fateseals N"`, `"Each
  opponent fateseals N"`) forms; non-targeting resolution-time opponent
  selection (CR 115.10a, bypassing opponent Hexproof CR 702.11c and not
  committing a crime CR 700.13) auto-selecting a sole opponent and prompting
  across multiple living opponents in 3-player FFA and Two-Headed Giant while
  excluding self (CR 102.2) and teammates (CR 102.3), with each fateseal
  looking at one player's non-shared library (CR 810.5); arbitrary top/bottom
  ordering of the top `min N opponent.library.size` cards preserving untouched
  lower cards, other libraries, and CR 400.7 object identities; negative `X`
  clamping to `0` (CR 107.1b), `Fateseal 0` as a log-only no-op (no prompt or
  event, consistent with scry 0 under CR 701.22b), and empty-library
  boundaries; CR 605.1a
  mana-ability compatibility (`movesToOrFromLibrary = false`); Scry/Surveil
  separation; *Spin into Myth* self-vs-opponent tuck, fizzle (CR 608.2b), and
  3-player FFA different-opponent ruling; *Mesmeric Sliver* self-trigger,
  opponent Sliver, cumulative dual triggers, Layer-3 `Sliver → Goblin` text
  change (CR 612.2), *Dress Down* (CR 113.7a), *Stifle*, and *Panharmonicon*
  (CR 603.2d); APNAP multi-player loops (CR 101.4), CR 800.4a mid-prompt
  departures, CR 724.5 player control, `Agent.choose`, Demo CLI `fateseal`
  command and privacy rendering, deterministic `Game.replayEvents` replay, and
  scoped kernel-checked formal contracts in
  `Mtg/Engine/Proofs/RulesFateseal.lean` and
  `Mtg/Engine/Proofs/RulesDecisions.lean`
- cleanup without priority except the CR 514.3a state-based-action window
- a console demo with a heuristic opponent or multiplayer interactive play,
  including choosing the starting player (CR 103.1), `autopay` to activate
  mana abilities and pay a locked-in cost (recorded as `tap` and `pay`),
  pass-until shortcuts (`your turn`, `my turn`, `main phase`, `attack step`,
  `ignore`) recorded as individual `pass` commands (`your turn`, `my turn`,
  `main phase`, and `ignore` use `noattack` when declaring attackers; each
  shortcut only passes for the player who issued it) — other players' pass
  shortcuts do not interrupt a pending shortcut, and `ignore` is never
  interrupted — and
  `attach` to attach an Equipment when asked (e.g. Vow to Erebor)
