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
(40-card limited), built-in 60-card Standard constructed decks, or deck list
files, and either runs a heuristic demonstration or lets you play
interactively. Repeat `--name NAME` and `--deck COLOR`, `--deck ID`, or
`--deck FILE` once per player (paired in order). COLOR is white, blue, black,
red, or green (also W, U, B, R, G). ID is a built-in Standard deck ID
(`azorius-momo`, `4c-control`, `azorius-momo-vs-4c-control`, or
`4c-control-vs-azorius-momo`, each with a 60-card mainboard and 15-card
sideboard). FILE is a text deck list of supported catalog card
names (optional `N` or `Nx` counts; `#` comments; `Sideboard` ignored).
Default is Chandra (red) and Nissa (green). A game needs at least two players:

`Azorius Momo` vs. `4c Control` games (using any pairing of `azorius-momo` /
`azorius-momo-vs-4c-control` against `4c-control` / `4c-control-vs-azorius-momo`,
or identical deck list files) automatically use dedicated matchup-specific
playing strategies for agent-controlled players (`--auto` and the opponent seat
in `--interactive`); all other decks, mirrors, and multiplayer tables use the
default card-agnostic heuristic agent.

```sh
lake exe mtg-demo
lake exe mtg-demo -- --name Elspeth --deck white --name Jace --deck blue
lake exe mtg-demo -- --constructed --name Momo --deck azorius-momo --name Control --deck 4c-control
lake exe mtg-demo -- --constructed --name Momo --deck azorius-momo-vs-4c-control --name Control --deck 4c-control-vs-azorius-momo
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

## Browser Demo (Client-Side WebAssembly)

The [`web/`](./web/) directory provides a fully client-side browser version of
`Mtg.Demo`. It compiles the Lean 4 `Mtg.Engine`, compositional Oracle parser
(`Mtg.Engine.OracleParser`), heuristic/matchup agent (`Mtg.Engine.Agent`,
`Mtg.Demo.MatchupStrategy`), and pure-Lean session bridge (`Mtg.Demo.Web` /
`Mtg.Demo.WebJson`) directly to single-threaded WebAssembly (`wasm32-emscripten`)
running inside a dedicated browser Web Worker—with no backend server and no
`SharedArrayBuffer` / COOP / COEP headers required.

To keep browser startup fast without linking the set-catalog modules into
WebAssembly, `scripts/export-web-data.lean` exports the built-in decks, official
`examples/` replay scripts, and canonical Oracle card text from
`supportedCatalogCards` into `web/data/`. Selected decks are parsed on demand in
WebAssembly via `parseOracleCard`.

### Prerequisites & Build

In addition to `elan`/`lake`, building the WebAssembly bundle requires the
[Emscripten SDK](https://emscripten.org/) (`emcc`, `em++`, `emar`), `python3`,
and `git`:

```sh
bash scripts/build-web-demo.sh --export-data
```

Pass `--release` to optimize the WebAssembly binary for size (`-Os`), or
`--wasm-only` to rebuild only `web/wasm/mtg-demo.{js,wasm}` when `web/data/` is
already exported. Once built, serve `web/` with any static HTTP server:

```sh
python3 -m http.server --directory web 8080
```

The browser UI supports interactive play vs. AI (`--interactive`), hotseat /
multiplayer control (`--multiplayer`), AI vs. AI watch mode (`--auto`) with
play/pause/step/speed controls, player-view redaction (`--visible`), Limited and
Constructed deck validation (`--constructed`), manual randomness (`--norandom`),
custom seeds and CR 103.1 deciders (`--seed`, `--decides`), custom deck lists
from `supportedCatalogCards`, official `examples/` replay and `--check`
verification, session script export/import, undo, an interactive `mtg>` console,
and a live Oracle Parser Lab.

## Project layout

| Path | Purpose |
| --- | --- |
| `docs/` | Architecture documentation covering the system overview, card/ability AST, compositional Oracle parser, event-sourcing model, runtime evaluation, formal function contracts & proof suites, and a rule-by-rule Comprehensive Rules support matrix (`docs/comprehensive-rules.md`, `docs/comprehensive-rules/`). |
| `lakefile.toml` | Lake package (`Mtg.Engine` top-level library; precompiled `dynlib`s `Mtg.Engine.OracleData`, `Mtg.Engine.CardBase`, `Mtg.Engine.CardModel`, `Mtg.Engine.CardPrint`, `Mtg.Engine.OracleParserCore`, `Mtg.Engine.OracleParser`, `Mtg.Engine.GameData`, `Mtg.Engine.GameCore`, `Mtg.Engine.GameReplay`, `Mtg.Engine.ManaFlow`, `Mtg.Engine.Game`, `Mtg.Engine.Agent`, and `MtgDemoCore`; leaf `plugin`s `Mtg.Engine.Catalog` and precompiled `Mtg.Engine.Fixture`; non-precompiled `Mtg.Engine.CardRepr`, `MtgDemoWeb`, and `MtgDemo`; and the `mtg-demo` and `oracle-roundtrip` executables). |
| `lean-toolchain` | Pinned Lean toolchain version. |
| `Mtg/Engine.lean`, `Mtg/Engine/` | The `Mtg.Engine` library. |
| `Mtg/Engine/Card/`, `Mtg/Engine/Card/Parser/` | Unified CR-aligned card, ability, expression, cost, keyword, and instruction ASTs, canonical `ToOracle` printer, and the 5-stage compositional Oracle parser. |
| `Mtg/Engine/Catalog/` | Oracle cards used by the demo decks (engine remains card-agnostic). Follows official Gatherer Oracle text; when Scryfall does not match Gatherer, Gatherer is authoritative. |
| `Mtg/Engine/Proofs.lean`, `Mtg/Engine/Proofs/` | Non-precompiled Tier-B kernel-checked formal proof suites covering primitives, subtypes, decks, mana, Card AST traversals, parser scanning, `StateIndex`, reducers/replay, CR 613 layers, replacement loops, `ManaSolver`, rules pipelines/trampoline, and Agent/Demo contracts. |
| `Mtg/Engine/Tests/` | Compile-time engine smoke tests, card-model guards, test builders, and regression suites. |
| `Mtg/Demo.lean`, `Mtg/Demo/` | Console demonstration, text rendering, Welcome Deck and built-in Standard deck lists, deck-specific matchup strategies (`MatchupStrategy.lean`), deck-list file parsing, and the pure-Lean WebAssembly session bridge (`Web.lean`, `WebJson.lean`, `WebTests.lean`). |
| `web/`, `scripts/build-web-demo.sh` | Client-side WebAssembly browser demo (`web/index.html`, `web/styles.css`, `web/app.js`, `web/worker.js`, `web/mana.js`, `web/wasm/bridge.c`), standalone WASM build pipeline (`scripts/build-web-demo.sh`, `scripts/extract-lean-spec-helpers.py`), and JSON catalog/deck/replay exporter (`scripts/export-web-data.lean`). |
| `Mtg/OracleRoundtrip.lean` | `lake exe oracle-roundtrip`: verifies full-catalog invariants, FRA/SOS/SOC prepare-face completeness, spot-check `Mtg.Demo.supportedCard?` lookups and `Mtg.Demo.parseDeckList` `hobbitRed` round-trip, catalog-to-ruling coverage, and 100% structural `BEq CardDef` round-trip (`renderFullOracle` → `parseOracleCard`) across all cards in `supportedCatalogCards`, `NamedConjuredCard.all`, `NamedCopyCard.all`, and `NamedMeldCard.all`. |

## Architecture documentation

- [`docs/architecture.md`](docs/architecture.md) — system overview, Comprehensive Rules (6 November 2026) mapping, Lake plugin hierarchy, Lean 4 build invariants, verification gates, and non-goals
- [`docs/card-and-ability-model.md`](docs/card-and-ability-model.md) — layered `Mtg.Engine.Card` AST (interned `CardSubtype`, `Primitives`, `deriving HasTextChange`, `Expr`, total `ExprFold`/`AstFold` traversals, `Targeting`, `Cost`, `ManaSpec`, `TokenSpec`, `Instruction`, CR 113.3 abilities, `KeywordAbility`, and `CardDef`)
- [`docs/oracle-parser.md`](docs/oracle-parser.md) — five-stage compositional Oracle parser (`Mtg/Engine/Card/Parser/*`), recursive quoted-ability parsing, discourse/anaphora binding, canonical `ToOracle` rendering, and full-catalog round-trip verification
- [`docs/event-architecture.md`](docs/event-architecture.md) — CR-aligned event-sourcing architecture (`RulesEvent` vs. `EngineChange`, `EventCause`, `EventObject` LKI snapshots, simultaneous batches & deterministic replay, CR 614–616 replacement/prevention loops, CR 603.10 look-back, CR 703.4/704.3 turn/TBA/SBA pipelines, CR 734.1 proposal checkpoints, and authoritative state ownership)
- [`docs/game-evaluation.md`](docs/game-evaluation.md) — runtime evaluation in `Mtg.Engine.Game` (`EvalExpr` & LKI, CR 613 layers, targeting legality, resumable `Instruction` interpreter & `stepEnv`, two-pass trigger matching, and mana/cost/replacement/Demo/Agent integration)
- [`docs/function-contracts.md`](docs/function-contracts.md) — explicit proof-carrying `Prop` pre-conditions, extrinsic kernel-checked `theorem` post-conditions, two-tier non-precompiled `Mtg.Engine.Proofs` topology, totality (`partial def`) & panic-hygiene boundaries, domain-by-domain contract map, and static soundness guardrails
- [`docs/comprehensive-rules.md`](docs/comprehensive-rules.md) — support-status legend and section index for the rule-by-rule Comprehensive Rules (6 November 2026) support matrix under [`docs/comprehensive-rules/`](docs/comprehensive-rules/) (Sections 1–9, including every CR 701 keyword action and CR 702 keyword ability)

## Current coverage

- **Comprehensive Rules**: Rule-by-rule engine support status, known gaps,
  formal-proof status, and code cross-references across Sections 1–9 are
  maintained exclusively in
  [`docs/comprehensive-rules.md`](docs/comprehensive-rules.md) and its section
  documents under [`docs/comprehensive-rules/`](docs/comprehensive-rules/).
- **Card catalog & Gatherer Oracle rulings**: All modeled sets are aggregated
  in [`supportedCatalogCards`](Mtg/Engine/Catalog/Supported.lean) (summarized
  in [`docs/architecture.md`](docs/architecture.md#core-design-principles)),
  alongside named tokens, conjured cards, copy cards, and meld cards in
  [`NamedCards.lean`](Mtg/Engine/Card/NamedCards.lean). Every card in
  `supportedCatalogCards` (plus `NamedConjuredCard.all`, `NamedCopyCard.all`,
  and `NamedMeldCard.all`) is parsed from official Gatherer Oracle text and
  verified for structural `BEq CardDef` round-trip by
  `lake exe oracle-roundtrip`. Official Gatherer Oracle rulings recorded in
  [`OracleData.lean`](Mtg/Engine/OracleData.lean) are tested via
  [`Mtg/Engine/OracleRulings.lean`](Mtg/Engine/OracleRulings.lean), and
  [`checkSetRulingsCoverage`](Mtg/OracleRoundtrip.lean) verifies that recorded
  set rulings land in their corresponding set catalogs and (for standard sets
  outside MSH/FRA/FRC, with EB2 having no published Gatherer rulings) match
  expected ruled-card and association counts, leaving the core slice and Hobbit
  sets outside that check.
- **Console demo & scripted replays**: Two-player and multiplayer heuristic or
  interactive play via `lake exe mtg-demo` (see [Demo](#demo)), checked
  against scripted sessions under `examples/`.
