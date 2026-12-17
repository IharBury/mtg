# Comprehensive Rules Support Index (`Mtg.Engine`)

Support-status legend and section index for `Mtg.Engine`'s rule-by-rule audit of the *Magic: The Gathering* Comprehensive Rules **effective 6 November 2026** (`MagicCompRules 20261106.txt`, pinned in [`Rules.effectiveDate`](../Mtg/Engine/Rules.lean)). Rule-by-rule support statuses, implementation notes, known gaps, formal-proof scope, and Lean module/declaration cross-references live in the section documents linked under [`docs/comprehensive-rules/`](./comprehensive-rules/).

See [`architecture.md`](./architecture.md) for the high-level system overview (including [non-goals](./architecture.md#non-goals-unmodeled-cr-subsystems)), [`card-and-ability-model.md`](./card-and-ability-model.md) for the `Mtg.Engine.Card` AST, [`oracle-parser.md`](./oracle-parser.md) for the five-stage compositional Oracle parser, [`event-architecture.md`](./event-architecture.md) for the event journal and turn/SBA pipelines, [`game-evaluation.md`](./game-evaluation.md) for runtime evaluation and CR 613 layers, and [`function-contracts.md`](./function-contracts.md) for formal pre-conditions and proof suites.

---

## Support Status Legend

| Status | Meaning |
| :--- | :--- |
| **Formally proved** | Full rule semantics (every subrule and clause) are modeled and enforced at runtime, with kernel-checked Lean 4 formal proofs under `Mtg/Engine/Proofs/` covering the full support (zero `sorry`, `axiom`, or `admit`). Rules whose formal proofs are scoped to a subset of subrules or omit unmodeled clauses/variants remain **Supported** or **Partial** with the proof scope noted inline. |
| **Supported** | Core rule semantics (and applicable subrules) are modeled and enforced at runtime. Minor edge nuances or scoped formal proof boundaries, if any, are noted inline. |
| **Partial** | Meaningful portions of the rule or a subset of its subrules are modeled and executed, while specific subrules, edge cases, or related mechanics remain unmodeled. |
| **AST / Reserved** | Data structures, enum constructors, parser hooks, or algebraic event/SBA/special-action slots exist in `Mtg/Engine/Card/` or `Mtg/Engine/Game/`, without runtime gameplay enforcement. |
| **Not supported** | Neither modeled in the AST/parser nor enforced at runtime. |
| **N/A** | Physical tabletop logistics, tournament organization/policies (MTR), cosmetic print elements, or introductory cross-reference sections outside digital rules-engine scope. |

---

## Detailed Section Documents

Each section document below is the single source of truth for its rules' support status, implementation notes, known gaps, formal-proof scope, and code cross-references:

| Major Section | CR Range | Detailed Rule-by-Rule Document |
| :--- | :--- | :--- |
| **1. Game Concepts** | CR 100–123 | [`section-1-game-concepts.md`](./comprehensive-rules/section-1-game-concepts.md) |
| **2. Parts of a Card** | CR 200–213 | [`section-2-parts-of-a-card.md`](./comprehensive-rules/section-2-parts-of-a-card.md) |
| **3. Card Types** | CR 300–315 | [`section-3-card-types.md`](./comprehensive-rules/section-3-card-types.md) |
| **4. Zones** | CR 400–408 | [`section-4-zones.md`](./comprehensive-rules/section-4-zones.md) |
| **5. Turn Structure** | CR 500–514 | [`section-5-turn-structure.md`](./comprehensive-rules/section-5-turn-structure.md) |
| **6. Spells, Abilities, and Effects** | CR 600–616 | [`section-6-spells-abilities-effects.md`](./comprehensive-rules/section-6-spells-abilities-effects.md) |
| **7. Additional Rules** *(non-keyword)* | CR 700, 703–734 | [`section-7-additional-rules.md`](./comprehensive-rules/section-7-additional-rules.md) |
| **701. Keyword Actions** | CR 701.1–701.72 | [`section-701-keyword-actions.md`](./comprehensive-rules/section-701-keyword-actions.md) |
| **702. Keyword Abilities** | CR 702.1–702.196 | [`section-702-keyword-abilities.md`](./comprehensive-rules/section-702-keyword-abilities.md) |
| **8. Multiplayer Rules** | CR 800–811 | [`section-8-multiplayer-rules.md`](./comprehensive-rules/section-8-multiplayer-rules.md) |
| **9. Casual Variants** | CR 900–905 | [`section-9-casual-variants.md`](./comprehensive-rules/section-9-casual-variants.md) |
