import Mtg.Engine.Card.AstFold
import Mtg.Engine.Card.AstTransform

/-!
# Total Card-AST Fold & Transform Barrel (`AstTraverse`)

Thin re-export barrel combining parallel `Mtg.Engine.Card.AstFold` (`AstFold` +
`fold*`) and `Mtg.Engine.Card.AstTransform` (`AstTransform` + `map*`). Modules
that only fold (`Effect`, `CardDef`) import `AstFold` directly so `CardDef` and
`Mtg.Engine.GameCore` do not wait on `AstTransform`.
-/
