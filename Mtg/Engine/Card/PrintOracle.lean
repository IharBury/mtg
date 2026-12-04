import Mtg.Engine.Card.PrintOracle.Instruction
import Mtg.Engine.Card.PrintOracle.Abilities

/-!
# Unified Canonical `ToOracle` Printer (`Token`, `Instruction`, `Effect`, Abilities)

Thin tie-in and public `ToOracle` / `ToString` entry points over the decomposed
`Mtg.Engine.CardPrint` modules (`PrintOracle.Helpers`, `PrintOracle.RuleHelpers`,
`PrintOracle.Instruction`, and `PrintOracle.Abilities`), compiled at `-O0` off
`Mtg.Engine.CardModel`'s `-O1` critical path.
-/

namespace Mtg.Engine

private partial def mkPrintHooks (_ : Unit := ()) : PrintOracle.PrintOracleHooks := {
  printInstructionWith := fun ctx tgts i an0 => PrintOracle.printInstructionWithCore (mkPrintHooks ()) ctx tgts i an0
  printEffect := fun ctx e => PrintOracle.printEffectCore (mkPrintHooks ()) ctx e
  printTriggeredAbility := fun ab => PrintOracle.printTriggeredAbilityCore (mkPrintHooks ()) ab
  printActivatedAbility := fun ctx ab => PrintOracle.printActivatedAbilityCore (mkPrintHooks ()) ctx ab
  printStaticAbility := fun ctx ab => PrintOracle.printStaticAbilityCore (mkPrintHooks ()) ctx ab
  printCopyModPhrase? := fun cm => PrintOracle.printCopyModPhraseCore? (mkPrintHooks ()) cm
  printTokenNoun := fun t => PrintOracle.printTokenNounCore (mkPrintHooks ()) t
  printTokenPluralNoun := fun t => PrintOracle.printTokenPluralNounCore (mkPrintHooks ()) t
  printTokenCreatePhrase := fun t n tapped => PrintOracle.printTokenCreatePhraseCore (mkPrintHooks ()) t n tapped
  printReplSpec := fun ctx tgts spec an0 isStatic => PrintOracle.printReplSpecCore (mkPrintHooks ()) ctx tgts spec an0 isStatic
  renderStaticReplacement := fun ctx cond? spec tgts an0 => PrintOracle.renderStaticReplacementCore (mkPrintHooks ()) ctx cond? spec tgts an0
}

private def printGrantedAbilityQuote? (ga : GrantedAbility) : Option String :=
  PrintOracle.printGrantedAbilityQuoteCore? (mkPrintHooks ()) ga

private def printCopyModPhrase? (cm : CopyModification) : Option String :=
  PrintOracle.printCopyModPhraseCore? (mkPrintHooks ()) cm

private def printCustomTokenNoun (s : CustomTokenSpec) : String :=
  PrintOracle.printCustomTokenNounCore (mkPrintHooks ()) s

private def printTokenNoun (t : TokenSpec) : String :=
  PrintOracle.printTokenNounCore (mkPrintHooks ()) t

private def printTokenPluralNoun (t : TokenSpec) : String :=
  PrintOracle.printTokenPluralNounCore (mkPrintHooks ()) t

private def printTokenCreatePhrase (t : TokenSpec) (n : Nat) (tapped := false) : String :=
  PrintOracle.printTokenCreatePhraseCore (mkPrintHooks ()) t n tapped

def printInstructionWith (ctx : PrintCtx) (targets : TargetSpec) (i : Instruction)
    (anaphor0 : Array Nat := #[]) : String :=
  PrintOracle.printInstructionWithCore (mkPrintHooks ()) ctx targets i anaphor0

def printEffect (ctx : PrintCtx) (e : Effect) : String :=
  PrintOracle.printEffectCore (mkPrintHooks ()) ctx e

def printTriggeredAbility (ab : TriggeredAbility) : String :=
  PrintOracle.printTriggeredAbilityCore (mkPrintHooks ()) ab

def printActivatedAbility (ctx : PrintCtx) (ab : ActivatedAbility) : String :=
  PrintOracle.printActivatedAbilityCore (mkPrintHooks ()) ctx ab

def printStaticAbility (ctx : PrintCtx) (ab : StaticAbility) : String :=
  PrintOracle.printStaticAbilityCore (mkPrintHooks ()) ctx ab

/-! ### 6. Public Namespace Entry Points & `ToOracle` / `ToString` Instances -/

namespace GrantedAbility

/-- Quoted rules-text suffix printed inside `CustomTokenSpec.oracleNoun` when
Oracle text writes `with "..."` inline on the token description. -/
def oracleQuote? (ga : GrantedAbility) : Option String :=
  printGrantedAbilityQuote? ga

end GrantedAbility

namespace CopyModification

/-- Render one `CopyModification` as an Oracle exception phrase (CR 707.9). -/
def toOraclePhrase? (cm : CopyModification) : Option String :=
  printCopyModPhrase? cm

end CopyModification

namespace TokenSpec

/-- Oracle singular noun phrase for a custom token (CR 111.3 / 111.11). -/
def customOracleNoun (s : CustomTokenSpec) : String :=
  printCustomTokenNoun s

/-- Oracle singular noun phrase for `t` (CR 111.3 / 111.10 / 111.11 / 707.9). -/
def oracleNoun (t : TokenSpec) : String :=
  printTokenNoun t

instance : ToOracle TokenSpec where
  toOracle ctx t :=
    let s := if ctx.plural then printTokenPluralNoun t else printTokenNoun t
    if ctx.capitalize then capitalizeAscii s else s

/-- Plural Oracle noun: the singular form with `token` → `tokens`. -/
def pluralNoun (t : TokenSpec) : String :=
  printTokenPluralNoun t

/-- Noun phrase for `n` created tokens (`a Treasure token`, `two 2/2 green
Wolf creature tokens`). -/
def createdTokensPhrase (t : TokenSpec) (n : Nat) (tapped := false) : String :=
  let tappedS := if tapped then "tapped " else ""
  if n == 1 then s!"a {tappedS}{printTokenNoun t}"
  else s!"{englishNumber n} {tappedS}{printTokenPluralNoun t}"

/-- Oracle "create …" clause for `n` tokens of this spec. -/
def createPhrase (t : TokenSpec) (n : Nat) (tapped := false) : String :=
  printTokenCreatePhrase t n tapped

end TokenSpec

namespace Instruction

/-- Canonical Oracle rendering of an `Instruction` with targeting context `targets`. -/
def toOracleWith (ctx : PrintCtx) (targets : TargetSpec) (i : Instruction)
    (anaphor0 : Array Nat := #[]) : String :=
  printInstructionWith ctx targets i anaphor0

/-- Canonical Oracle rendering of an `Instruction` with an optional single-target noun. -/
def toOracle (ctx : PrintCtx) (noun : String := "") (i : Instruction) : String :=
  if noun.isEmpty then printInstructionWith ctx .none i
  else
    let s := printInstructionWith ctx .none i
    s.replace "target permanent" noun

instance : ToOracle Instruction where
  toOracle ctx i := printInstructionWith ctx .none i

end Instruction

namespace Effect

/-- Canonical Oracle rendering of an `Effect` (computed purely from `targets` and `body`). -/
def toOracle (ctx : PrintCtx) (e : Effect) : String :=
  printEffect ctx e

/-- Canonical Oracle-style text for this effect. -/
def toNotation (e : Effect) : String :=
  printEffect {} e

instance : ToOracle Effect where
  toOracle := toOracle

instance : ToString Effect where
  toString := toNotation

end Effect

namespace ActivatedAbility

/-- Canonical Oracle rendering of an `ActivatedAbility` (CR 602.1 / 605 / 606 / 702.6,29,122,142,177,184,193). -/
def toOracle (ctx : PrintCtx) (ab : ActivatedAbility) : String :=
  printActivatedAbility ctx ab

def toNotation (ab : ActivatedAbility) : String :=
  printActivatedAbility {} ab

instance : ToOracle ActivatedAbility where
  toOracle := toOracle

instance : ToString ActivatedAbility where
  toString := toNotation

end ActivatedAbility

namespace TriggeredAbility

/-- Effect clause rendered compositionally through the unified `Instruction` / `Effect` printer. -/
def resolutionPhrase (t : Effect) : String :=
  printEffect { capitalize := false } t

/-- Sentence whose printed "When/Whenever …" lead-in differs from the generic
`eventPrefix` but whose effect clause is the shared `resolutionPhrase`. -/
def leadInSentence (ab : TriggeredAbility) (lead : String) : String :=
  s!"{lead}, {resolutionPhrase ab.effect}."

def toNotation (ab : TriggeredAbility) : String :=
  printTriggeredAbility ab

instance : ToString TriggeredAbility where
  toString := toNotation

instance : ToOracle TriggeredAbility where
  toOracle _ ab := toNotation ab

end TriggeredAbility

namespace StaticAbility

def toOracle (ctx : PrintCtx) (ab : StaticAbility) : String :=
  printStaticAbility ctx ab

def toNotation (ab : StaticAbility) : String :=
  printStaticAbility {} ab

instance : ToOracle StaticAbility where
  toOracle := toOracle

instance : ToString StaticAbility where
  toString := toNotation

end StaticAbility

end Mtg.Engine
