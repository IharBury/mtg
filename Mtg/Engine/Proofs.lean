import Mtg.Engine.Proofs.Primitives
import Mtg.Engine.Proofs.TypeLine
import Mtg.Engine.Proofs.Deck
import Mtg.Engine.Proofs.ManaCost
import Mtg.Engine.Proofs.ManaPool
import Mtg.Engine.Proofs.CardAstExprFold
import Mtg.Engine.Proofs.CardAstFold
import Mtg.Engine.Proofs.CardAstExprTransform
import Mtg.Engine.Proofs.CardAstTransform
import Mtg.Engine.Proofs.CardAstTextChange
import Mtg.Engine.Proofs.CardKeywordHelpers
import Mtg.Engine.Proofs.CardAstContracts
import Mtg.Engine.Proofs.ParserText
import Mtg.Engine.Proofs.StateIndexObjectsBase
import Mtg.Engine.Proofs.StateIndexObjectsMutate
import Mtg.Engine.Proofs.StateIndexObjectsRemove
import Mtg.Engine.Proofs.StateIndexObjectsRebuild
import Mtg.Engine.Proofs.StateIndexEventsBase
import Mtg.Engine.Proofs.StateIndexEventsRecord
import Mtg.Engine.Proofs.StateIndexEventsTruncate
import Mtg.Engine.Proofs.StateIndex
import Mtg.Engine.Proofs.ReducersReplay
import Mtg.Engine.Proofs.LayersLayer13
import Mtg.Engine.Proofs.LayersLayer4
import Mtg.Engine.Proofs.LayersEvalExprCore
import Mtg.Engine.Proofs.LayersLayer6Agreement
import Mtg.Engine.Proofs.LayersLayer6Clean
import Mtg.Engine.Proofs.RulesSimpleKeywordLayer6
import Mtg.Engine.Proofs.RulesCountedKeywordLayer6
import Mtg.Engine.Proofs.RulesTriggerCombatShared
import Mtg.Engine.Proofs.LayersLayer6
import Mtg.Engine.Proofs.LayersReplacement
import Mtg.Engine.Proofs.LayersSnapshot
import Mtg.Engine.Proofs.ManaSolverFlowBase
import Mtg.Engine.Proofs.ManaSolverFlowAugment
import Mtg.Engine.Proofs.ManaSolverFlowBuckets
import Mtg.Engine.Proofs.ManaSolverFlowDemands
import Mtg.Engine.Proofs.ManaSolverFlowSummary
import Mtg.Engine.Proofs.ManaSolverFlow
import Mtg.Engine.Proofs.ManaSolver
import Mtg.Engine.Proofs.RulesCoreBase
import Mtg.Engine.Proofs.RulesProposalRemap
import Mtg.Engine.Proofs.RulesStartAlloc
import Mtg.Engine.Proofs.RulesDecisions
import Mtg.Engine.Proofs.RulesCombat
import Mtg.Engine.Proofs.RulesAffinityLayer6
import Mtg.Engine.Proofs.RulesAffinity
import Mtg.Engine.Proofs.RulesAfflictLayer6
import Mtg.Engine.Proofs.RulesAfflict
import Mtg.Engine.Proofs.RulesBattleCryLayer6
import Mtg.Engine.Proofs.RulesBattleCry
import Mtg.Engine.Proofs.RulesBolster
import Mtg.Engine.Proofs.RulesBushidoLayer6
import Mtg.Engine.Proofs.RulesBushido
import Mtg.Engine.Proofs.RulesChangeling
import Mtg.Engine.Proofs.RulesDeathtouchLayer6
import Mtg.Engine.Proofs.RulesDeathtouch
import Mtg.Engine.Proofs.RulesDefender
import Mtg.Engine.Proofs.RulesDetain
import Mtg.Engine.Proofs.RulesDethroneLayer6
import Mtg.Engine.Proofs.RulesDethrone
import Mtg.Engine.Proofs.RulesDevoid
import Mtg.Engine.Proofs.RulesDoubleStrikeLayer6
import Mtg.Engine.Proofs.RulesDoubleStrike
import Mtg.Engine.Proofs.RulesExaltedLayer6
import Mtg.Engine.Proofs.RulesExalted
import Mtg.Engine.Proofs.RulesFear
import Mtg.Engine.Proofs.RulesFateseal
import Mtg.Engine.Proofs.RulesFlankingLayer6
import Mtg.Engine.Proofs.RulesFlanking
import Mtg.Engine.Proofs.RulesFlashLayer6
import Mtg.Engine.Proofs.RulesFlash
import Mtg.Engine.Proofs.RulesFlying
import Mtg.Engine.Proofs.RulesFreerunning
import Mtg.Engine.Proofs.RulesFrenzyLayer6
import Mtg.Engine.Proofs.RulesFrenzy
import Mtg.Engine.Proofs.RulesHarnessCore
import Mtg.Engine.Proofs.RulesHarness
import Mtg.Engine.Proofs.RulesHasteCombat
import Mtg.Engine.Proofs.RulesHaste
import Mtg.Engine.Proofs.RulesHexproofLayer6
import Mtg.Engine.Proofs.RulesHexproof
import Mtg.Engine.Proofs.RulesHorsemanship
import Mtg.Engine.Proofs.RulesIndestructibleLayer6
import Mtg.Engine.Proofs.RulesIndestructible
import Mtg.Engine.Proofs.RulesIntimidate
import Mtg.Engine.Proofs.RulesJumpStartLayer6
import Mtg.Engine.Proofs.RulesJumpStart
import Mtg.Engine.Proofs.RulesLivingMetal
import Mtg.Engine.Proofs.RulesMenace
import Mtg.Engine.Proofs.RulesPoisonousLayer6
import Mtg.Engine.Proofs.RulesPoisonous
import Mtg.Engine.Proofs.RulesProvokeLayer6
import Mtg.Engine.Proofs.RulesProvoke
import Mtg.Engine.Proofs.RulesProwessLayer6
import Mtg.Engine.Proofs.RulesProwess
import Mtg.Engine.Proofs.RulesRampageLayer6
import Mtg.Engine.Proofs.RulesRampage
import Mtg.Engine.Proofs.RulesReach
import Mtg.Engine.Proofs.RulesScavenge
import Mtg.Engine.Proofs.RulesShadow
import Mtg.Engine.Proofs.RulesShroudLayer6
import Mtg.Engine.Proofs.RulesShroud
import Mtg.Engine.Proofs.RulesSkulk
import Mtg.Engine.Proofs.RulesSplitSecondLayer6
import Mtg.Engine.Proofs.RulesSplitSecond
import Mtg.Engine.Proofs.RulesSuspectCore
import Mtg.Engine.Proofs.RulesSuspect
import Mtg.Engine.Proofs.RulesTrainingLayer6
import Mtg.Engine.Proofs.RulesTraining
import Mtg.Engine.Proofs.RulesTrampleLayer6
import Mtg.Engine.Proofs.RulesTrample
import Mtg.Engine.Proofs.RulesUmbraArmorLayer6
import Mtg.Engine.Proofs.RulesUmbraArmor
import Mtg.Engine.Proofs.RulesUndauntedLayer6
import Mtg.Engine.Proofs.RulesUndaunted
import Mtg.Engine.Proofs.RulesVigilanceLayer6
import Mtg.Engine.Proofs.RulesVigilance
import Mtg.Engine.Proofs.RulesTargetingInterp
import Mtg.Engine.Proofs.RulesCoreBatchSba
import Mtg.Engine.Proofs.RulesCoreTrampoline
import Mtg.Engine.Proofs.RulesCoreActions
import Mtg.Engine.Proofs.RulesCore
import Mtg.Engine.Proofs.DemoAgent

/-!
# Formal Proof Suites (`Mtg.Engine.Proofs`)

Umbrella module aggregating non-precompiled Tier-B kernel-checked post-condition
and invariant-preservation proof suites under `Mtg/Engine/Proofs/`.

Domain proof modules (`Mtg/Engine/Proofs/<Domain>.lean`) are added here as
contract phases land. Because `Mtg.Engine.Proofs` and its submodules belong to
non-precompiled `Mtg.Engine` (`precompileModules = false`), deep proof
elaboration emits zero C/DLL compilation work, compiles in parallel with
`Mtg.Engine.Tests`, and keeps `mtg-demo` and `oracle-roundtrip` decoupled from
proof suites.
-/
