import Mtg.Engine.Tests.Builders
import Mtg.Engine.Catalog.Hobbit
import Mtg.Engine.Catalog.MarvelSuperHeroes
import Mtg.Engine.Catalog.RealityFracture
import Mtg.Engine.Catalog.RealityFractureCommander
import Mtg.Engine.Catalog.StarTrek
import Mtg.Engine.Catalog.StarTrekCommander

/-!
# Oracle parser checks (Part C)

`#guard` semantic AST checks on catalog cards parsed via `parseOracleCard`.
-/

namespace Mtg.Engine.Tests

open Mtg.Engine
open OracleNorm

-- Semantic AST checks on tricky Stage 4/5 bindings:
-- 1. `Thranduil's Decree` folds `ifPermanentMayCastFree := true` onto `StackOp.counterStack`.
#guard match Catalog.thranduilsDecree.spellEffect with
  | some e => e.body == .stack (.counterStack (.target 0) true true)
  | none => false
-- 2. `Smaug, Wicked Worm` folds `manaSpent? := some .fromTreasure` onto `TriggerPattern.castSpell`.
#guard Catalog.smaugWickedWorm.triggeredAbilities.any fun ab =>
  match ab.pattern with
  | .castSpell _ _ _ (some .fromTreasure) _ _ _ => ab.interveningIf?.isNone
  | _ => false
-- 3. `Tom, Bert, and William` binds `cost.bindVar?` when effect references `ObjectExpr.costPaidObjects`.
#guard Catalog.tomBertAndWilliam.activatedAbilities.any fun ab =>
  ab.cost.bindVar?.isSome
-- 4. `Storm, Windrider` resolves `"those creatures"` to `.filter (.targetsOf .triggerSubject) (.hasType .creature)`.
#guard Catalog.stormWindrider.triggeredAbilities.any fun ab =>
  match ab.effect.body with
  | .installEffect (.applyContinuous .untilEndOfTurn (.filter (.targetsOf .triggerSubject) (.hasType .creature)) _) => true
  | _ => false
-- 5. `Uncover the Moon-Letters` uses `ValueExpr.manaSpent .triggerSubject` (not `.eventAmount`).
#guard Catalog.uncoverTheMoonLetters.triggeredAbilities.any fun ab =>
  match ab.effect.body with
  | .optional .you none (.seq #[.player (.drawCards .you (.manaSpent .triggerSubject)), _]) .noop _ => true
  | _ => false
-- 6. `Killmonger, Scourge of Wakanda` uses standard `.thisEnters` reflexive marker (not Bolg's `.sacrifice`).
#guard Catalog.killmongerScourgeOfWakanda.triggeredAbilities.any fun ab =>
  match ab.effect.body with
  | .optional .you (some _) (.queueReflexiveTrigger refl) .noop _ => refl.pattern == .thisEnters
  | _ => false
-- 7. `Bolg of the North` preserves `.sacrifice` reflexive trigger with `cost.bindVar?`.
#guard Catalog.bolgOfTheNorth.triggeredAbilities.any fun ab =>
  match ab.effect.body with
  | .optional .you (some cost) (.queueReflexiveTrigger refl) .noop _ =>
    cost.bindVar?.isSome && match refl.pattern with | .sacrifice .. => true | _ => false
  | _ => false
-- 8. `The Eagles Are Coming!` encodes kicked target override via `altDomainIf?`.
#guard match Catalog.theEaglesAreComing.spellEffect with
  | some e =>
    match e.targets.slots[0]?.bind (·.altDomainIf?) with
    | some (Condition.castPred (.wasKicked .this), _) => true
    | _ => false
  | none => false
-- 9. `Moonstone, Harsh Mistress` preserves optional exile + play-until-end-of-next-turn binding.
#guard Catalog.moonstoneHarshMistress.triggeredAbilities.any fun ab =>
  match ab.effect.body with
  | .optional .you none (.bind _ (.moveZone .triggerSubject .exile .exile _) (.stack (.mayCastOrPlay (.stepObjects _) _))) .noop _ => true
  | _ => false
-- 10. `The Serpent Society` produces `forEach (.eachPlayer .opponent)` nontoken creature sacrifice.
#guard Catalog.theSerpentSociety.triggeredAbilities.any fun ab =>
  match ab.effect.body with
  | .forEach (.eachPlayer .opponent) _ (.moveZone _ .graveyard .sacrifice _) => true
  | _ => false

-- Phase 9: Zero-alloc `TextScan` (`LowerSlice` UTF-8 & quote-aware scanning),
-- unified `parseConditionWith`, `ManaGrammar` `ManaSpendRestriction.parseOracle?`,
-- `peelTrailingDuration`, and compositional `PrintOracle` round-trip checks.
#guard
  let sl := Parser.LowerSlice.of "Éowyn — \"If a, b\" and Target Creature gets −2/−2"
  sl.dropPrefixLow? "Éowyn — " == some "\"If a, b\" and Target Creature gets −2/−2" &&
  sl.dropSuffixLow? " gets −2/−2" == some "Éowyn — \"If a, b\" and Target Creature" &&
  sl.splitFirstLow? " and " true == some ("Éowyn — \"If a, b\"", "Target Creature gets −2/−2") &&
  sl.splitFirstLow? ", " true == none &&
  sl.splitFirstLow? ", " false == some ("Éowyn — \"If a", "b\" and Target Creature gets −2/−2")
#guard Parser.splitTopLevelList "flying, \"When this enters, draw, then discard\", and haste" ==
  #["flying", "\"When this enters, draw, then discard\"", "haste"]
#guard Parser.stripReminderText "Flying (This creature can't be blocked.) and haste" == "Flying and haste"
#guard Parser.parseChapterHeader "I, II — Draw a card." == some ("I, II", "Draw a card.")
#guard Parser.parseChapterHeader "NotRoman — Draw a card." == none
#guard Parser.parsePTBonus? "+3/−2" == some (3, -2)
#guard Parser.peelTrailingDuration "target creature gets +2/+2 until end of turn" ==
  ("target creature gets +2/+2", some .untilEndOfTurn)
#guard Parser.peelTrailingDuration "it gains flying until your next turn" ==
  ("it gains flying", some (.untilNextTurnOf .you))
#guard Parser.parseConditionWith { mode := .general } "you control a Plains" ==
  Parser.parseCondition "you control a Plains"
#guard (Parser.parseConditionWith { mode := .static } "its power is 3 or less").isSome
#guard Parser.parseStaticCondition? "it targets a creature that was dealt damage this turn" ==
  some (StaticAbility.condTargetsCreature (.history .wasDealtDamageThisTurn))
#guard Parser.parseConditionWith { mode := .instr } "this is the first time this ability has resolved this turn" ==
  some (.turnHistory (.nthResolutionThisTurn 1))
#guard (ManaSpendRestriction.parseOracle? "Spend this mana only to cast creature spells.").isSome
#guard [
  Catalog.bolgOfTheNorth,
  Catalog.doomReignsSupreme,
  Catalog.theMasterOfLakeTown,
  Catalog.klawSonicSubjugator,
  Catalog.cloakAndDaggerEntwined,
  Catalog.belladonnaTook,
  Catalog.namorTheSubMariner,
  Catalog.msMarvelKamalaKhan
].all fun c =>
  match parseOracleCard (renderFullOracle c) with
  | .ok c2 => c == c2
  | .error _ => false

/-! ### Phase 10: `parseTypeLine`, `DiscourseBind` Total Traversals, & Canonical Round-Trips -/

-- `parseTypeLine` rejects unknown subtypes and canonicalizes known subtypes into `Array CardSubtype`.
#guard (parseTypeLine "Creature — Flibbertigibbet").toOption.isNone
#guard (parseTypeLine "Creature — ELF warrior").toOption == some (#[], #[.creature], #[.elf, .warrior])

-- Total `AstFold`/`AstTransform` in `DiscourseBind`: `instrMentionsVar`, `substInstrX`, and
-- `normalizeBoundVars` reach nested `CreateOp`, `MoveMods`, `PermanentOp`, `InstallEffectOp`, and `ForEach`.
#guard Parser.instrMentionsVar ⟨7⟩
  (.create (.tokens .you (.const 1) .elf { attackingPlayer? := some (.stepPlayers ⟨7⟩) }))
#guard Parser.instrMentionsVar ⟨7⟩
  (.permanent (.attach (.stepObjects ⟨7⟩) .this))
#guard Parser.instrMentionsVar ⟨7⟩
  (.moveZone .this (.battlefield .controller) .put { enterCounters := #[(.plusOnePlusOne, .stepMetric .movedCount ⟨7⟩)] })
#guard Parser.substInstrX (.const 4)
  (.create (.tokens .you .chosenX .elf {})) ==
  .create (.tokens .you (.const 4) .elf {})
#guard Parser.substInstrX (.const 3)
  (.moveZone .this (.battlefield .controller) .put { enterCounters := #[(.plusOnePlusOne, .chosenX)] }) ==
  .moveZone .this (.battlefield .controller) .put { enterCounters := #[(.plusOnePlusOne, .const 3)] }

-- `normalizeBoundVars` preserves independent lexical `VarId` scopes inside granted `ActivatedAbility`
-- (`Q, Stacking the Deck` pattern) while normalizing outer `bind` variables sequentially from `0`.
#guard
  let innerGranted : ActivatedAbility := {
    cost := CostSpec.tapOnly
    effect := {
      body := .bind ⟨9⟩ (Instruction.drawFixed 1)
        (Instruction.ifThen (.stepSucceeded ⟨9⟩) (Instruction.gainLifeFixed 1))
    }
  }
  let outer : Instruction :=
    .bind ⟨5⟩ (Instruction.drawFixed 1)
      (.installEffect (.applyContinuous .untilEndOfTurn (.stepObjects ⟨5⟩)
        (.grantActivated #[innerGranted])))
  let expectedInner : ActivatedAbility := {
    cost := CostSpec.tapOnly
    effect := {
      body := .bind ⟨0⟩ (Instruction.drawFixed 1)
        (Instruction.ifThen (.stepSucceeded ⟨0⟩) (Instruction.gainLifeFixed 1))
    }
  }
  Parser.normalizeBoundVars outer ==
    .bind ⟨0⟩ (Instruction.drawFixed 1)
      (.installEffect (.applyContinuous .untilEndOfTurn (.stepObjects ⟨0⟩)
        (.grantActivated #[expectedInner])))

-- Canonicalized `ManaProductionSpec` (without `chooseColorPrefix`/`filterPairFormat`) and
-- `CustomTokenSpec` (without `useCardNameShorthand`) round-trip structurally.
#guard [
  "Filter Test\nLand\n{W/B}, {T}: Add {W}{W}, {W}{B}, or {B}{B}.",
  "Color Count Land\nLand\n{T}: Choose a color. Add one mana of that color for each Elf you control.",
  "Lotus Maker\n{2}\nSorcery\nCreate a Lotus token.",
  "Cookie Maker\n{2}\nSorcery\nCreate a Gingerbrute token."
].all fun raw =>
  match parseOracleCard raw with
  | .ok c =>
    match parseOracleCard (renderFullOracle c) with
    | .ok c2 => c == c2
    | .error _ => false
  | .error _ => false

/-! ### Phase 11: `normalizeBoundVars` Outer-Scope Mapping & Parser `ExprFold`/`ExprTransform` -/

-- `normalizeBoundVars` maps outer-scope fields (`cost`, `condition?`, `costReductions`, `tag?`,
-- `pattern`, `interveningIf?`, `effect.targets`) under `trEnv` on nested `ActivatedAbility`,
-- `TriggeredAbility`, and `.queueReflexiveTrigger`; granted abilities reset inner `effect.body`
-- depth to `0`, whereas `.queueReflexiveTrigger` preserves the enclosing `depth` and `env`
-- so outer bound `VarId`s stay α-renamed and unshadowed inside the reflexive body.
#guard
  let innerBody : Instruction :=
    .bind ⟨9⟩ (Instruction.drawFixed 1)
      (Instruction.ifThen (.stepSucceeded ⟨9⟩) (Instruction.gainLifeFixed 1))
  let expectedInnerBody : Instruction :=
    .bind ⟨0⟩ (Instruction.drawFixed 1)
      (Instruction.ifThen (.stepSucceeded ⟨0⟩) (Instruction.gainLifeFixed 1))
  let expectedReflBody : Instruction :=
    .bind ⟨1⟩ (Instruction.drawFixed 1)
      (Instruction.ifThen (.stepSucceeded ⟨1⟩) (Instruction.gainLifeFixed 1))
  let actAb : ActivatedAbility := {
    cost := CostSpec.ofItem (.payLife (.stepMetric .movedCount ⟨5⟩))
    condition? := some (.stepSucceeded ⟨5⟩)
    costReductions := #[{ amount := .stepMetric .movedCount ⟨5⟩ }]
    tag? := some (.equip (some (.sameAs (.stepVar ⟨5⟩))))
    effect := {
      targets := TargetSpec.single {
        domain := .object .battlefield (.sameAs (.stepVar ⟨5⟩))
        count := .upToX
        xBound? := some (.stepMetric .movedCount ⟨5⟩)
      }
      body := innerBody
    }
  }
  let trigAb : TriggeredAbility := {
    word := .when
    pattern := .zoneChange (.sameAs (.stepVar ⟨5⟩)) .any .any
    interveningIf? := some (.stepSucceeded ⟨5⟩)
    effect := {
      targets := TargetSpec.single {
        domain := .object .battlefield (.sameAs (.stepVar ⟨5⟩))
        count := .upToX
        xBound? := some (.stepMetric .movedCount ⟨5⟩)
      }
      body := innerBody
    }
  }
  let outer : Instruction :=
    .bind ⟨5⟩ (Instruction.drawFixed 1) (.seq #[
      .installEffect (.applyContinuous .untilEndOfTurn .this (.grantActivated #[actAb])),
      .installEffect (.applyContinuous .untilEndOfTurn .this (.grantTriggered #[trigAb])),
      .queueReflexiveTrigger trigAb,
      .installEffect (.createDelayedTrigger {
        pattern := .zoneChange (.sameAs (.stepVar ⟨5⟩)) .any .any
        effect := { body := .moveZone (.stepObjects ⟨5⟩) .exile .exile {} }
      })
    ])
  let expectedAct : ActivatedAbility := {
    cost := CostSpec.ofItem (.payLife (.stepMetric .movedCount ⟨0⟩))
    condition? := some (.stepSucceeded ⟨0⟩)
    costReductions := #[{ amount := .stepMetric .movedCount ⟨0⟩ }]
    tag? := some (.equip (some (.sameAs (.stepVar ⟨0⟩))))
    effect := {
      targets := TargetSpec.single {
        domain := .object .battlefield (.sameAs (.stepVar ⟨0⟩))
        count := .upToX
        xBound? := some (.stepMetric .movedCount ⟨0⟩)
      }
      body := expectedInnerBody
    }
  }
  let expectedTrig : TriggeredAbility := {
    word := .when
    pattern := .zoneChange (.sameAs (.stepVar ⟨0⟩)) .any .any
    interveningIf? := some (.stepSucceeded ⟨0⟩)
    effect := {
      targets := TargetSpec.single {
        domain := .object .battlefield (.sameAs (.stepVar ⟨0⟩))
        count := .upToX
        xBound? := some (.stepMetric .movedCount ⟨0⟩)
      }
      body := expectedInnerBody
    }
  }
  let expectedReflTrig : TriggeredAbility := {
    expectedTrig with
    effect := { expectedTrig.effect with body := expectedReflBody }
  }
  Parser.normalizeBoundVars outer ==
    .bind ⟨0⟩ (Instruction.drawFixed 1) (.seq #[
      .installEffect (.applyContinuous .untilEndOfTurn .this (.grantActivated #[expectedAct])),
      .installEffect (.applyContinuous .untilEndOfTurn .this (.grantTriggered #[expectedTrig])),
      .queueReflexiveTrigger expectedReflTrig,
      .installEffect (.createDelayedTrigger {
        pattern := .zoneChange (.sameAs (.stepVar ⟨0⟩)) .any .any
        effect := { body := .moveZone (.stepObjects ⟨0⟩) .exile .exile {} }
      })
    ])

/-! ### Phase 19: Live-Catalog Silent Parser Drops, `DiscourseBind` Reflexive α-Renaming & Total Parser Walkers -/

-- 1. Live `Cloak and Dagger, Entwined`: pushes both target slots (mandatory opponent + up-to-1 creature they control)
--    and preserves optional choice between exiling a nonland hand card or the chosen creature until leaving.
#guard
  match Catalog.cloakAndDaggerEntwined.triggeredAbilities[0]? with
  | some ab =>
    ab.effect.targets.slots.size == 2 &&
    ab.effect.targets.slots[0]!.count == .exact 1 &&
    ab.effect.targets.slots[1]!.count == .upTo 1 &&
    (match ab.effect.targets.slots[1]!.domain with
     | .object .battlefield (.all ps) =>
       ps.contains (.hasType .creature) &&
         ps.contains (.controlledBy { relation := .opponent, pred := .matchesExpr (.target 0) })
     | _ => false) &&
    (match ab.effect.body with
     | .seq #[
         .player (.reveal (.target 0) (.inZones (.handOf (.target 0)) .anyObject) none),
         .optional .you none
           (.moveZone (.union #[.inZones (.handOf (.target 0)) (.all #[.not (.hasType .land), .isKind .card]), .target 1])
             .exile .exile { choice? := some _, exileUntilSourceLeaves := true, .. })
           .noop _] => true
     | _ => false)
  | none => false

-- 2. Live `Namor the Sub-Mariner`: preserves `manaSymbolColor? := some .blue` on `.castSpell`.
#guard
  Catalog.namorTheSubMariner.triggeredAbilities.any fun ab =>
    match ab.pattern with
    | .castSpell _ _ _ _ _ _ _ (some .blue) => true
    | _ => false

-- 3. Live `Occult Epiphany`: parses `.cardTypeCount` bound strictly to the discard step (excluding draw).
#guard
  match Catalog.occultEpiphany.spellEffect with
  | some eff =>
    match eff.body with
    | .seq #[
        .player (.drawCards .you .chosenX),
        .bind v (.moveZone _ .graveyard .discard _)
          (.create (.tokens .you (.cardTypeCount (.stepObjects v')) tok _))] =>
      v == v' && tok == .spirit
    | _ => false
  | none => false

-- 4. Live `Iron Fist, Living Weapon` and `Red Hulk`: `"any other target"` preserves `.otherThan .this`.
#guard
  let ironFistOk := Catalog.ironFistLivingWeapon.triggeredAbilities.any fun ab =>
    match ab.effect.body with
    | .installEffect (.applyContinuous _ _ (.grantActivated abs)) =>
      abs.any (fun a => a.effect.targets == TargetSpec.single { domain := .anyTarget (.otherThan .this) })
    | _ => false
  let redHulkOk := Catalog.redHulk.triggeredAbilities.any fun ab =>
    match ab.effect.body with
    | .seq #[_, .queueReflexiveTrigger refl] =>
      refl.effect.targets == TargetSpec.single { domain := .anyTarget (.otherThan .this) }
    | _ => false
  ironFistOk && redHulkOk

-- 5. Live `Salt Vampire`: binds exile inside `.optional` and gates opponent draw on `.stepSucceeded`.
#guard
  Catalog.saltVampire.triggeredAbilities.any fun ab =>
    match ab.effect.body with
    | .seq #[
        .player (.reveal (.target 0) _ _),
        .optional .you none
          (.bind v (.moveZone _ .exile .exile _)
            (.ifCond (.stepSucceeded v') (.player (.drawCards (.target 0) (.const 1))) .noop))
          .noop _] => v == v'
    | _ => false

-- 6. Live Plan enchantments honor CR 608.2c order (plan counter placed LAST, not reordered to front).
#guard [
  Catalog.doomReignsSupreme,
  Catalog.rewriteHistory,
  Catalog.constructACosmicCube,
  Catalog.robotDomination
].all fun c =>
  match (c.triggeredAbilities[0]?.map (·.effect.body) : Option Instruction) with
  | some (.seq steps) =>
    match steps.back? with
    | some (.permanent (.modifyCounters (.put .plan (.const 1)) .this none)) => true
    | _ => false
  | _ => false

-- 7. `tryFoldPostStepModifier?` non-token delayed fallback preserves sacrifice vs exile,
--    end-of-combat vs end-step, and `unless` (cost payment & condition).
#guard
  let parseSpell (text : String) : Option Instruction :=
    (parseOracleCard s!"P19 Test\n\{2}\nSorcery\n{text}").toOption.bind (·.spellEffect.map (·.body))
  let sacEnd := parseSpell "Return target creature card from your graveyard to the battlefield. Sacrifice it at the beginning of the next end step."
  let exEoc := parseSpell "Return target creature card from your graveyard to the battlefield. Exile it at end of combat."
  let sacEoc := parseSpell "Return target creature card from your graveyard to the battlefield. Sacrifice it at end of combat."
  let sacUnlessPay := parseSpell "Return target creature card from your graveyard to the battlefield. Sacrifice it at the beginning of the next end step unless you pay {2}."
  let sacUnlessCond := parseSpell "Return target creature card from your graveyard to the battlefield. Sacrifice it at the beginning of the next end step unless you control an artifact."
  (match sacEnd with
   | some (.seq #[_, .installEffect (.createDelayedTrigger { pattern := .stepEachEndStep, effect := { targets := _, body := .moveZone _ .graveyard .sacrifice _ }, .. })]) => true
   | _ => false) &&
  (match exEoc with
   | some (.seq #[_, .installEffect (.createDelayedTrigger { pattern := .stepBegins .endOfCombat (.player .any), effect := { targets := _, body := .moveZone _ .exile .exile _ }, .. })]) => true
   | _ => false) &&
  (match sacEoc with
   | some (.seq #[_, .installEffect (.createDelayedTrigger { pattern := .stepBegins .endOfCombat (.player .any), effect := { targets := _, body := .moveZone _ .graveyard .sacrifice _ }, .. })]) => true
   | _ => false) &&
  (match sacUnlessPay with
   | some (.seq #[_, .installEffect (.createDelayedTrigger { pattern := .stepEachEndStep, effect := { targets := _, body := .unlessPays .you _ (.moveZone _ .graveyard .sacrifice _) }, .. })]) => true
   | _ => false) &&
  (match sacUnlessCond with
   | some (.seq #[_, .installEffect (.createDelayedTrigger { pattern := .stepEachEndStep, effect := { targets := _, body := .ifCond (.not (.exists _)) (.moveZone _ .graveyard .sacrifice _) .noop }, .. })]) => true
   | _ => false)

-- 8. `peelActivatedRestrictions` conjoins multiple activation conditions (including Boast + extra restriction).
#guard
  let multiCond := (parseOracleCard "P19 Act\n{1}\nArtifact\n{T}: Draw a card. Activate only during your turn. Activate only if you control a creature.").toOption
  let boastCond := (parseOracleCard "P19 Boast\n{1}\nCreature — Warrior\n2/2\nBoast — {1}: Draw a card. Activate only if you control an artifact.").toOption
  (match (multiCond.bind (·.activatedAbilities[0]?.bind (·.condition?)) : Option Condition) with
   | some (.all cs) => cs.contains .isYourTurn && cs.size == 2
   | _ => false) &&
  (match boastCond.bind (·.activatedAbilities[0]?) with
   | some ab =>
     ab.isBoast &&
       match ab.condition? with
       | some (.all cs) => cs.size == 3
       | _ => false
   | none => false)

-- 9. `parseDurOrDefault` maps `"for as long as you control this permanent"` to `.whileControlledBy .this .you`.
#guard
  match (parseOracleCard "P19 Ctrl\n{2}{U}\nEnchantment\nWhen this enchantment enters, gain control of target creature for as long as you control this permanent.").toOption with
  | some c =>
    match (c.triggeredAbilities[0]?.map (·.effect.body) : Option Instruction) with
    | some (.installEffect (.applyContinuous (.whileControlledBy .this .you) (.target 0) (.gainControl .you))) => true
    | _ => false
  | none => false

-- 10. `DiscourseBind.normalizeBoundVars` preserves outer bound `VarId` α-renaming across
--     `.queueReflexiveTrigger` and prevents inner `.bind` shadowing of outer variables.
#guard
  let outer : Instruction :=
    .bind ⟨7⟩ (Instruction.drawFixed 1)
      (.queueReflexiveTrigger {
        word := .when
        pattern := .thisEnters
        effect := {
          body := .bind ⟨7⟩ (.moveZone (.stepObjects ⟨7⟩) .exile .exile {})
            (.ifCond (.stepSucceeded ⟨7⟩) (.player (.drawCards .you (.const 1))) .noop)
        }
      })
  let expected : Instruction :=
    .bind ⟨0⟩ (Instruction.drawFixed 1)
      (.queueReflexiveTrigger {
        word := .when
        pattern := .thisEnters
        effect := {
          body := .bind ⟨1⟩ (.moveZone (.stepObjects ⟨0⟩) .exile .exile {})
            (.ifCond (.stepSucceeded ⟨1⟩) (.player (.drawCards .you (.const 1))) .noop)
        }
      })
  Parser.normalizeBoundVars outer == expected

-- 11. Migrated total parser walkers cover all AST constructors (`.applyReplacement`, nested `.ifCond`/`.optional`,
--     `.cmp`, `.not`, `.any`, `.all`).
#guard
  let patched := Parser.patchInstrDur (.untilNextTurnOf .you)
    (.ifCond .isYourTurn
      (.optional .you none
        (.installEffect (.applyReplacement .untilEndOfTurn (.preventDamage .self none))) .noop)
      (.installEffect (.applyContinuous .untilEndOfTurn .this (.modifyPT (.const 1) (.const 1)))))
  let patchOk :=
    patched ==
      .ifCond .isYourTurn
        (.optional .you none
          (.installEffect (.applyReplacement (.untilNextTurnOf .you) (.preventDamage .self none))) .noop)
        (.installEffect (.applyContinuous (.untilNextTurnOf .you) .this (.modifyPT (.const 1) (.const 1))))
  let mentionsThisOk :=
    Parser.condMentionsThis (.cmp .ge (.objectStat .power .this) (.const 4)) &&
      !Parser.condMentionsThis (.cmp .ge (.playerMetric .life .you) (.const 10))
  let pwOk :=
    Parser.predHasPlaneswalker (.any #[.hasType .creature, .hasType .planeswalker]) &&
      !Parser.predHasPlaneswalker (.not (.hasType .planeswalker)) &&
      !Parser.predHasPlaneswalker (.all #[.hasType .creature, .not (.hasType .planeswalker)]) &&
      !Parser.predHasPlaneswalker (.all #[.hasType .creature, .attachedTo (.inZones .battlefield (.hasType .planeswalker))])
  let nonPwFightOk :=
    match Parser.parseEffectComp
        "Target creature you control deals damage equal to its power to target non-planeswalker creature an opponent controls." with
    | some eff =>
      match eff.body with
      | .damage (.fight (.target 0) (.target 1) true) => true
      | _ => false
    | none => false
  let castPredOk :=
    Parser.condHasCastPred (.not (.any #[.isYourTurn, .castPred .wasKicked])) &&
      !Parser.condHasCastPred (.not .isYourTurn)
  let animOk :=
    Parser.keepTypesOnAnim (.all #[
      .modifyTypes { mode := .set, types := #[.creature] },
      .modifyPT (.const 2) (.const 2)
    ]) == .all #[
      .modifyTypes { mode := .add, types := #[.creature] },
      .modifyPT (.const 2) (.const 2)
    ]
  patchOk && mentionsThisOk && pwOk && nonPwFightOk && castPredOk && animOk

/-! ### Phase 21: Live-Catalog Silent Parser Drops, Discourse Bindings & Canonical `renderFullOracle` Guards -/

-- 1. Live `Hawkeye, Master Marksman`: preserves leading optional `{1}` up to three times +
--    CR 603.12 reflexive modal trigger (`maxModes := .eventAmount`, 3 modes).
#guard
  match Catalog.hawkeyeMasterMarksman.triggeredAbilities[0]? with
  | some ab =>
    match ab.effect.body with
    | .optional .you (some cost) (.queueReflexiveTrigger refl) .noop 3 =>
      cost == CostSpec.ofGeneric 1 &&
        match refl.effect.body with
        | .chooseModes ms => ms.minModes == .const 0 && ms.maxModes == .eventAmount && ms.modes.size == 3
        | _ => false
    | _ => false
  | none => false

-- 2. Live `Night Nurse, Healer of Heroes`: models `"was put there from anywhere this turn"` via
--    `ObjectHistoryPred.putIntoGraveyardFromAnywhereThisTurn` (not `.anyObject`).
#guard
  match Catalog.nightNurseHealerOfHeroes.triggeredAbilities[0]? with
  | some ab =>
    match (ab.effect.targets.slots[0]?.map (·.domain) : Option TargetDomain) with
    | some (.object _ (.all ps)) => ps.contains (.history .putIntoGraveyardFromAnywhereThisTurn)
    | _ => false
  | none => false

-- 3. Live `Commander Spock`: preserves the revealed-card `VarId` across the intermediate land-drop
--    `ifCond` so the final `"still on top of your library"` check references `v0` (not a later `VarId`).
#guard
  match Catalog.commanderSpock.triggeredAbilities[0]? with
  | some ab =>
    match ab.effect.body with
    | .bind v0 (.player (.inspectLibrary ..)) (.seq steps) =>
      match steps.back? with
      | some (.ifCond (.exists (.filter (.topOfLibrary .you (.const 1)) (.sameAs (.stepVar v'))))
          (.player (.drawCards .you (.const 1))) .noop) =>
        v' == v0
      | _ => false
    | _ => false
  | none => false

-- 4. Live `Rules of Acquisition` Mode 1: binds prior controller via `stepPlayers` before control changes
--    so `"That opponent draws three cards."` does not evaluate `.controllerOf (.target 0)` after gain-control.
#guard
  match Catalog.rulesOfAcquisition.spellEffect.bind (·.modalSpec?) with
  | some ms =>
    match (ms.modes[0]?.map (·.body) : Option Instruction) with
    | some (.bind v (.installEffect (.applyContinuous .indefinite (.target 0) (.gainControl .you)))
        (.player (.drawCards (.stepPlayers v') (.const 3)))) => v == v'
    | _ => false
  | none => false

-- 5. Live `Jace, Multiverse Architect`: parses `"can't attack Jaces you control"` with `includePlayer := false`
--    and renders clean `"put a card from your hand"` / `"can't attack Jace planeswalkers"`.
#guard
  let astOk :=
    match Catalog.jaceMultiverseArchitect.triggeredAbilities[0]? with
    | some ab =>
      match ab.effect.body with
      | .unlessPays _ _ (.installEffect (.applyRule .untilEndOfTurn
          (.combat (.cantAttackPlayer _ _ (some _) false)))) => true
      | _ => false
    | none => false
  let txt := renderFullOracle Catalog.jaceMultiverseArchitect
  astOk &&
    txt.contains "Put a card from your hand" && !txt.contains "put a from" &&
    txt.contains "can't attack Jace planeswalkers" && !txt.contains "you or Jace"

-- 6. Live `Winter, Tormented Loner`: emits CR 603.12 `Instruction.queueReflexiveTrigger` even for
--    untargeted non-modal `"When you do,"`.
#guard
  match Catalog.winterTormentedLoner.triggeredAbilities[0]? with
  | some ab =>
    match ab.effect.body with
    | .optional .you (some _) (.queueReflexiveTrigger _) .noop 1 => true
    | _ => false
  | none => false

-- 7. Live `Ant-Man's Army`: marks `"create a Food token or a Treasure token"` with `chooseAtResolution := true`
--    so the choice happens on resolution rather than trigger announcement (CR 603.3c / 608.2d).
#guard
  match Catalog.antManSArmy.triggeredAbilities[0]? with
  | some ab =>
    match ab.effect.body with
    | .chooseModes ms => ms.chooseAtResolution && ms.modes.size == 2
    | _ => false
  | none => false

-- 8. Live `The Super Hero Civil War` Chapter III: emits `.distinct` cross-slot constraint between
--    slots 0 and 1 instead of `.otherThan .this` on slot 1.
#guard
  match Catalog.theSuperHeroCivilWar.triggeredAbilities[2]? with
  | some ab =>
    let ts := ab.effect.targets
    ts.slots.size == 2 &&
      ts.crossSlotConstraints.any (fun c => c.relation == .distinct && c.slots == #[0, 1]) &&
      match ts.slots[1]!.domain with
      | .object _ (.all ps) => !ps.contains (.otherThan .this)
      | .object _ p => p != .otherThan .this
      | _ => true
  | none => false

-- 9. Live `Windcrag Siege`: parses the Mardu attack-trigger doubling static ability into `staticAbilities`
--    and preserves it in `renderFullOracle`.
#guard
  let hasMarduStatic := Catalog.windcragSiege.staticAbilities.any fun sa =>
    match sa with
    | .ruleModifying (some (.exists (.filter .this (.chosenAnchorIs "Mardu"))))
        (.trigger (.extraTrigger _ 1 (some (.attackedWith _ 1)))) => true
    | _ => false
  let txt := renderFullOracle Catalog.windcragSiege
  hasMarduStatic && txt.contains "Mardu — " && txt.contains "attacking causes a triggered ability"

-- 10. Live `Extrapolate the Impossible`: preserves opponent chooser in `InspectLibrarySpec.chooser`
--     and renders `"chooses one of them"`.
#guard
  let astOk :=
    match Catalog.extrapolateTheImpossible.spellEffect.map (·.body) with
    | some (.optional .you none (.player (.inspectLibrary spec)) .noop _) => spec.chooser == .opponents
    | some (.player (.inspectLibrary spec)) => spec.chooser == .opponents
    | _ => false
  astOk && (renderFullOracle Catalog.extrapolateTheImpossible).contains "chooses one of them"

-- 11. Live `renderFullOracle` formatting & structural round-trip parity across all Phase 21 cards.
#guard
  let tolianTxt := renderFullOracle Catalog.tolianSoranNexusObsessed
  let doorTxt := renderFullOracle Catalog.doorOfDestinies
  let farragutTxt := renderFullOracle Catalog.uSSFarragutBoldExplorer
  let allRoundTrip := [
    Catalog.hawkeyeMasterMarksman,
    Catalog.nightNurseHealerOfHeroes,
    Catalog.commanderSpock,
    Catalog.rulesOfAcquisition,
    Catalog.jaceMultiverseArchitect,
    Catalog.winterTormentedLoner,
    Catalog.antManSArmy,
    Catalog.theSuperHeroCivilWar,
    Catalog.windcragSiege,
    Catalog.extrapolateTheImpossible,
    Catalog.tolianSoranNexusObsessed,
    Catalog.doorOfDestinies,
    Catalog.uSSFarragutBoldExplorer
  ].all fun c =>
    match parseOracleCard (renderFullOracle c) with
    | .ok c2 => c == c2
    | .error _ => false
  tolianTxt.contains "-X/-X until end of turn, where X is" && !tolianTxt.contains "+0 minus" &&
    doorTxt.contains "a spell of the chosen type" && !doorTxt.contains "spell spell" &&
    doorTxt.contains "As this permanent enters, choose a creature type." &&
    farragutTxt.contains "put a creature card from your hand" && !farragutTxt.contains "put a from" &&
    allRoundTrip

-- Committed Enchant and spell-cost failures in `parseCoreStaticRules` return `none`
-- without falling through into later play/board/replacement static rules.
#guard
  (Parser.parseCoreStaticRules
    "This spell costs less to cast except the first one you draw in each of your draw steps").isNone &&
  (Parser.parseCoreStaticRules
    "Enchant you can't lose the game and your opponents can't win the game").isNone &&
  (Parser.parseCoreStaticRules "Enchant creature").isNone

end Mtg.Engine.Tests



