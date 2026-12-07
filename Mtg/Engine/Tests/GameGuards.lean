import Mtg.Engine.Rng
import Mtg.Engine.Game.Interpreter

/-!
# Game compile-time guards

Relocated out of precompiled `Mtg.Engine.Game` modules so `Game` builds
without elaboration-time `#guard` work on the critical path.
-/

/-! ### From `Mtg/Engine/Rng.lean` -/

namespace Mtg.Engine.Rng

#guard
  let (rng, a) := (Rng.ofSeed 1).shuffle (Rng.ofSeed_ne_zero 1) (Array.range 5)
  a.size == 5 && a.toList.eraseDups.length == 5 && rng.state != 0

end Mtg.Engine.Rng

/-! ### From `Mtg/Engine/Deck.lean` -/

namespace Mtg.Engine

#guard Format.constructed.minDeckSize == 60
#guard Format.limited.minDeckSize == 40

end Mtg.Engine

/-! ### From `Mtg/Engine/Game/Status.lean` -/

namespace Mtg.Engine

#guard
  let s : Status := ({ damage := 3 } : Status).withCounterBag #[(.plusOnePlusOne, 2)]
  s.hasCounters && s.plusOnePlusOne == 2
#guard !({} : Status).hasCounters

end Mtg.Engine

/-! ### From `Mtg/Engine/Game/Object.lean` -/

namespace Mtg.Engine.GameObject

#guard
  let tok : GameObject :=
    { id := ⟨0⟩, printed := { name := "Wolf", types := #[], isToken := true },
      owner := ⟨0⟩, zone := .battlefield }
  tok.nameWithToken == "Wolf (token)"
#guard
  let card : GameObject :=
    { id := ⟨1⟩, printed := { name := "Grizzly Bears", types := #[] },
      owner := ⟨0⟩, zone := .battlefield }
  card.nameWithToken == "Grizzly Bears"

end Mtg.Engine.GameObject

/-! ### From `Mtg/Engine/Game/Start.lean` -/

namespace Mtg.Engine

#guard Format.constructed.minDeckSize == 60

/-! ### Phase 11: Total `ExprFold`/`AstFold`/`AstTransform` Walkers in `Layers/Base` & `Interpreter` -/

-- `predMentionsKeyword` / `condMentionsKeyword` / `objFilterMentionsKeyword` and
-- `predReadsPT` / `condReadsPT` / `objFilterReadsPT` cover previously omitted `Expr` arms.
#guard
  let flyPred : ObjectPred := .hasKeyword (.simple .flying)
  let powPred : ObjectPred := .stat .power .ge (.const 3)
  let flyObjs : ObjectExpr := .inZones .battlefield flyPred
  let powObjs : ObjectExpr := .inZones .battlefield powPred
  let randPowPlayer : PlayerExpr :=
    .randomPlayer { relation := .opponent, pred := .controls { zones := .battlefield, pred := powPred } (.const 1) }
  let ownerPowFilter : ObjectFilter :=
    { zones := { zones := #[.battlefield], owner := .ofPlayer randPowPlayer }, pred := .hasType .creature }
  Game.condMentionsKeyword (.cmp .ge (.manaSpent flyObjs) (.const 1)) &&
    Game.condMentionsKeyword (.cmp .ge (.castCount .kicked flyObjs) (.const 1)) &&
    Game.condMentionsKeyword (.exists (.filter .this flyPred)) &&
    Game.condMentionsKeyword (.exists (.linkedExile flyObjs)) &&
    Game.condMentionsKeyword (.exists (.linkedObjects flyObjs)) &&
    Game.condMentionsKeyword (.exists (.targetsOf flyObjs)) &&
    Game.condMentionsKeyword (.allShare flyObjs .color) &&
    Game.condMentionsKeyword (.turnHistory (.eventOccurredThisTurn .you (.permanentEntered flyPred))) &&
    !Game.condMentionsKeyword (.allShare powObjs .color) &&
    Game.condReadsPT (.cmp .ge (.manaSpent powObjs) (.const 1)) &&
    Game.condReadsPT (.cmp .ge (.castCount .kicked powObjs) (.const 1)) &&
    Game.condReadsPT (.exists (.linkedObjects powObjs)) &&
    Game.condReadsPT (.exists (.targetsOf powObjs)) &&
    Game.condReadsPT (.playerPred randPowPlayer .any) &&
    Game.condReadsPT (.allShare powObjs .color) &&
    Game.condReadsPT (.turnHistory (.eventOccurredThisTurn .you (.permanentDied powPred 1))) &&
    Game.objFilterReadsPT ownerPowFilter &&
    !Game.condReadsPT (.allShare flyObjs .color)

-- `Game.resolveFromStepPred` / `resolveFromStepProtectionQuality` / `resolveFromStepQualityFilter`
-- resolve `.fromStep` refs inside `.hasColor` and nested `ObjectPred` subtrees.
#guard
  let env : EvalEnv := {
    controller := ⟨0⟩
    stepEnv := #[(⟨0⟩, {
      chosenSubtype? := some .elf
      chosenColor? := some .green
      chosenParity? := some true
    })]
  }
  let nestedPred : ObjectPred :=
    .all #[
      .hasColor (.fromStep ⟨0⟩),
      .hasAttachment {
        zones := .battlefield
        pred := .all #[.hasSubtype (.fromStep ⟨0⟩), .statParity .manaValue (.fromStep ⟨0⟩)]
      }
    ]
  let expectedPred : ObjectPred :=
    .all #[
      .hasColor (.literal .green),
      .hasAttachment {
        zones := .battlefield
        pred := .all #[.hasSubtype (.literal .elf), .statParity .manaValue .odd]
      }
    ]
  Game.resolveFromStepPred env nestedPred == expectedPred &&
    Game.resolveFromStepProtectionQuality env
      (.quality (.hasAttachment { zones := .battlefield, pred := .hasSubtype (.fromStep ⟨0⟩) })) ==
      .quality (.hasAttachment { zones := .battlefield, pred := .hasSubtype (.literal .elf) }) &&
    Game.resolveFromStepQualityFilter env
      (.objectPred (.shares .color (.inZones .battlefield (.hasColor (.fromStep ⟨0⟩))))) ==
      .objectPred (.shares .color (.inZones .battlefield (.hasColor (.literal .green))))

-- `Game.hasNthResolutionCheck` reaches nested conditions while skipping nested abilities.
#guard
  let nthCond : Condition := .turnHistory (.nthResolutionThisTurn 2)
  let inModalAlt : Instruction :=
    .chooseModes {
      altCountIf? := some (nthCond, .const 1, .const 2)
      modes := #[{ body := .noop }]
    }
  let inGrantPerm : Instruction :=
    .moveZone .this .exile .exile {
      grantPlayPerm? := some { duration := .untilEndOfTurn, condition? := some nthCond }
    }
  let inDelayed : Instruction :=
    .installEffect (.createDelayedTrigger {
      pattern := .stepEachEndStep
      effect := { body := .ifCond nthCond (.life (.gain .you (.const 1))) .noop }
    })
  let inReflexive : Instruction :=
    .queueReflexiveTrigger {
      word := .when
      pattern := .thisEnters
      effect := { body := .ifCond nthCond (.life (.gain .you (.const 1))) .noop }
    }
  let inGrantedAct : Instruction :=
    .installEffect (.applyContinuous .untilEndOfTurn .this (.grantActivated #[{
      cost := CostSpec.tapOnly
      effect := { body := .ifCond nthCond (.life (.gain .you (.const 1))) .noop }
    }]))
  Game.hasNthResolutionCheck inModalAlt &&
    Game.hasNthResolutionCheck inGrantPerm &&
    !Game.hasNthResolutionCheck inDelayed &&
    !Game.hasNthResolutionCheck inReflexive &&
    !Game.hasNthResolutionCheck inGrantedAct

-- `Game.freezeReflexiveTargetEffect` freezes `.objectStat .manaValue .triggerSubject`
-- across nested predicates, `anyTarget (.filtered ...)`, `groupConstraint?`, and `altDomainIf?`.
#guard
  let p0 : PlayerId := ⟨0⟩
  let spellDef : CardDef := {
    name := "Test Four-Drop"
    manaCost := ManaCost.ofGenericAndColors 2 [.blue, .blue]
    types := #[.instant]
  }
  let spellObj : GameObject := {
    id := ⟨42⟩, printed := spellDef, owner := p0, controller := some p0, zone := .stack
  }
  let g : Game := {
    players := #[{ id := p0, name := "P0" }]
    objects := #[spellObj]
  }
  let g := g.withObjects g.objects
  let env : EvalEnv := { controller := p0, triggerSubjectId := some spellObj.id }
  let mvTrig : ValueExpr := .objectStat .manaValue .triggerSubject
  let eff : Effect := {
    targets := TargetSpec.single {
      domain := .anyTarget (.filtered
        (.hasAttachment { zones := .battlefield, pred := .stat .manaValue .le mvTrig }) .any)
      groupConstraint? := some (.totalManaValueAtMost mvTrig)
      altDomainIf? := some (
        .cmp .le mvTrig (.const 5),
        .object .battlefield (.stat .manaValue .le (.binary .add mvTrig (.const 1)))
      )
    }
    body := .noop
  }
  let frozen := Game.freezeReflexiveTargetEffect g env eff
  match frozen.targets.slots[0]? with
  | some sl =>
    sl.domain == .anyTarget (.filtered
      (.hasAttachment { zones := .battlefield, pred := .stat .manaValue .le (.const 4) }) .any) &&
    sl.groupConstraint? == some (.totalManaValueAtMost (.const 4)) &&
    sl.altDomainIf? == some (
      .cmp .le (.const 4) (.const 5),
      .object .battlefield (.stat .manaValue .le (.binary .add (.const 4) (.const 1)))
    )
  | none => false

end Mtg.Engine
