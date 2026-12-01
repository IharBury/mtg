import Mtg.Engine.Tests.AstBuilders
import Mtg.Engine.Card.Effect
import Mtg.Engine.Card.Trigger

/-!
# Saga-chapter effect constructors (CR 715.2)

All 23 Saga chapter effects lowered directly onto unified `Instruction` values.
-/

namespace Mtg.Engine

namespace Effect

/-- Chapter: `"this Saga deals n damage to target creature an opponent controls"`. -/
def chapterDealDamageToOppCreature (n : Nat) : Effect :=
  { targets := .oppCreature
    body := Instruction.dealDamageFixed (.targetSlot 0) n }

/-- Chapter: `"destroy target artifact an opponent controls"`. -/
def chapterDestroyOppArtifact : Effect :=
  { targets := .oppArtifact
    body := Instruction.destroy (.target 0) }

/-- Chapter: `"add {mana}"`. -/
def chapterAddMana (mana : ManaType) : Effect :=
  { body := Instruction.addSimpleMana #[mana] }

/-- Chapter: `"search your library for a basic land card, reveal it, put it into your hand, then shuffle"`. -/
def chapterSearchBasicLandToHand : Effect :=
  { body := .player (.searchLibrary {
      zones := .libraryOf .you
      filter := .all #[.hasSupertype .basic, .hasType .land]
      count := .upTo (.const 1)
      dest := .hand .owner
      reveal := true
      shuffle := true
    }) }

/-- Chapter: `"this Saga gains \"Landfall — Whenever a land you control enters, create a 1/1 green Elf creature token.\""`. -/
def chapterGainLandfallCreateElf : Effect :=
  let landfall : TriggeredAbility := {
    word := .whenever
    pattern := .landYouControlEnters
    effect := { body := Instruction.createTokensFixed .elf 1 }
  }
  { body := .installEffect (.applyContinuous .indefinite .this (.grantTriggered #[landfall])) }

/-- Chapter: `"Elves you control get +P/+0 and gain vigilance until end of turn"`. -/
def chapterElvesGetVigilance (power : Int) : Effect :=
  let elves : ObjectExpr :=
    .inZones .battlefield (.all #[.hasType .creature, .hasSubtype (.literal .elf), .controlledBy .you])
  { body := .seq #[
      Instruction.pumpFixed elves power 0,
      Instruction.grantKeywords elves #[Keyword.vigilance]
    ] }

/-- Chapter: `"target opponent reveals their hand. You choose a nonland card from it. That player discards that card"`. -/
def chapterOpponentDiscardsNonland : Effect :=
  { targets := .opponent
    body := .moveZone (.inZones (.handOf (.target 0)) (.not (.hasType .land))) .graveyard .discard {
      choice? := some {
        chooser := .controller
        count := .exact (.const 1)
        revealFirst := true
      }
    } }

/-- Chapter: `"amass Goblins n"`. -/
def chapterAmassGoblins (n : Nat) : Effect :=
  { body := Instruction.amassFixed n .goblin }

/-- Chapter: `"target opponent loses n life and you gain n life"`. -/
def chapterOpponentLosesYouGain (n : Nat) : Effect :=
  { targets := .opponent
    body := .seq #[
      Instruction.loseLifeFixed n (.target 0),
      Instruction.gainLifeFixed n
    ] }

/-- Chapter: `"target creature you control gains hexproof for as long as this Saga remains on the battlefield"`. -/
def chapterGrantHexproofWhileRemains : Effect :=
  { targets := .creatureYouControl
    body := Instruction.grantKeywords (.target 0) #[Keyword.hexproof] (.whileInZone .this .battlefield) }

/-- Chapter: `"prevent all damage that would be dealt by up to one target creature for as long as this Saga remains on the battlefield"`. -/
def chapterPreventDamageWhileRemains : Effect :=
  { targets := TargetSpec.creature.asUpTo 1
    body := .installEffect (.applyReplacement (.whileInZone .this .battlefield)
      (.preventDamage (.matching { zones := .battlefield, pred := .sameAs (.target 0) }) none)) }

/-- Chapter: `"draw n card(s)"`. -/
def chapterDraw (n : Nat) : Effect :=
  { body := Instruction.drawFixed n }

/-- Chapter: `"search your library for up to max basic Plains cards, exile them, then shuffle. You gain life life"`. -/
def chapterSearchBasicPlainsExileGainLife (max life : Nat) : Effect :=
  { body := .seq #[
      .player (.searchLibrary {
        zones := .libraryOf .you
        filter := .all #[.hasSupertype .basic, .hasSubtype (.literal .plains)]
        count := .upTo (.const (Int.ofNat max))
        dest := .exile
        mods := { linkToSource := true }
        reveal := false
        shuffle := true
      }),
      Instruction.gainLifeFixed life
    ] }

/-- Chapter: `"put a card exiled with this Saga into its owner's hand"` (CR 607.2a / 715.4). -/
def chapterReturnLinkedExileToHand : Effect :=
  { body := .moveZone (.linkedExile .this) (.hand .owner) .put {
      choice? := some { chooser := .controller, count := .exact (.const 1) }
    } }

/-- Chapter: `"whenever you attack this turn, target creature you control gets +1/+1 until end of turn for each Plains you control"`. -/
def chapterGrantAttackPumpPerPlainsThisTurn : Effect :=
  let plainsCount : ValueExpr :=
    .aggregate .count .one (.inZones .battlefield (.all #[.hasSubtype (.literal .plains), .controlledBy .you]))
  { body := .installEffect (.createDelayedTrigger {
      pattern := .youAttack
      grouping := .oncePerBatch
      duration := .untilEndOfTurn
      oneShot := false
      effect := {
        targets := .creatureYouControl
        body := Instruction.pump (.target 0) plainsCount plainsCount
      }
    }) }

/-- Chapter: `"exile up to one target creature or land you control. If you do, return it to the battlefield under its owner's control at the beginning of the next end step"`. -/
def chapterBlinkUntilEndStep : Effect :=
  { targets := TargetSpec.creatureOrLandYouControl.asUpTo 1
    body := .moveZone (.target 0) .exile .exile {
      delayedReturn? := some (.atNextEndStep false .owner)
    } }

/-- Chapter: `"create a Treasure token. Then if you control four or more Treasures, sacrifice this Saga. If you do, create a 6/6 red Dragon creature token with flying"`. -/
def chapterTreasureThenDragonIfFour : Effect :=
  let treasuresCount : ValueExpr :=
    .aggregate .count .one (.inZones .battlefield (.all #[.hasSubtype (.literal .treasure), .controlledBy .you]))
  { body := .seq #[
      Instruction.createTokensFixed .treasure 1,
      Instruction.ifThen (.cmp .ge treasuresCount (.const 4))
        (.bind ⟨0⟩ (Instruction.sacrifice .this)
          (Instruction.ifThen (.stepSucceeded ⟨0⟩) (Instruction.createTokensFixed .dragon 1)))
    ] }

/-- Chapter: `"recruit"`. -/
def chapterRecruit : Effect :=
  { body := Instruction.recruit }

/-- Chapter: `"return target creature card with mana value n or less from your graveyard to the battlefield"`. -/
def chapterReturnCreatureFromGyMvAtMost (n : Nat) : Effect :=
  { targets := .creatureCardInYourGraveyardMvAtMost n
    body := .moveZone (.target 0) (.battlefield (.player .you)) .put {} }

/-- Chapter: `"put a +1/+1 counter on up to one target creature"`. -/
def chapterPlusOneUpToOne : Effect :=
  { targets := TargetSpec.creature.asUpTo 1
    body := Instruction.putPlusOne (.target 0) 1 }

/-- Chapter: `"Gain control of up to two target creatures with total mana value n or less for as long as this Saga remains on the battlefield"`. -/
def chapterGainControlOfUpToTwoCreaturesTotalMvAtMost (n : Nat) : Effect :=
  { targets := .upToTwoCreaturesTotalMvAtMost n
    body := .installEffect (.applyContinuous (.whileInZone .this .battlefield) .allTargets (.gainControl .you)) }

/-- Chapter: `"This Saga deals n damage to each non-{subtype} creature and each opponent"`. -/
def chapterDealDamageToEachNonSubtypeAndOpponents (n : Nat) (subtype : String) : Effect :=
  let sub := CardSubtype.ofOracleD subtype
  let nonSubCreatures : ObjectExpr :=
    .inZones .battlefield (.all #[.not (.hasSubtype (.literal sub)), .hasType .creature])
  { body := Instruction.dealDamageFixed (.both nonSubCreatures .opponents) n }

/-- Chapter: `"This Saga deals X damage to target opponent, where X is the greatest mana value among artifacts you control"`. -/
def chapterDealXDamageToTargetOpponentGreatestArtifactMv : Effect :=
  let greatestArtMv : ValueExpr :=
    .aggregate .max (.stat .manaValue) (.inZones .battlefield (.all #[.hasType .artifact, .controlledBy .you]))
  { targets := .opponent
    body := Instruction.dealDamage (.players (.target 0)) greatestArtMv }

end Effect

end Mtg.Engine
