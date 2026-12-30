import Mtg.Engine.Card.CardDef

/-!
# Named-Card Tokens and Conjured Card Definitions

Printed `CardDef` tables for CR 111.11 named-card reference tokens
(`NamedCardToken.toCardDef`) and MBA conjured non-token cards
(`NamedConjuredCard.toCardDef`, `NamedConjuredCard.all`,
`NamedConjuredCard.powerNine`, `ConjureSpec.toCardDefs`).

Kept off `-O1` `Mtg.Engine.CardModel` in `-O0` `Mtg.Engine.CardPrint` so
`GameCore`, `OracleParser`, and `Catalog` never pay `-O1` C compilation or
`.olean` deserialization cost for these large literal AST tables.
-/

namespace Mtg.Engine

private def subtypeNamed (s : String) (fallback : CardSubtype) : CardSubtype :=
  (CardSubtype.ofName? s).getD fallback

namespace NamedCardToken

/-- Printed Oracle characteristics of a CR 111.11 named-card reference token
(with `isToken := true`, retaining mana cost, colors, supertypes, types, subtypes,
P/T, keywords, and abilities). -/
def toCardDef : NamedCardToken → CardDef
  | .akromaAngelOfWrath => {
      name := "Akroma, Angel of Wrath"
      manaCost := ManaCost.ofGenericAndColors 5 [.white, .white, .white]
      supertypes := #[.legendary]
      types := #[.creature]
      subtypes := #[.angel]
      isToken := true
      power := some (.fixed 6)
      toughness := some (.fixed 6)
      keywords := #[
        Keyword.flying, Keyword.firstStrike, Keyword.vigilance,
        Keyword.trample, Keyword.haste,
        .protection (.color (.literal .black)),
        .protection (.color (.literal .red))
      ]
    }
  | .scrybSprites => {
      name := "Scryb Sprites"
      manaCost := ManaCost.ofGenericAndColors 0 [.green]
      types := #[.creature]
      subtypes := #[.faerie]
      isToken := true
      power := some (.fixed 1)
      toughness := some (.fixed 1)
      keywords := #[Keyword.flying]
    }
  | .lordOfThePit => {
      name := "Lord of the Pit"
      manaCost := ManaCost.ofGenericAndColors 4 [.black, .black, .black]
      types := #[.creature]
      subtypes := #[.demon]
      isToken := true
      power := some (.fixed 7)
      toughness := some (.fixed 7)
      keywords := #[Keyword.flying, Keyword.trample]
      triggeredAbilities := #[{
        word := .at
        pattern := .stepBegins .upkeep (.player .you)
        effect := {
          body := .bind ⟨0⟩
            (.moveZone
              (.inZones .battlefield (.all #[.otherThan .this, .hasType .creature, .controlledBy .you]))
              .graveyard .sacrifice
              { choice? := some { chooser := .controller, count := .exact (.const 1) } })
            (Instruction.ifThen (.not (.stepSucceeded ⟨0⟩))
              (.damage (.deal .this (.players .you) (.const 7))))
        }
      }]
    }
  | .baneslayerAngel => {
      name := "Baneslayer Angel"
      manaCost := ManaCost.ofGenericAndColors 3 [.white, .white]
      types := #[.creature]
      subtypes := #[.angel]
      isToken := true
      power := some (.fixed 5)
      toughness := some (.fixed 5)
      keywords := #[
        Keyword.flying, Keyword.firstStrike, Keyword.lifelink,
        .protection (.subtype (.literal .demon)),
        .protection (.subtype (.literal .dragon))
      ]
    }
  | .giantBadger => {
      name := "Giant Badger"
      manaCost := ManaCost.ofGenericAndColors 1 [.green, .green]
      types := #[.creature]
      subtypes := #[.badger]
      isToken := true
      power := some (.fixed 2)
      toughness := some (.fixed 2)
      triggeredAbilities := #[{
        word := .whenever
        pattern := .blocks (.sameAs .this)
        effect := {
          body := Instruction.pumpFixed .this 2 2
        }
      }]
    }
  | .blackLotus => {
      name := "Black Lotus"
      manaCost := ManaCost.zero
      types := #[.artifact]
      isToken := true
      activatedAbilities := #[{
        cost := CostSpec.ofItems #[.tapSelf, .sacrifice (.exact 1) .self]
        effect := {
          body := .player (.addMana .you { spec := .oneOf .anyColor (.const 3) })
        }
      }]
    }
  | .ferozsBan => {
      name := "Feroz's Ban"
      manaCost := ManaCost.ofGeneric 6
      types := #[.artifact]
      isToken := true
      staticAbilities := #[
        .costModifier none (.spells .any (.hasType .creature)) (.increaseGeneric (.const 2))
      ]
    }
  | .mutavault => {
      name := "Mutavault"
      types := #[.land]
      isToken := true
      activatedAbilities := #[
        { cost := CostSpec.tapOnly
          effect := { body := .player (.addMana .you { spec := .fixedOne .colorless }) } },
        { cost := CostSpec.ofGeneric 1
          effect := {
            body := .installEffect (.applyContinuous .untilEndOfTurn .this
              (.all #[
                .modifyTypes { mode := .add, types := #[.creature] },
                .addAllCreatureTypes,
                .setBasePT (some (.const 2)) (some (.const 2))
              ]))
          } }
      ]
    }
  | .lorthosTheTidemaker => {
      name := "Lorthos, the Tidemaker"
      manaCost := ManaCost.ofGenericAndColors 5 [.blue, .blue, .blue]
      supertypes := #[.legendary]
      types := #[.creature]
      subtypes := #[.octopus]
      isToken := true
      power := some (.fixed 8)
      toughness := some (.fixed 8)
      triggeredAbilities := #[{
        word := .whenever
        pattern := .attacks (.sameAs .this)
        effect := {
          targets := { slots := #[{ count := .upTo 8, domain := .object .battlefield .anyObject }] }
          body := .optional .you (some (CostSpec.ofGeneric 8))
            (.seq #[
              .permanent (.setTapped .allTargets true),
              .installEffect (.applyContinuous .untilControllersNextUntap .allTargets
                (.applyRule (.game (.doesntUntapDuringUntapStep .self))))
            ]) .noop
        }
      }]
    }
  | .manaConfluence => {
      name := "Mana Confluence"
      types := #[.land]
      isToken := true
      activatedAbilities := #[{
        cost := CostSpec.ofItems #[.tapSelf, .payLife (.const 1)]
        effect := { body := .player (.addMana .you { spec := .oneOf .anyColor (.const 1) }) }
      }]
    }
  | .eleshNornMotherOfMachines => {
      name := "Elesh Norn, Mother of Machines"
      manaCost := ManaCost.ofGenericAndColors 4 [.white]
      supertypes := #[.legendary]
      types := #[.creature]
      subtypes := #[.phyrexian, subtypeNamed "Praetor" .avatar]
      isToken := true
      power := some (.fixed 4)
      toughness := some (.fixed 7)
      keywords := #[Keyword.vigilance]
      staticAbilities := #[
        .ruleModifying none (.trigger (.extraTrigger { zones := .battlefield, pred := .controlledBy .you } 1 (some (.permanentEntered .anyObject 1)))),
        .ruleModifying none (.trigger (.suppressEnteringTriggers { zones := .battlefield, pred := .controlledBy .opponent }))
      ]
    }
  | .jinGitaxiasProgressTyrant => {
      name := "Jin-Gitaxias, Progress Tyrant"
      manaCost := ManaCost.ofGenericAndColors 5 [.blue, .blue]
      supertypes := #[.legendary]
      types := #[.creature]
      subtypes := #[.phyrexian, subtypeNamed "Praetor" .avatar]
      isToken := true
      power := some (.fixed 5)
      toughness := some (.fixed 5)
      triggeredAbilities := #[
        { word := .whenever
          pattern := .castSpell .you (.any #[.hasType .artifact, .hasType .instant, .hasType .sorcery])
          limit := .onceEachTurn
          effect := { body := .stack (.copyStackObject .triggerSubject (.const 1) true) } },
        { word := .whenever
          pattern := .castSpell .opponent (.any #[.hasType .artifact, .hasType .instant, .hasType .sorcery])
          limit := .onceEachTurn
          effect := { body := .stack (.counterStack .triggerSubject) } }
      ]
    }
  | .sheoldredTheApocalypse => {
      name := "Sheoldred, the Apocalypse"
      manaCost := ManaCost.ofGenericAndColors 2 [.black, .black]
      supertypes := #[.legendary]
      types := #[.creature]
      subtypes := #[.phyrexian, subtypeNamed "Praetor" .avatar]
      isToken := true
      power := some (.fixed 4)
      toughness := some (.fixed 5)
      keywords := #[Keyword.deathtouch]
      triggeredAbilities := #[
        { word := .whenever
          pattern := .drawCard .you
          effect := { body := .life (.gain .you (.const 2)) } },
        { word := .whenever
          pattern := .drawCard .opponent
          effect := { body := .life (.lose (.triggerPlayer .actor) (.const 2)) } }
      ]
    }
  | .urabraskHereticPraetor => {
      name := "Urabrask, Heretic Praetor"
      manaCost := ManaCost.ofGenericAndColors 3 [.red, .red]
      supertypes := #[.legendary]
      types := #[.creature]
      subtypes := #[.phyrexian, subtypeNamed "Praetor" .avatar]
      isToken := true
      power := some (.fixed 4)
      toughness := some (.fixed 4)
      keywords := #[Keyword.haste]
      triggeredAbilities := #[{
        word := .at
        pattern := .stepBegins .upkeep (.player .you)
        effect := {
          body := .moveZone (.topOfLibrary .you (.const 1)) .exile .exile
            { grantPlayPerm? := some { duration := .untilEndOfTurn, landsAllowed := true } }
        }
      }]
    }
  | .vorinclexMonstrousRaider => {
      name := "Vorinclex, Monstrous Raider"
      manaCost := ManaCost.ofGenericAndColors 4 [.green, .green]
      supertypes := #[.legendary]
      types := #[.creature]
      subtypes := #[.phyrexian, subtypeNamed "Praetor" .avatar]
      isToken := true
      power := some (.fixed 6)
      toughness := some (.fixed 6)
      keywords := #[Keyword.trample, Keyword.haste]
      staticAbilities := #[
        .replacement none (.modifyCountersPut { zones := .battlefield, pred := .anyObject } none (some .you) 0 2 false 1 true),
        .replacement none (.modifyCountersPut { zones := .battlefield, pred := .anyObject } none (some .opponent) 0 1 false 2 true)
      ]
    }
  | .ebonPraetor => {
      name := "Ebon Praetor"
      manaCost := ManaCost.ofGenericAndColors 4 [.black, .black]
      types := #[.creature]
      subtypes := #[.avatar, subtypeNamed "Praetor" .avatar]
      isToken := true
      power := some (.fixed 5)
      toughness := some (.fixed 5)
      keywords := #[Keyword.firstStrike, Keyword.trample]
      triggeredAbilities := #[{
        word := .at
        pattern := .stepBegins .upkeep (.player .you)
        effect := { body := .permanent (.modifyCounters (.put .minusOneMinusOne (.const 2)) .this) }
      }]
    }
  | .tarmogoyf => {
      name := "Tarmogoyf"
      manaCost := ManaCost.ofGenericAndColors 1 [.green]
      types := #[.creature]
      subtypes := #[subtypeNamed "Lhurgoyf" .beast]
      isToken := true
      power := some (.star 0)
      toughness := some (.star 1)
      staticAbilities := #[
        .characteristicDefining (.setPT
          (some (.cardTypeCount (.inZones .anyGraveyard .isCard)))
          (some (.binary .add (.cardTypeCount (.inZones .anyGraveyard .isCard)) (.const 1))))
      ]
    }
  | .spellgorgerWeird => {
      name := "Spellgorger Weird"
      manaCost := ManaCost.ofGenericAndColors 2 [.red]
      types := #[.creature]
      subtypes := #[subtypeNamed "Weird" .elemental]
      isToken := true
      power := some (.fixed 2)
      toughness := some (.fixed 2)
      triggeredAbilities := #[{
        word := .whenever
        pattern := .castSpell .you (.not (.hasType .creature))
        effect := { body := .permanent (.modifyCounters (.put .plusOnePlusOne (.const 1)) .this) }
      }]
    }

end NamedCardToken

namespace NamedConjuredCard

def all : Array NamedConjuredCard := #[
  .moxRuby, .moxEmerald, .moxPearl, .moxSapphire, .moxJet,
  .ancestralRecall, .blackLotus, .timetwister, .timeWalk,
  .fblthpTheLost, .stabWound, .foodFight, .chitterspitter,
  .sigardianEvangel, .bloodArtist, .lightningBolt, .midnightClock,
  .deathOfAThousandStings, .lethalSting, .stingingShot, .gunk
]

def powerNine : Array NamedConjuredCard := #[
  .ancestralRecall, .blackLotus, .moxEmerald, .moxJet, .moxPearl,
  .moxRuby, .moxSapphire, .timeWalk, .timetwister
]

/-- Printed Oracle characteristics of a conjured non-token card (`isToken := false`),
matching official Gatherer Oracle text for all 13 cards conjured by MBA. -/
def toCardDef : NamedConjuredCard → CardDef
  | .moxRuby => {
      name := "Mox Ruby"
      manaCost := ManaCost.zero
      types := #[.artifact]
      activatedAbilities := #[{
        cost := CostSpec.ofItem .tapSelf
        effect := { body := .player (.addMana .you { spec := .sequence #[(.colored .red, .const 1)] }) }
      }]
    }
  | .moxEmerald => {
      name := "Mox Emerald"
      manaCost := ManaCost.zero
      types := #[.artifact]
      activatedAbilities := #[{
        cost := CostSpec.ofItem .tapSelf
        effect := { body := .player (.addMana .you { spec := .sequence #[(.colored .green, .const 1)] }) }
      }]
    }
  | .moxPearl => {
      name := "Mox Pearl"
      manaCost := ManaCost.zero
      types := #[.artifact]
      activatedAbilities := #[{
        cost := CostSpec.ofItem .tapSelf
        effect := { body := .player (.addMana .you { spec := .sequence #[(.colored .white, .const 1)] }) }
      }]
    }
  | .moxSapphire => {
      name := "Mox Sapphire"
      manaCost := ManaCost.zero
      types := #[.artifact]
      activatedAbilities := #[{
        cost := CostSpec.ofItem .tapSelf
        effect := { body := .player (.addMana .you { spec := .sequence #[(.colored .blue, .const 1)] }) }
      }]
    }
  | .moxJet => {
      name := "Mox Jet"
      manaCost := ManaCost.zero
      types := #[.artifact]
      activatedAbilities := #[{
        cost := CostSpec.ofItem .tapSelf
        effect := { body := .player (.addMana .you { spec := .sequence #[(.colored .black, .const 1)] }) }
      }]
    }
  | .ancestralRecall => {
      name := "Ancestral Recall"
      manaCost := ManaCost.ofGenericAndColors 0 [.blue]
      types := #[.instant]
      spellAbility := some {
        effect := {
          targets := TargetSpec.player
          body := .player (.drawCards (.target 0) (.const 3))
        }
      }
    }
  | .blackLotus => {
      name := "Black Lotus"
      manaCost := ManaCost.zero
      types := #[.artifact]
      activatedAbilities := #[{
        cost := CostSpec.ofItems #[.tapSelf, .sacrifice (.exact 1) .self]
        effect := {
          body := .player (.addMana .you { spec := .oneOf .anyColor (.const 3) })
        }
      }]
    }
  | .timetwister => {
      name := "Timetwister"
      manaCost := ManaCost.ofGenericAndColors 2 [.blue]
      types := #[.sorcery]
      spellAbility := some {
        effect := {
          body := .seq #[
            .forEach (.eachPlayer .any) ⟨0⟩
              (.moveZone
                (.inZones { zones := #[.hand, .graveyard], owner := .ofPlayer (.stepPlayers ⟨0⟩) } .anyObject)
                (.library .owner .shuffledIn false) .shuffleIntoLibrary {}),
            .player (.drawCards (.matching .anyPlayer .any) (.const 7))
          ]
        }
      }
    }
  | .timeWalk => {
      name := "Time Walk"
      manaCost := ManaCost.ofGenericAndColors 1 [.blue]
      types := #[.sorcery]
      spellAbility := some {
        effect := {
          body := .turn (.extraTurn .you none)
        }
      }
    }
  | .fblthpTheLost => {
      name := "Fblthp, the Lost"
      manaCost := ManaCost.ofGenericAndColors 1 [.blue]
      supertypes := #[.legendary]
      types := #[.creature]
      subtypes := #[.homunculus]
      power := some (.fixed 1)
      toughness := some (.fixed 1)
      triggeredAbilities := #[
        {
          word := .when
          pattern := TriggerPattern.thisEnters
          effect := {
            body := .ifCond
              (.any #[
                .thisMatches (.history (.enteredFrom .library true)),
                .castPred (.castFrom .library .this true)
              ])
              (.player (.drawCards .you (.const 2)))
              (.player (.drawCards .you (.const 1)))
          }
        },
        {
          word := .when
          pattern := .becomesTarget (.object (.sameAs .this)) .any .spell
          effect := {
            body := .moveZone .this (.library .owner .shuffledIn false) .shuffleIntoLibrary {}
          }
        }
      ]
    }
  | .stabWound => {
      name := "Stab Wound"
      manaCost := ManaCost.ofGenericAndColors 2 [.black]
      types := #[.enchantment]
      subtypes := #[.aura]
      staticAbilities := #[
        .continuous none ObjectFilter.enchantedCreature (.modifyPT (.const (-2)) (.const (-2)))
      ]
      triggeredAbilities := #[{
        word := .at
        pattern := TriggerPattern.stepEnchantedControllerUpkeep
        effect := {
          body := .life (.lose (.controllerOf .attachedHost) (.const 2))
        }
      }]
    }
  | .foodFight => {
      name := "Food Fight"
      manaCost := ManaCost.ofGenericAndColors 1 [.red]
      types := #[.enchantment]
      staticAbilities := #[
        .continuous none
          { zones := .battlefield, pred := .all #[.hasType .artifact, .controlledBy .you] }
          (.grantActivated #[{
            cost := CostSpec.ofItems #[.mana (ManaCost.ofGeneric 2), .sacrifice (.exact 1) .self]
            effect := {
              targets := TargetSpec.anyTarget
              body := .damage (.deal .this (.targetSlot 0)
                (.binary .add (.const 1)
                  (.aggregate .count .one
                    (.inZones .battlefield
                      (.all #[.controlledBy .you, .named (.literal "Food Fight")])))))
            }
          }])
      ]
    }
  | .chitterspitter => {
      name := "Chitterspitter"
      manaCost := ManaCost.ofGenericAndColors 2 [.green]
      types := #[.artifact]
      activatedAbilities := #[{
        cost := CostSpec.ofItems #[.mana (ManaCost.ofGenericAndColors 0 [.green]), .tapSelf]
        effect := {
          body := .create (.tokens .you (.const 1)
            (TokenSpec.creature #[.squirrel] 1 1 (ColorSet.singleton .green)))
        }
      }]
      triggeredAbilities := #[{
        word := .at
        pattern := TriggerPattern.stepYourUpkeep
        effect := {
          body := .optional .you
            (some (CostSpec.ofItem (.sacrifice (.exact 1) (.filter (.isToken true)))))
            (.permanent (.modifyCounters (.put .acorn (.const 1)) .this))
            .noop
        }
      }]
      staticAbilities := #[
        .continuous none
          { zones := .battlefield, pred := .all #[.hasSubtype (.literal .squirrel), .controlledBy .you] }
          (.modifyPT (.counterCount (some .acorn) .this) (.counterCount (some .acorn) .this))
      ]
    }
  | .sigardianEvangel => {
      name := "Sigardian Evangel"
      manaCost := ManaCost.ofGenericAndColors 1 [.white]
      types := #[.creature]
      subtypes := #[.human, .cleric]
      power := some (.fixed 3)
      toughness := some (.fixed 1)
      triggeredAbilities := #[
        { word := .when
          pattern := TriggerPattern.thisEnters
          effect := {
            body := .bind ⟨0⟩
              (.create (.conjure .you (.const 1) (.namedCard .sigardianEvangel) (.hand .controller)))
              (.installEffect (.createDelayedTrigger {
                pattern := .stepEachEndStep
                duration := .untilEndOfTurn
                effect := { body := .moveZone (.stepObjects ⟨0⟩) .graveyard .discard {} }
              }))
          } },
        { word := .when
          pattern := TriggerPattern.thisEnters
          effect := {
            targets := TargetSpec.ofDomain (.object .battlefield (.not (.controlledBy .you)))
            body := .permanent (.setTapped (.target 0) true)
          } }
      ]
    }
  | .bloodArtist => {
      name := "Blood Artist"
      manaCost := ManaCost.ofGenericAndColors 1 [.black]
      types := #[.creature]
      subtypes := #[.vampire]
      power := some (.fixed 0)
      toughness := some (.fixed 1)
      triggeredAbilities := #[{
        word := .whenever
        pattern := .zoneChange (.any #[.sameAs .this, .hasType .creature])
          (.inZones .battlefield) (.inZones .anyGraveyard)
        effect := {
          targets := TargetSpec.player
          body := .seq #[
            .life (.lose (.target 0) (.const 1)),
            .life (.gain .you (.const 1))
          ]
        }
      }]
    }
  | .lightningBolt => {
      name := "Lightning Bolt"
      manaCost := ManaCost.ofGenericAndColors 0 [.red]
      types := #[.instant]
      spellAbility := some {
        effect := {
          targets := TargetSpec.anyTarget
          body := .damage (.deal .this (.targetSlot 0) (.const 3))
        }
      }
    }
  | .midnightClock => {
      name := "Midnight Clock"
      manaCost := ManaCost.ofGenericAndColors 2 [.blue]
      types := #[.artifact]
      activatedAbilities := #[
        { cost := CostSpec.tapOnly
          effect := { body := .player (.addMana .you { spec := .fixedOne (.colored .blue) }) } },
        { cost := CostSpec.ofMana (ManaCost.ofGenericAndColors 2 [.blue])
          effect := { body := .permanent (.modifyCounters (.put .hour (.const 1)) .this) } }
      ]
      triggeredAbilities := #[
        { word := .at
          pattern := .stepBegins .upkeep (.player .any)
          effect := { body := .permanent (.modifyCounters (.put .hour (.const 1)) .this) } },
        { word := .when
          pattern := .putCounters none (some .hour) (.sameAs .this)
          grouping := .counterThreshold .hour #[12]
          effect := {
            body := .seq #[
              .moveZone (.inZones { zones := #[.hand, .graveyard], owner := .matching .you } .anyObject)
                (.library .owner .shuffledIn false) .shuffleIntoLibrary {},
              .player (.drawCards .you (.const 7)),
              .moveZone .this .exile .exile {}
            ]
          } }
      ]
    }
  | .deathOfAThousandStings => {
      name := "Death of a Thousand Stings"
      manaCost := ManaCost.ofGenericAndColors 4 [.black]
      types := #[.instant]
      subtypes := #[.arcane]
      spellAbility := some {
        effect := {
          targets := TargetSpec.player
          body := .seq #[
            .life (.lose (.target 0) (.const 1)),
            .life (.gain .you (.const 1))
          ]
        }
      }
      triggeredAbilities := #[{
        word := .at
        pattern := .stepBegins .upkeep (.player .you)
        activeZones := #[.graveyard]
        interveningIf? := some (.exists (.inZones .battlefield (.all #[.hasType .creature, .controlledBy .you])))
        effect := { body := .moveZone .this (.hand .owner) .returnToHand {} }
      }]
    }
  | .lethalSting => {
      name := "Lethal Sting"
      manaCost := ManaCost.ofGenericAndColors 2 [.black]
      types := #[.sorcery]
      spellAbility := some {
        additionalCosts := #[{ cost := CostSpec.ofItem (.putCounters (.const 1) .minusOneMinusOne (.filter (.all #[.hasType .creature, .controlledBy .you]))) }]
        effect := {
          targets := TargetSpec.creature
          body := .moveZone (.target 0) .graveyard .destroy {}
        }
      }
    }
  | .stingingShot => {
      name := "Stinging Shot"
      manaCost := ManaCost.ofGenericAndColors 0 [.green]
      types := #[.instant]
      keywords := #[.cycling none (CostSpec.ofGeneric 2)]
      spellAbility := some {
        effect := {
          targets := TargetSpec.ofDomain (.object .battlefield (.all #[.hasType .creature, .hasKeyword (.simple .flying)]))
          body := .permanent (.modifyCounters (.put .minusOneMinusOne (.const 3)) (.target 0))
        }
      }
    }
  | .gunk => {
      name := "Gunk"
      types := #[.sorcery]
      keywords := #[.cycling none (CostSpec.ofGeneric 4)]
    }

end NamedConjuredCard

namespace ConjureSpec

/-- Resolve a `ConjureSpec` (with repeat count `count`) into the array of conjured `CardDef`s. -/
def toCardDefs (spec : ConjureSpec) (count : Nat := 1) : Array CardDef :=
  match spec with
  | .namedCard c => Array.replicate count c.toCardDef
  | .powerNine =>
    Id.run do
      let mut acc : Array CardDef := #[]
      for _ in [:count] do
        for c in NamedConjuredCard.powerNine do
          acc := acc.push c.toCardDef
      return acc
  | .randomOf cs =>
    match cs[0]? with
    | some c => Array.replicate count c.toCardDef
    | none => #[]

end ConjureSpec

namespace NamedCopyCard

def all : Array NamedCopyCard := #[
  .disenchant, .braingeyser, .terror, .shivanDragon, .regrowth, .blackLotus,
  .abruptDecay, .blightning, .bloodbraidElf, .lightningBolt,
  .lilianaOfTheVeil, .tarmogoyf, .emrakulThePromisedEnd, .colossalDreadmaw
]

/-- Printed Oracle characteristics of a CR 707.13 outside-the-game named copy card,
matching official Gatherer Oracle text. -/
def toCardDef : NamedCopyCard → CardDef
  | .disenchant => {
      name := "Disenchant"
      manaCost := ManaCost.ofGenericAndColors 1 [.white]
      types := #[.instant]
      spellAbility := some {
        effect := {
          targets := TargetSpec.ofDomain (.object .battlefield (.any #[.hasType .artifact, .hasType .enchantment]))
          body := .moveZone (.target 0) .graveyard .destroy {}
        }
      }
    }
  | .braingeyser => {
      name := "Braingeyser"
      manaCost := { symbols := #[.x, .colored .blue, .colored .blue] }
      types := #[.sorcery]
      spellAbility := some {
        effect := {
          targets := TargetSpec.player
          body := .player (.drawCards (.target 0) .chosenX)
        }
      }
    }
  | .terror => {
      name := "Terror"
      manaCost := ManaCost.ofGenericAndColors 1 [.black]
      types := #[.instant]
      spellAbility := some {
        effect := {
          targets := TargetSpec.ofDomain (.object .battlefield
            (.all #[.not (.hasType .artifact), .not (.hasColor (.literal .black)), .hasType .creature]))
          body := .moveZone (.target 0) .graveyard .destroy { cantBeRegenerated := true }
        }
      }
    }
  | .shivanDragon => {
      name := "Shivan Dragon"
      manaCost := ManaCost.ofGenericAndColors 4 [.red, .red]
      types := #[.creature]
      subtypes := #[.dragon]
      power := some (.fixed 5)
      toughness := some (.fixed 5)
      keywords := #[Keyword.flying]
      activatedAbilities := #[{
        cost := CostSpec.ofItem (.mana (ManaCost.ofGenericAndColors 0 [.red]))
        effect := {
          body := Instruction.pumpFixed .this 1 0
        }
      }]
    }
  | .regrowth => {
      name := "Regrowth"
      manaCost := ManaCost.ofGenericAndColors 1 [.green]
      types := #[.sorcery]
      spellAbility := some {
        effect := {
          targets := TargetSpec.ofDomain (.object .yourGraveyard (.isKind .card))
          body := .moveZone (.target 0) (.hand .owner) .returnToHand {}
        }
      }
    }
  | .blackLotus => NamedConjuredCard.blackLotus.toCardDef
  | .abruptDecay => {
      name := "Abrupt Decay"
      manaCost := ManaCost.ofGenericAndColors 0 [.black, .green]
      types := #[.instant]
      staticAbilities := #[.ruleModifying none (.play (.spellCantBeCountered none false))]
      spellAbility := some {
        effect := {
          targets := TargetSpec.ofDomain (.object .battlefield
            (.all #[.not (.hasType .land), .stat .manaValue .le (.const 3)]))
          body := .moveZone (.target 0) .graveyard .destroy {}
        }
      }
    }
  | .blightning => {
      name := "Blightning"
      manaCost := ManaCost.ofGenericAndColors 1 [.black, .red]
      types := #[.sorcery]
      spellAbility := some {
        effect := {
          targets := TargetSpec.ofDomain (.anyOf #[.player .any, .object .battlefield (.hasType .planeswalker)])
          body := .seq #[
            .damage (.deal .this (.targetSlot 0) (.const 3)),
            .moveZone (.inZones (.handOf (.targetOrController 0)) .anyObject) .graveyard .discard
              { choice? := some { chooser := .player (.targetOrController 0), count := .exact (.const 2) } }
          ]
        }
      }
    }
  | .bloodbraidElf => {
      name := "Bloodbraid Elf"
      manaCost := ManaCost.ofGenericAndColors 2 [.red, .green]
      types := #[.creature]
      subtypes := #[.elf, .berserker]
      power := some (.fixed 3)
      toughness := some (.fixed 2)
      keywords := #[Keyword.haste, Keyword.cascade]
    }
  | .lightningBolt => NamedConjuredCard.lightningBolt.toCardDef
  | .lilianaOfTheVeil => {
      name := "Liliana of the Veil"
      manaCost := ManaCost.ofGenericAndColors 1 [.black, .black]
      supertypes := #[.legendary]
      types := #[.planeswalker]
      subtypes := #[.liliana]
      loyalty := some 3
      activatedAbilities := #[
        { cost := CostSpec.ofItem (.loyalty (.plus 1))
          timing := .loyalty
          effect := {
            body := .forEach (.eachPlayer .any) ⟨0⟩
              (.moveZone (.inZones (.handOf (.stepPlayers ⟨0⟩)) .anyObject) .graveyard .discard
                { choice? := some { chooser := .player (.stepPlayers ⟨0⟩), count := .exact (.const 1) } })
          } },
        { cost := CostSpec.ofItem (.loyalty (.minus 2))
          timing := .loyalty
          effect := {
            targets := TargetSpec.player
            body := .moveZone (.inZones .battlefield (.all #[.hasType .creature, .controlledBy (.ofExpr (.target 0))]))
              .graveyard .sacrifice
              { choice? := some { chooser := .player (.target 0), count := .exact (.const 1) } }
          } },
        { cost := CostSpec.ofItem (.loyalty (.minus 6))
          timing := .loyalty
          effect := {
            targets := TargetSpec.player
            body := .player (.separatePermanentsAndSacrificePile (.target 0) .you)
          } }
      ]
    }
  | .tarmogoyf => {
      name := "Tarmogoyf"
      manaCost := ManaCost.ofGenericAndColors 1 [.green]
      types := #[.creature]
      subtypes := #[subtypeNamed "Lhurgoyf" .beast]
      power := some (.star 0)
      toughness := some (.star 1)
      staticAbilities := #[
        .characteristicDefining (.setPT
          (some (.cardTypeCount (.inZones .anyGraveyard .isCard)))
          (some (.binary .add (.cardTypeCount (.inZones .anyGraveyard .isCard)) (.const 1))))
      ]
    }
  | .emrakulThePromisedEnd => {
      name := "Emrakul, the Promised End"
      manaCost := ManaCost.ofGeneric 13
      supertypes := #[.legendary]
      types := #[.creature]
      subtypes := #[.eldrazi]
      power := some (.fixed 13)
      toughness := some (.fixed 13)
      keywords := #[Keyword.flying, Keyword.trample, .protection (.cardType .instant)]
      staticAbilities := #[
        .costModifier none .thisSpell (.reduceGeneric (.cardTypeCount (.inZones .yourGraveyard .isCard)))
      ]
      triggeredAbilities := #[{
        word := .when
        pattern := .castSpell .you (.sameAs .this)
        activeZones := #[.stack]
        effect := {
          targets := TargetSpec.opponent
          body := .installEffect (.applyRule (.untilNextTurnOf (.target 0)) (.player (.controlPlayer (.ofExpr (.target 0)) false true)))
        }
      }]
    }
  | .colossalDreadmaw => {
      name := "Colossal Dreadmaw"
      manaCost := ManaCost.ofGenericAndColors 4 [.green, .green]
      types := #[.creature]
      subtypes := #[.dinosaur]
      power := some (.fixed 6)
      toughness := some (.fixed 6)
      keywords := #[Keyword.trample]
    }

end NamedCopyCard

namespace NamedMeldCard

def all : Array NamedMeldCard := #[
  .ragnarokDivineDeliverance,
  .briselaVoiceOfNightmares,
  .chitteringHost,
  .hanweirTheWrithingTownship,
  .mishraLostToPhyrexia,
  .titaniaGaeaIncarnate,
  .urzaPlaneswalker
]

/-- The two physical front-face card names forming this meld pair (CR 701.42a / 713.1). -/
def frontFaceNames : NamedMeldCard → String × String
  | .ragnarokDivineDeliverance => ("Vanille, Cheerful l'Cie", "Fang, Fearless l'Cie")
  | .briselaVoiceOfNightmares => ("Bruna, the Fading Light", "Gisela, the Broken Blade")
  | .chitteringHost => ("Graf Rats", "Midnight Scavengers")
  | .hanweirTheWrithingTownship => ("Hanweir Battlements", "Hanweir Garrison")
  | .mishraLostToPhyrexia => ("Mishra, Claimed by Gix", "Phyrexian Dragon Engine")
  | .titaniaGaeaIncarnate => ("Titania, Voice of Gaea", "Argoth, Sanctum of Nature")
  | .urzaPlaneswalker => ("Urza, Lord Protector", "The Mightstone and Weakstone")

/-- Printed Oracle characteristics of a CR 701.42 / 713 combined melded back-face card. -/
def toCardDef : NamedMeldCard → CardDef
  | .ragnarokDivineDeliverance => {
      name := "Ragnarok, Divine Deliverance"
      colorIndicator := some { black := true, green := true }
      supertypes := #[.legendary]
      types := #[.creature]
      subtypes := #[.beast, .avatar]
      power := some (.fixed 7)
      toughness := some (.fixed 6)
      keywords := #[Keyword.reach, Keyword.vigilance, Keyword.menace, Keyword.trample, Keyword.haste]
      triggeredAbilities := #[{
        word := .when
        pattern := TriggerPattern.thisDies
        effect := {
          targets := {
            slots := #[
              { domain := .object .battlefield .anyObject },
              { domain := .object .yourGraveyard (.all #[.not (.hasSupertype .legendary), .isKind .permanentCard]) }
            ]
          }
          body := .seq #[
            .moveZone (.target 0) .graveyard .destroy {},
            .moveZone (.target 1) (.battlefield .controller) .put {}
          ]
        }
      }]
    }
  | .briselaVoiceOfNightmares => {
      name := "Brisela, Voice of Nightmares"
      supertypes := #[.legendary]
      types := #[.creature]
      subtypes := #[.eldrazi, .angel]
      power := some (.fixed 9)
      toughness := some (.fixed 10)
      keywords := #[Keyword.flying, Keyword.firstStrike, Keyword.vigilance, Keyword.lifelink]
      staticAbilities := #[
        .ruleModifying none (.player (.cantCastSpells .opponent (.stat .manaValue .le (.const 3))))
      ]
    }
  | .chitteringHost => {
      name := "Chittering Host"
      types := #[.creature]
      subtypes := #[.eldrazi, .horror]
      power := some (.fixed 5)
      toughness := some (.fixed 6)
      keywords := #[Keyword.haste, Keyword.menace]
      triggeredAbilities := #[{
        word := .when
        pattern := TriggerPattern.thisEnters
        effect := {
          body := .installEffect (.applyContinuous .untilEndOfTurn
            (.inZones .battlefield (.all #[.otherThan .this, .hasType .creature, .controlledBy .you]))
            (.all #[.modifyPT (.const 1) (.const 0), .grantKeywords #[Keyword.menace]]))
        }
      }]
    }
  | .hanweirTheWrithingTownship => {
      name := "Hanweir, the Writhing Township"
      supertypes := #[.legendary]
      types := #[.creature]
      subtypes := #[.eldrazi, .ooze]
      power := some (.fixed 7)
      toughness := some (.fixed 4)
      keywords := #[Keyword.trample, Keyword.haste]
      triggeredAbilities := #[{
        word := .whenever
        pattern := .attacks (.sameAs .this)
        effect := {
          body := .create (.tokens .you (.const 2)
            (TokenSpec.creature #[.eldrazi, .horror] 3 2 ColorSet.empty)
            { tapped := true, attacking := true })
        }
      }]
    }
  | .mishraLostToPhyrexia => {
      name := "Mishra, Lost to Phyrexia"
      colorIndicator := some { black := true, red := true }
      supertypes := #[.legendary]
      types := #[.artifact, .creature]
      subtypes := #[.phyrexian, .artificer]
      power := some (.fixed 9)
      toughness := some (.fixed 9)
      triggeredAbilities := #[{
        word := .whenever
        pattern := .or TriggerPattern.thisEnters (.attacks (.sameAs .this))
        effect := {
          body := .chooseModes {
            minModes := .const 3
            maxModes := .const 3
            modes := #[
              { targets := TargetSpec.opponent
                body := .moveZone (.inZones (.handOf (.target 0)) .anyObject) .graveyard .discard
                  { choice? := some { chooser := .player (.target 0), count := .exact (.const 2) } } },
              { targets := TargetSpec.anyTarget
                body := .damage (.deal .this (.targetSlot 0) (.const 3)) },
              { targets := TargetSpec.ofDomain (.object .battlefield (.any #[.hasType .artifact, .hasType .planeswalker]))
                body := .moveZone (.target 0) .graveyard .destroy {} },
              { body := .installEffect (.applyContinuous .untilEndOfTurn
                  (.inZones .battlefield (.all #[.hasType .creature, .controlledBy .you]))
                  (.grantKeywords #[Keyword.menace, Keyword.trample])) },
              { body := .installEffect (.applyContinuous .untilEndOfTurn
                  (.inZones .battlefield (.all #[.hasType .creature, .not (.controlledBy .you)]))
                  (.modifyPT (.const (-1)) (.const (-1)))) },
              { body := .create (.tokens .you (.const 2) TokenSpec.powerstone { tapped := true }) }
            ]
          }
        }
      }]
    }
  | .titaniaGaeaIncarnate => {
      name := "Titania, Gaea Incarnate"
      colorIndicator := some { green := true }
      supertypes := #[.legendary]
      types := #[.creature]
      subtypes := #[.elemental, .avatar]
      power := some (.star 0)
      toughness := some (.star 0)
      keywords := #[Keyword.reach, Keyword.vigilance, Keyword.trample, Keyword.haste]
      staticAbilities := #[
        .characteristicDefining (.setPT
          (some (.aggregate .count .one (.inZones .battlefield (.all #[.hasType .land, .controlledBy .you]))))
          (some (.aggregate .count .one (.inZones .battlefield (.all #[.hasType .land, .controlledBy .you])))))
      ]
      triggeredAbilities := #[{
        word := .when
        pattern := TriggerPattern.thisEnters
        effect := {
          body := .moveZone (.inZones .yourGraveyard (.all #[.hasType .land, .isKind .card]))
            (.battlefield .controller) .put { tapped := true }
        }
      }]
      activatedAbilities := #[{
        cost := CostSpec.ofMana (ManaCost.ofGenericAndColors 3 [.green])
        effect := {
          targets := TargetSpec.ofDomain (.object .battlefield (.all #[.hasType .land, .controlledBy .you]))
          body := .seq #[
            .permanent (.modifyCounters (.put .plusOnePlusOne (.const 4)) (.target 0)),
            .installEffect (.applyContinuous .indefinite (.target 0)
              (.all #[
                .modifyTypes { mode := .add, types := #[.creature], subtypes := #[.elemental] },
                .setBasePT (some (.const 0)) (some (.const 0)),
                .grantKeywords #[Keyword.haste]
              ]))
          ]
        }
      }]
    }
  | .urzaPlaneswalker => {
      name := "Urza, Planeswalker"
      colorIndicator := some { white := true, blue := true }
      supertypes := #[.legendary]
      types := #[.planeswalker]
      subtypes := #[.urza]
      loyalty := some 7
      staticAbilities := #[
        .ruleModifying none (.player (.extraAbilityActivation .loyalty
          { zones := .battlefield, pred := .sameAs .this } 2 true))
      ]
      activatedAbilities := #[
        { cost := CostSpec.ofItem (.loyalty (.plus 2))
          timing := .loyalty
          effect := {
            body := .seq #[
              .installEffect (.applyRule .untilEndOfTurn
                (.costMod (.spells .you (.any #[.hasType .artifact, .hasType .instant, .hasType .sorcery]))
                  (.reduceGeneric (.const 2)))),
              .life (.gain .you (.const 2))
            ]
          } },
        { cost := CostSpec.ofItem (.loyalty (.plus 1))
          timing := .loyalty
          effect := {
            body := .seq #[
              .player (.drawCards .you (.const 2)),
              .moveZone (.inZones (.handOf .you) .anyObject) .graveyard .discard
                { choice? := some { chooser := .player .you, count := .exact (.const 1) } }
            ]
          } },
        { cost := CostSpec.ofItem (.loyalty .zero)
          timing := .loyalty
          effect := {
            body := .create (.tokens .you (.const 2)
              (.custom { types := #[.artifact, .creature], subtypes := #[.soldier],
                         colors := ColorSet.empty, power? := some (.const 1), toughness? := some (.const 1),
                         abilities := #[] }) {})
          } },
        { cost := CostSpec.ofItem (.loyalty (.minus 3))
          timing := .loyalty
          effect := {
            targets := TargetSpec.ofDomain (.object .battlefield (.not (.hasType .land)))
            body := .moveZone (.target 0) .exile .exile {}
          } },
        { cost := CostSpec.ofItem (.loyalty (.minus 10))
          timing := .loyalty
          effect := {
            body := .seq #[
              .installEffect (.applyContinuous .untilEndOfTurn
                (.inZones .battlefield (.all #[.any #[.hasType .artifact, .hasType .planeswalker], .controlledBy .you]))
                (.grantKeywords #[Keyword.indestructible])),
              .moveZone (.inZones .battlefield (.not (.hasType .land))) .graveyard .destroy {}
            ]
          } }
      ]
    }

end NamedMeldCard

end Mtg.Engine
