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

end NamedCardToken

namespace NamedConjuredCard

def all : Array NamedConjuredCard := #[
  .moxRuby, .moxEmerald, .moxPearl, .moxSapphire, .moxJet,
  .ancestralRecall, .blackLotus, .timetwister, .timeWalk,
  .fblthpTheLost, .stabWound, .foodFight, .chitterspitter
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

end ConjureSpec

namespace NamedCopyCard

def all : Array NamedCopyCard := #[
  .disenchant, .braingeyser, .terror, .shivanDragon, .regrowth, .blackLotus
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

end NamedCopyCard

namespace NamedMeldCard

def all : Array NamedMeldCard := #[
  .ragnarokDivineDeliverance,
  .briselaVoiceOfNightmares,
  .chitteringHost,
  .hanweirTheWrithingTownship
]

/-- The two physical front-face card names forming this meld pair (CR 701.42a / 713.1). -/
def frontFaceNames : NamedMeldCard → String × String
  | .ragnarokDivineDeliverance => ("Vanille, Cheerful l'Cie", "Fang, Fearless l'Cie")
  | .briselaVoiceOfNightmares => ("Bruna, the Fading Light", "Gisela, the Broken Blade")
  | .chitteringHost => ("Graf Rats", "Midnight Scavengers")
  | .hanweirTheWrithingTownship => ("Hanweir Battlements", "Hanweir Garrison")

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

end NamedMeldCard

end Mtg.Engine
