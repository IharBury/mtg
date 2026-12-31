import Mtg.Engine.Catalog
import Mtg.Engine.Catalog.TheBrothersWarCommander
import Mtg.Engine.Catalog.Foundations
import Mtg.Engine.Catalog.ModernHorizons3
import Mtg.Engine.Catalog.EdgeOfEternitiesCommander
import Mtg.Engine.Catalog.WildsOfEldraineEnchantingTales
import Mtg.Engine.Catalog.CommanderMasters
import Mtg.Engine.Deck
import Mtg.Engine.Game
import Mtg.Engine.Agent
import Mtg.Engine.OracleData
import Mtg.Engine.Tests.Common
import Mtg.Engine.Tests.RulingLookup

/-!
# The Brothers' War Commander (BRC) Oracle rulings table invariants & gameplay checks

Every official Gatherer judge ruling for *The Brothers' War Commander* (BRC) is
recorded in `uniqueOracleRulings` (318 unique comments across 109 ruled playable
cards / 351 card-ruling pairs: 86 new BRC rulings `16310–16395` plus 232 shared
with earlier sets). Full BRC catalog-to-ruling card-name coverage and
`modellingError?` checks run natively in `Mtg/OracleRoundtrip.lean`.

- **`Part1` (table invariants & verbatim ruling text checks)**: verifies
  `uniqueOracleRulingCount`, `uniqueBrcOracleRulingCount`, set tagging, and
  verbatim text via `checkRulingCommentsExact` for all 86 new BRC rulings
  (`16310–16395`).
- **`Part2` (live `Game` `#guard`s)**: executes live gameplay scenarios
  verifying the BRC cards and rulings: `Alela, Artful Provocateur`, `Armix,
  Filigree Thrasher`, `Ashnod the Uncaring`, `Audacious Reshapers`,
  `Blast-Furnace Hellkite`, `Chrome Courier`, `Cranial Plating`, `Digsite
  Engineer`, `Disciple of Caelus Nin`, `Farid, Enterprising Salvager`, `Geth,
  Lord of the Vault`, `Glint Raker`, `Kayla's Music Box`, `Lithoform Engine`,
  `Machine God's Effigy`, `March of Progress`, `Marionette Master`,
  `Mirrorworks`, `Mishra, Eminent One`, `Muzzio, Visionary Architect`,
  `Mycosynth Wellspring`, `Nihil Spellbomb`, `Rootpath Purifier`, `Sanwell,
  Avenger Ace`, `Servo Schematic`, `Sharuum the Hegemon`, `Silas Renn, Seeker
  Adept`, `Slobad, Goblin Tinkerer`, `Smelting Vat`, `Staff of Titania`,
  `Tawnos, Solemn Survivor`, `The Archimandrite`, `The Brothers' War`, `Wire
  Surgeons`, `Wondrous Crucible`, and `Wreck Hunter`.
-/

namespace Mtg.Engine.BrcRulingTests.Part1
open Mtg.Engine

#guard uniqueOracleRulingCount == 16395
#guard uniqueBrcOracleRulingCount == 318
#guard uniqueBrcOracleRulings.all (fun r => (brcRuling r.id).id == r.id)
#guard uniqueBrcOracleRulings.all (fun r => r.sets.any (· == "brc"))
#guard (uniqueBrcOracleRulings.filter (fun r => r.id ≥ 16310)).size == 86

/-! ### Complete verbatim check for all 86 new BRC rulings (16310–16395) -/

#guard (checkRulingCommentsExact #[
  (16310, "\"Sacrificed to activate it\" means that a permanent was sacrificed to pay the ability's costs. Sacrificing an artifact, such as a Treasure token, to create mana that you used to pay an activation cost doesn't count."),
  (16311, "A spell that's both an artifact and an enchantment spell causes Alela's last ability to trigger only once."),
  (16312, "Alela's last ability resolves before the spell that caused it to trigger. It resolves even if that spell is countered."),
  (16313, "Any choices made when the spell or ability resolves won't have been made yet when it's copied. Any such choices will be made separately when the copy resolves. Most notably, if a triggered ability asks you to pay a cost (such as that of Leyline Tyrant), you pay that cost for the copy if you wish to have it paid."),
  (16314, "Any continuous effects with a \"for as long as\" duration, such as that of Vodalian Mindsinger, ignore phased-out objects. Any such effects will expire if their conditions are no longer met after ignoring the phased-out objects."),
  (16315, "Any enters-the-battlefield abilities of the copied artifact creature will trigger when the token enters the battlefield. Any \"as [this creature] enters the battlefield\" or \"[this creature] enters the battlefield with\" abilities of the chosen creature will also work."),
  (16316, "Any enters-the-battlefield abilities of the copied creature will trigger when Machine God's Effigy enters the battlefield. Any \"as [this creature] enters the battlefield\" or \"[this creature] enters the battlefield with\" abilities of the chosen creature will also work. Note that some of these effects may function correctly only if it is a creature, and will not do anything productive since the copy is an artifact, not a creature."),
  (16317, "Any enters-the-battlefield abilities of the token you create will trigger when it enters the battlefield. Any \"as [this permanent] enters the battlefield\" or \"[this permanent] enters the battlefield with\" abilities of the copied token or card will also work."),
  (16318, "Armix's ability goes on the stack without a target. While that ability is resolving, you may discard a card. If you do, a second ability triggers and you pick one target to get -X/-X. This is different from abilities that say \"If you do . . .\" in that players may cast spells and activate abilities after you've discarded a card but before the creature gets -X/-X."),
  (16319, "Artifact tokens that are sacrificed or destroyed are put into their owner's graveyard before ceasing to exist. If you controlled the token, Marionette Master's last ability will trigger."),
  (16320, "As the token is created, it checks the printed values of the artifact it's copying, as well as any copy effects that have been applied to it."),
  (16321, "Being basic doesn't grant any abilities to a land that it didn't already have, and doesn't remove any card types, subtypes, or supertypes. For example, a land card that is legendary will be both basic and legendary while on the battlefield or in your library."),
  (16322, "Blast-Furnace Hellkite's last ability applies to any creature that is attacking one of your opponents, even if another opponent controls that creature."),
  (16323, "Casting the card causes it to leave your graveyard and become a new object. You can't cast it multiple times."),
  (16324, "Cranial Plating is counted by its own ability, so it gives at least +1/+0."),
  (16325, "Cranial Plating's first activated ability is similar to an equip ability, but it's not an equip ability. Most importantly, it can be activated any time you could cast an instant, even during another player's turn."),
  (16326, "Damage wears off simultaneously with this effect ending, so it does save an artifact creature from lethal damage."),
  (16327, "Each time the ability triggers, you can pay {2} only one time to get one token."),
  (16328, "Each token copies exactly what was printed on the original artifact creature and nothing more (unless that creature is copying something else or is a token; see below. It doesn't copy whether that creature is tapped or untapped, whether it has any counters on it or Auras attached to it, or any non-copy effects that have changed its power, toughness, types, color, and so on."),
  (16329, "Except for its types and non-artifact subtypes, Machine God's Effigy copies exactly what was printed on the original creature and nothing more (unless that creature is copying something else or is a token; see below), and it will have \"{T}:Add {U}.\" It doesn't copy whether that creature is tapped or untapped, whether it has any counters on it or Auras attached to it, or any non-copy effects that have changed its types, color, and so on."),
  (16330, "Except for name, power, toughness, and types, the token copies exactly what was printed on the original permanent and nothing else (unless that permanent is copying something else or it is a token; see below). It doesn't copy whether that permanent is tapped or untapped, whether it has any counters on it or Auras attached to it, and so on."),
  (16331, "For both abilities, if a token is created copying a token or card with {X} in its mana cost, X is 0."),
  (16332, "Forest is a land subtype. Dryad is a creature subtype. If an effect causes the token to have a different land subtype, that won't affect its creature subtypes (or color), and vice versa."),
  (16333, "If Disciple of Caelus Nin itself phases out, other phased out permanents can phase back in normally while it is phased out. During its controller's untap step, Caelus Nin and all other phased out permanents that player controls phase in at the same time."),
  (16334, "If Machine God's Effigy copies a Saga that has become a creature due to an effect, it will have that Saga's chapter abilities, but it won't get a lore counter every turn because it isn't itself a Saga since its only card type is artifact. Unless it has the read ahead ability found on some Saga cards in the Dominaria United set, it also won't enter the battlefield with any counters. If you do find a way to put lore counters on it, the appropriate ability or abilities will trigger. It will not be sacrificed after it has lore counters equal to its final chapter number."),
  (16335, "If Machine God's Effigy copies a land with a basic land type that has become a creature due to an effect, it will not have any mana abilities that land had due to its land types (it will have the one it gives itself, though). For example, if a basic Forest became a creature due to some effect, and Machine God's Effigy entered the battlefield as a copy of it, it would be a basic artifact named Forest and have \"{T}: Add {U},\" but not the intrinsic ability \"{T}: Add {G}.\""),
  (16336, "If Machine God's Effigy copies a planeswalker that became a creature due to an effect, Machine God's Effigy will have that planeswalker's loyalty abilities but its only card type is artifact (it will still be legendary in most cases). Because it isn't a planeswalker itself, it won't enter the battlefield with any loyalty counters, but it also won't die because due to not having any. Similarly, it can't be attacked and damage can't be dealt to it. You may activate only one loyalty ability of that permanent per turn. If it later becomes a creature and damage is dealt to it, that damage won't remove any loyalty counters."),
  (16337, "If Machine God's Effigy somehow enters the battlefield at the same time as another creature, it can't become a copy of that creature. You may choose only a creature that's already on the battlefield."),
  (16338, "If Marionette Master and an artifact you control are put into a graveyard at the same time, Marionette Master's ability triggers."),
  (16339, "If Marionette Master's power is negative, the target opponent doesn't lose (or gain) life."),
  (16340, "If Sanwell, Avenger Ace is somehow an artifact creature, its first ability will see itself while it is attacking."),
  (16341, "If Sharuum the Hegemon is put into your graveyard as a state-based action immediately after Sharuum the Hegemon enters the battlefield (most likely due to the \"legend rule\") it can be the artifact card targeted by its own ability."),
  (16342, "If an artifact on the battlefield has an {X} in its mana cost, that X is 0."),
  (16343, "If an artifact revealed this way has an {X} is its mana cost, X is 0."),
  (16344, "If an effect causes a permanent to phase out \"until\" some event occurs, and that event occurs while Disciple of Caelus Nin is still on the battlefield, the phased out permanent stays phased out forever."),
  (16345, "If an effect stops a token from attacking a specific player, that token can attack any player or planeswalker, or not attack at all. If the effect stops the token from attacking a specific player unless a cost is paid, you don't have to pay that cost unless you want to attack that player."),
  (16346, "If the artifact that caused Mirrorworks's ability to trigger has already left the battlefield by the time the ability resolves, you can still pay {2}. If you do, you'll still put a token onto the battlefield. That token has the copiable values of the characteristics of that nontoken artifact as it last existed on the battlefield."),
  (16347, "If the chosen artifact creature is copying something else, then the token enters the battlefield as whatever the chosen creature is copying."),
  (16348, "If the chosen artifact creature is itself a token, the token March of Progress creates copies the original characteristics of that token as stated by the effect that created that token."),
  (16349, "If the chosen creature is a token, Machine God's Effigy copies the original characteristics of that token as stated by the effect that created the token, plus the listed exceptions. Machine God's Effigy is not a token, even when copying one."),
  (16350, "If the chosen creature is copying something else, then Machine God's Effigy enters the battlefield as whatever the chosen creature is copying (with the listed exceptions)."),
  (16351, "If the copied artifact creature has {X} in its mana cost, X is 0."),
  (16352, "If the copied permanent is a token, the new token that's created copies the original characteristics of that token as stated by the effect that created that token (with the listed exceptions)."),
  (16353, "If the copy has {X} in its mana cost, you must choose 0 as the value of X."),
  (16354, "If the discarded card is an artifact card, it will be counted as you determine the value of X, provided it's still in the graveyard or, optimistically, on the battlefield under your control at that time."),
  (16355, "If the original token is copying something else, the token you create will use the copiable values of the original token. In most cases, it will be a copy of whatever the original token is copying."),
  (16356, "If the spell or ability has damage divided as it was put onto the stack, the division can't be changed, although the targets receiving that damage still can. The same is true of spells and abilities that distribute counters."),
  (16357, "If the spell or ability that's copied is modal (that is, it says \"Choose one —\" or the like), the copy will have the same mode. A different mode can't be chosen. This doesn't apply to copying a permanent spell with a modal enters-the-battlefield triggered ability, but it does apply to copying that ability."),
  (16358, "If you choose not to cast a spell this way, it goes to the bottom of the library with the other exiled cards. You can't wait and cast it later."),
  (16359, "If you don't cast the card, it remains in your graveyard."),
  (16360, "If you don't cast the copy (perhaps because there are no legal targets available or you don't want to), the copy will cease to exist."),
  (16361, "In a multiplayer game, if a player leaves the game, all cards that player owns leave as well. If you leave the game, any spells and/or permanents you control from Geth's last ability are exiled."),
  (16362, "Lands that become basic are no longer nonbasic lands. This may change what effects can apply to them. For example, if an opponent controls Blood Moon, an enchantment which says \"Nonbasic lands are Mountains,\" and you play Rootpath Purifier, Blood Moon can no longer apply to the lands you control because they are all basic."),
  (16363, "Lithoform Engine can copy any spell or ability on the stack, not just one with targets. If a permanent spell is copied, new targets can't be chosen for it, if it has any (perhaps because it's an Aura or a mutating creature spell)."),
  (16364, "Lithoform Engine's first ability targets an activated or triggered ability that is on the stack and creates another instance of that ability on the stack. It doesn't cause any object to gain an ability."),
  (16365, "Machine God's Effigy will not copy any types (such as creature or enchantment) or non-artifact subtypes (such as Phyrexian or Elf) that creature had, but it will copy any supertypes, such as legendary, and artifact subtypes (such as Treasure or Vehicle). It also has the same name, so if you copy a legendary creature you control, you will need to choose one of them to put in your graveyard due to the legend rule."),
  (16366, "No other player may look at the face-down cards you own exiled with Kayla's Music Box, even if another player takes control of it."),
  (16367, "Notably, becoming basic also doesn't grant any of the basic land types. If an effect instructs you to search your library for a basic land while you control Rootpath Purifier, you may search for any land card in your library. However, if an effect instructs you to search your library for a card with a basic land type, you must search for a land that is a Plains, Island, Swamp, Mountain, or Forest, regardless of whether or not the land is basic."),
  (16368, "Servo Schematic's ability doesn't allow you to sacrifice it whenever you'd like. You must find another way to get Servo Schematic into the graveyard."),
  (16369, "Silas Renn doesn't change when you can cast the target artifact card. For example, if you target an artifact card without flash, you can cast it only during your main phase when the stack is empty."),
  (16370, "Since The Archimandrite's activated ability doesn't have a tap symbol in its cost, you can tap creatures that haven't been under your control since your most recent turn began (including The Archimandrite itself) to pay the cost."),
  (16371, "The ability of Machine God's Effigy doesn't target the creature."),
  (16372, "The ability will trigger when Mycosynth Wellspring is put into a graveyard from the battlefield, even if the ability that triggered when it entered hasn't resolved yet."),
  (16373, "The amount of life lost is determined as Marionette Master's last ability resolves. If Marionette Master is no longer on the battlefield, use its power as it last existed on the battlefield to determine how much life is lost."),
  (16374, "The card remains exiled no matter what happens to the copy."),
  (16375, "The copiable values of the token's characteristics are the same as the copiable values of the characteristics of the artifact it's copying."),
  (16376, "The copy is created on the stack, so it's not \"cast\" or \"activated.\" Creating the copy won't cause abilities that trigger when a player casts a spell or activates an ability to trigger. Abilities that say that a triggered ability triggers additional times won't apply to copying a triggered ability."),
  (16377, "The copy will have the same targets as the spell or ability it's copying unless you choose new ones. You may change any number of the targets, including all of them or none of them. If, for one of the targets, you can't choose a new legal target, then it remains unchanged (even if the current target is illegal)."),
  (16378, "The copy will resolve before the original spell or ability does."),
  (16379, "The last ability means that no permanents phase in under any player's control as long as Disciple of Caelus Nin is on the battlefield. This includes permanents that phase out in ways other than the first ability, and even permanents that are phased out already when it enters the battlefield. Once it leaves the battlefield, each phased out permanent will phase in normally during its controller's untap step, with one exception (see below)."),
  (16380, "The source of the copy from Lithoform Engine's first ability is the same as the source of the original ability."),
  (16381, "The target card must have mana value exactly X. You can't overpay to have the player mill more cards."),
  (16382, "The token gets created before the artifact spell that triggered its creation resolves. Fortunately, the token counts itself, so it's at least 1/1."),
  (16383, "The token that a resolving copy of a spell becomes isn't said to have been \"created.\""),
  (16384, "The token you create with the first ability copies the original characteristics of the token it's copying as stated by the effect that created that token. The newly created token doesn't copy whether the original token is tapped or untapped, whether it has any counters on it, whether it has any Auras and/or Equipment attached to it, or any non-copy effects that changed its power, toughness, types, color, and so on."),
  (16385, "The token's name is Scrap, and it has no abilities."),
  (16386, "The value of X is determined as the ability resolves. If, at that time, you control no artifacts, you won't look at any cards."),
  (16387, "The value of X is determined only as Armix's ability resolves. Once that happens, the value of X won't change later in the turn, even if the number of artifacts in your graveyard and under your control changes."),
  (16388, "When you cast a spell with offering by sacrificing a permanent, generic mana in the sacrificed permanent's mana cost reduces only generic mana in the spell's total cost. Colored and colorless mana in the sacrificed permanent's mana cost reduces mana of the same type in spell's total cost, and any excess reduces the spell's total cost by that much generic mana. The total cost of the spell can't be reduced to less than {0}."),
  (16389, "While resolving Armix's ability, you can't discard more than one card to give more than one creature -X/-X."),
  (16390, "You can't choose to pay any alternative or additional costs for the copy. However, effects based on any alternative or additional costs that were paid for the original spell are copied as though those same costs were paid for the copy. Most notably, if the original spell was kicked, the copy is kicked."),
  (16391, "You can't gain negative amounts of life. If you have fewer than four cards in hand as the first ability resolves, you won't gain any life, but you won't lose any life either."),
  (16392, "You may activate Nihil Spellbomb's first ability targeting any player, even one whose graveyard has no cards in it."),
  (16393, "You may cast that card this turn even if Silas Renn leaves the battlefield."),
  (16394, "You must pay all costs for a spell cast using Sanwell's last ability."),
  (16395, "You pay the costs for the target artifact card if you cast it. You may pay alternative costs rather than the card's mana cost.")
]).isNone

end Mtg.Engine.BrcRulingTests.Part1

namespace Mtg.Engine.BrcRulingTests.Part2

open Mtg.Engine
open Mtg.Engine.Catalog
open Mtg.Engine.Tests
open Mtg.Engine.FraRulingTests

private def brcMain : Game :=
  emptyHand (emptyHand (skipTo started .precombatMain 40) ⟨0⟩) ⟨1⟩

private def brcMain3p : Game :=
  emptyHand (emptyHand (emptyHand (skipTo miniThreePlayer .precombatMain 60) ⟨0⟩) ⟨1⟩) ⟨2⟩

private def testBrcArtEnch : CardDef :=
  fromOracle [
    "Test Art Ench Brc",
    "{2}",
    "Artifact Enchantment"
  ]

private def testBrcRedArtifact : CardDef :=
  fromOracle [
    "Test Red Relic Brc",
    "{2}{R}{R}",
    "Artifact"
  ]

private def testBrcBlueArtifact : CardDef :=
  fromOracle [
    "Test Blue Relic Brc",
    "{1}{U}{U}",
    "Artifact"
  ]

private def testBrcXArtifact : CardDef :=
  fromOracle [
    "Test X Artifact Brc",
    "{X}{X}",
    "Artifact Creature — Construct",
    "1/1"
  ]

private def testBrcHexproofArtCreature : CardDef :=
  fromOracle [
    "Test Hexproof Golem Brc",
    "{2}",
    "Artifact Creature — Golem",
    "2/2",
    "Hexproof"
  ]

private def testBrcLegendLand : CardDef :=
  fromOracle [
    "Test Legend Land Brc",
    "Legendary Land",
    "{T}: Add {C}."
  ]

private def testBrcSearchForest : CardDef :=
  fromOracle [
    "Test Search Forest Brc",
    "{G}",
    "Sorcery",
    "Search your library for a Forest card, put it into your hand, then shuffle."
  ]

private def testBrcAnimatePerm : CardDef :=
  fromOracle [
    "Test Animate Perm Brc",
    "{G}",
    "Sorcery",
    "Target permanent becomes a 3/3 creature in addition to its other types until end of turn."
  ]

private def testBrcPlaneswalker : CardDef :=
  fromOracle [
    "Test Walker Brc",
    "{3}{U}",
    "Legendary Planeswalker — Jace",
    "Loyalty: 3",
    "+1: Draw a card."
  ]

private def testBrcArtifactCreature2 : CardDef :=
  fromOracle [
    "Test Art Bot Brc",
    "{2}{B}",
    "Artifact Creature — Construct",
    "2/2"
  ]

private def testBrcPhaseUntilLeaves : CardDef :=
  fromOracle [
    "Test Phase Jail Brc",
    "{2}{W}",
    "Enchantment",
    "When this enchantment enters, target creature phases out until this enchantment leaves the battlefield."
  ]

private def testBrcTokenDoubler : CardDef :=
  fromOracle [
    "Test Token Watcher Brc",
    "{2}",
    "Artifact",
    "Whenever you create a token, you gain 1 life."
  ]

private def testBrcArtManaRock : CardDef :=
  fromOracle [
    "Test Mana Rock Brc",
    "{2}",
    "Artifact",
    "{T}: Add {R}{R}."
  ]

private def testBrcTreasureSac : CardDef :=
  fromOracle [
    "Test Treasure Brc",
    "{0}",
    "Artifact — Treasure",
    "{T}, Sacrifice this artifact: Add one mana of any color."
  ]

private def stepToChoiceBrc (g : Game) : Nat → Game
  | 0 => g
  | n + 1 =>
    match g.pending with
    | .resolutionChoice _ _ | .chooseReplacement _ _ | .chooseTargets _ | .chooseLegend _ _ _ => g
    | _ => stepToChoiceBrc (applyIdle g) n

private def advanceToNextTurnMainBrc (g : Game) (p : PlayerId) : Nat → Game
  | 0 => g
  | n + 1 =>
    let g1 := skipTo (skipTo g .end 60) .upkeep 40
    let g2 := skipTo g1 .precombatMain 40
    if g2.activePlayer == p then g2 else advanceToNextTurnMainBrc g2 p n

private def payIfNeededBrc (g : Game) (p : PlayerId) : Game :=
  match g.pending with
  | .activateManaAbilities _ => mustApply g p .pay
  | _ => g

/-! ### 1. Alela, Artful Provocateur (rulings 16311–16312) -/

#guard
  -- Artifact enchantment triggers Alela only once; Faerie token enters before spell resolves
  let g0 := withGreenMana (addToHand (addPermanent brcMain alelaArtfulProvocateur ⟨0⟩ ⟨0⟩) testBrcArtEnch ⟨0⟩) ⟨0⟩ 4
  let card := handCardNamed g0 ⟨0⟩ "Test Art Ench Brc"
  let g1 := mustApply (mustApply g0 ⟨0⟩ (.cast card.id)) ⟨0⟩ .pay
  let stackSize := g1.stack.size
  let g2 := passBoth g1 -- resolves Alela's trigger first
  let faeriesBefore := (g2.battlefield.filter (fun o => o.printed.isToken && g2.hasSubtype o .faerie)).size
  let artOnBfBefore := onBattlefield g2 "Test Art Ench Brc"
  let g3 := Idle.settle g2 20
  let faeriesAfter := (g3.battlefield.filter (fun o => o.printed.isToken && g3.hasSubtype o .faerie)).size
  stackSize == 2 && faeriesBefore == 1 && !artOnBfBefore && faeriesAfter == 1 && onBattlefield g3 "Test Art Ench Brc"

/-! ### 2. Armix, Filigree Thrasher (rulings 16318, 16354, 16387, 16389) -/

#guard
  -- Attack trigger goes on stack without target; discarding an artifact card triggers reflexive -X/-X
  -- counting the discarded artifact card in graveyard + controlled artifacts (Armix itself = 1, discarded = 1 -> -2/-2)
  let g0 := addToHand (addPermanent (addPermanent brcMain armixFiligreeThrasher ⟨0⟩ ⟨0⟩) hillGiant ⟨1⟩ ⟨1⟩) mycosynthWellspring ⟨0⟩
  let g1 := skipToPending g0 .declareAttackers 40
  let armix := namedPermanent g1 "Armix, Filigree Thrasher"
  let g2 := mustApply g1 ⟨0⟩ (.declareAttackers #[armix.id])
  let g3 := stepToChoiceBrc g2 10
  let discCard := handCardNamed g3 ⟨0⟩ "Mycosynth Wellspring"
  let g5 := stepToChoiceBrc (mustApply g3 ⟨0⟩ (.choosePermanents #[discCard.id])) 10
  let giant := namedPermanent g5 "Hill Giant"
  let g6 := mustApply g5 ⟨0⟩ (.target (.permanent giant.id))
  let g7 := Idle.settle g6 20
  -- Hill Giant (3/3) gets -2/-2 -> 1/1; remains 1/1 even if graveyard artifact count later changes
  let giantAfter := namedPermanent g7 "Hill Giant"
  g7.power giantAfter == 1 && g7.toughness giantAfter == 1

/-! ### 3. Ashnod the Uncaring (ruling 16310) -/

#guard
  -- Sacrificing an artifact as part of an artifact's non-mana activation cost triggers Ashnod to copy it
  let g0 := withRedMana (addPermanent (addPermanent (addPermanent brcMain ashnodTheUncaring ⟨0⟩ ⟨0⟩)
    oniCultAnvil ⟨0⟩ ⟨0⟩) servoSchematic ⟨0⟩ ⟨0⟩) ⟨0⟩ 4
  let anvil := namedPermanent g0 "Oni-Cult Anvil"
  let servo := namedPermanent g0 "Servo Schematic"
  let g1 := mustApply g0 ⟨0⟩ (.activate anvil.id 0)
  let g2 := mustApply g1 ⟨0⟩ (.choosePermanents #[servo.id])
  let g3 := payIfNeededBrc g2 ⟨0⟩
  -- Ashnod's trigger asks whether to copy Oni-Cult Anvil's ability
  let g4 := stepToChoiceBrc g3 15
  let g5 := Idle.settle (mustApply g4 ⟨0⟩ .accept) 30
  -- Original + copy = 2 damage to opponent and 2 life gained (20 -> 18, 20 -> 22)
  (g5.player ⟨1⟩).life == 18 && (g5.player ⟨0⟩).life == 22

#guard
  -- Ruling 16310: Sacrificing a Treasure for mana to pay an activation cost does NOT trigger Ashnod!
  let g0 := addPermanent (addPermanent (addPermanent brcMain ashnodTheUncaring ⟨0⟩ ⟨0⟩)
    hexavus ⟨0⟩ ⟨0⟩) testBrcTreasureSac ⟨0⟩ ⟨0⟩
  let g0 := addPermanent g0 grizzlyBears ⟨0⟩ ⟨0⟩
  let hex := namedPermanent g0 "Hexavus"
  let g0 := g0.addCounters hex .plusOnePlusOne 2
  let tr := namedPermanent g0 "Test Treasure Brc"
  let bear := namedPermanent g0 "Grizzly Bears"
  -- Activate Hexavus ability 0 (`{1}, Remove a +1/+1 counter from this: Put a flying counter on another target creature.`)
  let g1 := mustApply g0 ⟨0⟩ (.activate hex.id 0)
  let g2 := mustApply g1 ⟨0⟩ (.target (.permanent bear.id))
  -- Sacrifice Treasure for mana during mana ability window, then pay
  let g3 := mustApply g2 ⟨0⟩ (.activateManaAbility tr.id 0 #[.colored .red])
  let g4 := mustApply g3 ⟨0⟩ .pay
  let g5 := Idle.settle g4 20
  -- Only 1 flying counter (Ashnod did NOT trigger!)
  let bearAfter := namedPermanent g5 "Grizzly Bears"
  bearAfter.status.counterCount .flying == 1

/-! ### 4. Audacious Reshapers (total cards revealed damage, including 0 artifacts) -/

#guard
  -- Top 3 cards: Mountain, Forest, Sol Ring -> reveals 3 cards, puts Sol Ring onto battlefield, deals 3 damage
  let g0 := addPermanent (addPermanent brcMain audaciousReshapers ⟨0⟩ ⟨0⟩) servoSchematic ⟨0⟩ ⟨0⟩
  let g0 := addToLibraryTop (addToLibraryTop (addToLibraryTop g0 solRing ⟨0⟩) forest ⟨0⟩) mountain ⟨0⟩
  let resh := namedPermanent g0 "Audacious Reshapers"
  let servo := namedPermanent g0 "Servo Schematic"
  let g1 := mustApply g0 ⟨0⟩ (.activate resh.id 0)
  let g2 := mustApply g1 ⟨0⟩ (.choosePermanents #[servo.id])
  let g3 := Idle.settle g2 25
  onBattlefield g3 "Sol Ring" && (g3.player ⟨0⟩).life == 17

#guard
  -- 0 artifacts in library: reveals all 2 cards, puts them on bottom, still deals 2 damage!
  let g0 := addPermanent (addPermanent brcMain audaciousReshapers ⟨0⟩ ⟨0⟩) servoSchematic ⟨0⟩ ⟨0⟩
  let g0 := emptyLibrary g0 ⟨0⟩
  let g0 := addToLibraryTop (addToLibraryTop g0 forest ⟨0⟩) mountain ⟨0⟩
  let resh := namedPermanent g0 "Audacious Reshapers"
  let servo := namedPermanent g0 "Servo Schematic"
  let g1 := mustApply g0 ⟨0⟩ (.activate resh.id 0)
  let g2 := mustApply g1 ⟨0⟩ (.choosePermanents #[servo.id])
  let g3 := Idle.settle g2 25
  (g3.player ⟨0⟩).life == 18 && (g3.player ⟨0⟩).library.size == 2

/-! ### 5. Blast-Furnace Hellkite — CR 702.48 Artifact offering & multiplayer double strike (rulings 16322, 16388) -/

#guard
  -- Sorcery-speed offering (CR 702.48b): choosing `{2}{R}{R}` at 601.2b reduces `{7}{R}{R}` to `{5}`
  -- while keeping the permanent on the battlefield until CR 601.2h payment sacrifices it!
  let g0 := withGreenMana (addToHand (addPermanent brcMain testBrcRedArtifact ⟨0⟩ ⟨0⟩) blastFurnaceHellkite ⟨0⟩) ⟨0⟩ 5
  let hk := handCardNamed g0 ⟨0⟩ "Blast-Furnace Hellkite"
  let rel := namedPermanent g0 "Test Red Relic Brc"
  let g1 := mustApply g0 ⟨0⟩ (.cast hk.id)
  let g2 := mustApply g1 ⟨0⟩ (.choosePermanents #[rel.id])
  let costOk := g2.proposedSpell.any (fun pr => pr.cost == ManaCost.ofGeneric 5)
  let stillOnBfBeforePay := onBattlefield g2 "Test Red Relic Brc"
  let g3 := Idle.settle (mustApply g2 ⟨0⟩ .pay) 20
  costOk && stillOnBfBeforePay && !onBattlefield g3 "Test Red Relic Brc" &&
    onBattlefield g3 "Blast-Furnace Hellkite"

#guard
  -- Ruling 16388: Non-matching colored mana (`{1}{U}{U}`) reduces generic by 3: `{7}{R}{R}` -> `{4}{R}{R}`
  let g0 := withRedMana (addToHand (addPermanent brcMain testBrcBlueArtifact ⟨0⟩ ⟨0⟩) blastFurnaceHellkite ⟨0⟩) ⟨0⟩ 6
  let hk := handCardNamed g0 ⟨0⟩ "Blast-Furnace Hellkite"
  let rel := namedPermanent g0 "Test Blue Relic Brc"
  let g1 := mustApply g0 ⟨0⟩ (.cast hk.id)
  let g2 := mustApply g1 ⟨0⟩ (.choosePermanents #[rel.id])
  let costOk := g2.proposedSpell.any (fun pr => pr.cost.genericCount == 4 && pr.cost.coloredCount .red == 2)
  let g3 := Idle.settle (mustApply g2 ⟨0⟩ .pay) 20
  costOk && onBattlefield g3 "Blast-Furnace Hellkite"

#guard
  -- CR 702.48b + 601.2g/h: Chosen mana rock (`{2}`, `{T}: Add {R}{R}.`) stays on the battlefield after
  -- CR 601.2b announcement, can be tapped for `{R}{R}` during CR 601.2g, and is sacrificed at CR 601.2h!
  let g0 := withGreenMana (addToHand (addPermanent brcMain testBrcArtManaRock ⟨0⟩ ⟨0⟩) blastFurnaceHellkite ⟨0⟩) ⟨0⟩ 5
  let hk := handCardNamed g0 ⟨0⟩ "Blast-Furnace Hellkite"
  let rock := namedPermanent g0 "Test Mana Rock Brc"
  let g1 := mustApply g0 ⟨0⟩ (.cast hk.id)
  let g2 := mustApply g1 ⟨0⟩ (.choosePermanents #[rock.id])
  let stillOnBf := onBattlefield g2 "Test Mana Rock Brc"
  let costOk := g2.proposedSpell.any (fun pr => pr.cost.genericCount == 5 && pr.cost.coloredCount .red == 2)
  let g3 := mustApply g2 ⟨0⟩ (.activateManaAbility rock.id 0 #[.colored .red, .colored .red])
  let g4 := Idle.settle (mustApply g3 ⟨0⟩ .pay) 20
  stillOnBf && costOk && !onBattlefield g4 "Test Mana Rock Brc" &&
    onBattlefield g4 "Blast-Furnace Hellkite"

#guard
  -- CR 702.48b + 734.1: If the permanent chosen for Offering at CR 601.2b is sacrificed for mana during
  -- CR 601.2g (e.g. a Treasure), it can no longer be sacrificed at CR 601.2h so the casting is reversed!
  let g0 := withRedMana (withGreenMana (addToHand (addPermanent brcMain testBrcTreasureSac ⟨0⟩ ⟨0⟩) blastFurnaceHellkite ⟨0⟩) ⟨0⟩ 7) ⟨0⟩ 1
  let hk := handCardNamed g0 ⟨0⟩ "Blast-Furnace Hellkite"
  let tr := namedPermanent g0 "Test Treasure Brc"
  let g1 := mustApply g0 ⟨0⟩ (.cast hk.id)
  let g2 := mustApply g1 ⟨0⟩ (.choosePermanents #[tr.id])
  let g3 := mustApply g2 ⟨0⟩ (.activateManaAbility tr.id 0 #[.colored .red])
  let g4 := mustApply g3 ⟨0⟩ .pay
  !onBattlefield g4 "Blast-Furnace Hellkite" &&
    (g4.player ⟨0⟩).hand.any (fun cid => (g4.findObject? cid).any (fun o => o.printed.name == "Blast-Furnace Hellkite"))

#guard
  -- CR 702.48a: Instant-speed casting during opponent's turn requires offering (cannot decline!)
  let g0 := withRedMana (addToHand (addPermanent brcMain testBrcRedArtifact ⟨1⟩ ⟨1⟩) blastFurnaceHellkite ⟨1⟩) ⟨1⟩ 6
  let g1 := mustApply g0 ⟨0⟩ .pass -- now player 1 has priority during player 0's main phase
  let hk := handCardNamed g1 ⟨1⟩ "Blast-Furnace Hellkite"
  let rel := namedPermanent g1 "Test Red Relic Brc"
  let g2 := mustApply g1 ⟨1⟩ (.cast hk.id)
  let declineRejected := !(g2.apply ⟨1⟩ (.choosePermanents #[])).isOk
  let g3 := mustApply g2 ⟨1⟩ (.choosePermanents #[rel.id])
  let g4 := Idle.settle (mustApply g3 ⟨1⟩ .pay) 20
  declineRejected && onBattlefield g4 "Blast-Furnace Hellkite"

#guard
  -- Ruling 16322 (3-player multiplayer): Hellkite controlled by P0 grants double strike to P1's creature attacking P2!
  let g0 := addPermanent (addPermanent brcMain3p blastFurnaceHellkite ⟨0⟩ ⟨0⟩) grizzlyBears ⟨1⟩ ⟨1⟩
  let g1 := skipToPending (advanceToNextTurnMainBrc g0 ⟨1⟩ 4) .declareAttackers 40 -- advance to P1's declare attackers
  let bear := namedPermanent g1 "Grizzly Bears"
  let g2 := mustApply g1 ⟨1⟩ (.declareAttackers #[bear.id] (some ⟨2⟩))
  let bearAtk := namedPermanent g2 "Grizzly Bears"
  g2.hasDoubleStrike bearAtk

/-! ### 6. Chrome Courier (gains 3 life only if artifact card put into hand, not graveyard) -/

#guard
  -- Reveal Sol Ring + Grizzly Bears -> choose Sol Ring into hand -> gain 3 life (20 -> 23)
  let g0 := withWhiteMana (withBlueMana (addToHand brcMain chromeCourier ⟨0⟩) ⟨0⟩ 2) ⟨0⟩ 2
  let g0 := addToLibraryTop (addToLibraryTop g0 grizzlyBears ⟨0⟩) solRing ⟨0⟩
  let cc := handCardNamed g0 ⟨0⟩ "Chrome Courier"
  let g1 := stepToChoiceBrc (mustApply (mustApply g0 ⟨0⟩ (.cast cc.id)) ⟨0⟩ .pay) 20
  let srId := match g1.pending with
    | .resolutionChoice _ (.chooseObjects spec) =>
      (spec.candidates.find? fun cid => (g1.findObject? cid).any (fun o : GameObject => o.printed.name == "Sol Ring")).getD noSourceSentinelId
    | _ => noSourceSentinelId
  let g2 := Idle.settle (mustApply g1 ⟨0⟩ (.choosePermanents #[srId])) 20
  -- Case 2: choose Grizzly Bears into hand (Sol Ring goes to graveyard) -> NO 3 life gained (stays 20)!
  let gbId := match g1.pending with
    | .resolutionChoice _ (.chooseObjects spec) =>
      (spec.candidates.find? fun cid => (g1.findObject? cid).any (fun o : GameObject => o.printed.name == "Grizzly Bears")).getD noSourceSentinelId
    | _ => noSourceSentinelId
  let g2b := Idle.settle (mustApply g1 ⟨0⟩ (.choosePermanents #[gbId])) 20
  (g2.player ⟨0⟩).life == 23 && (g2b.player ⟨0⟩).life == 20

/-! ### 7. Cranial Plating (rulings 16324–16325) -/

#guard
  -- Counts itself for +1/+0; `{B}{B}` attach works at instant speed on opponent's turn!
  let g0 := withBlackMana (addPermanent (addPermanent brcMain cranialPlating ⟨1⟩ ⟨1⟩) grizzlyBears ⟨1⟩ ⟨1⟩) ⟨1⟩ 2
  let g1 := mustApply g0 ⟨0⟩ .pass -- P1 has priority on P0's main phase
  let cp := namedPermanent g1 "Cranial Plating"
  let bear := namedPermanent g1 "Grizzly Bears"
  let g2 := mustApply (mustApply (mustApply g1 ⟨1⟩ (.activate cp.id 0)) ⟨1⟩ (.target (.permanent bear.id))) ⟨1⟩ .pay
  let g3 := Idle.settle g2 20
  let bearAfter := namedPermanent g3 "Grizzly Bears"
  g3.power bearAfter == 3 && g3.toughness bearAfter == 2

/-! ### 8. Digsite Engineer (ruling 16382) -/

#guard
  -- Construct token is created BEFORE artifact spell resolves and counts itself (>= 1/1)
  let g0 := withGreenMana (addToHand (addPermanent brcMain digsiteEngineer ⟨0⟩ ⟨0⟩) solRing ⟨0⟩) ⟨0⟩ 4
  let sr := handCardNamed g0 ⟨0⟩ "Sol Ring"
  let g1 := mustApply (mustApply g0 ⟨0⟩ (.cast sr.id)) ⟨0⟩ .pay
  let g2 := stepToChoiceBrc g1 10
  let g3 := mustApply g2 ⟨0⟩ .accept
  let g4 := payIfNeededBrc g3 ⟨0⟩
  let toks := g4.battlefield.filter (fun o => o.printed.isToken && g4.hasSubtype o .construct)
  let solStillOnStack := !onBattlefield g4 "Sol Ring"
  let powBefore := toks[0]?.map g4.power |>.getD 0
  let g6 := Idle.settle g4 20
  let powAfter := (g6.battlefield.filter (fun o => o.printed.isToken && g6.hasSubtype o .construct))[0]?.map g6.power |>.getD 0
  solStillOnStack && powBefore == 1 && powAfter == 2

/-! ### 9. Disciple of Caelus Nin (rulings 16314, 16333, 16344, 16379) -/

#guard
  -- ETB: starting with controller, each player chooses up to 5 permanents; unchosen permanents other than Disciple phase out;
  -- while Disciple is on battlefield they can't phase in; after Disciple leaves they phase in on controller's untap step!
  let g0 := withWhiteMana (addToHand (addPermanent (addPermanent brcMain grizzlyBears ⟨0⟩ ⟨0⟩) hillGiant ⟨1⟩ ⟨1⟩) discipleOfCaelusNin ⟨0⟩) ⟨0⟩ 6
  let dcn := handCardNamed g0 ⟨0⟩ "Disciple of Caelus Nin"
  let g1 := stepToChoiceBrc (mustApply (mustApply g0 ⟨0⟩ (.cast dcn.id)) ⟨0⟩ .pay) 20
  -- P0 declines to keep Grizzly Bears (chooses 0) -> Disciple stays phased in, Bears will phase out
  let g2 := mustApply g1 ⟨0⟩ (.choosePermanents #[])
  -- P1 declines to keep Hill Giant -> Giant phases out too
  let g3 := Idle.settle (mustApply g2 ⟨1⟩ (.choosePermanents #[])) 20
  let dcnIn := onBattlefield g3 "Disciple of Caelus Nin"
  let bearPhased := g3.objects.any (fun o => o.printed.name == "Grizzly Bears" && o.status.phasedOut)
  let giantPhased := g3.objects.any (fun o => o.printed.name == "Hill Giant" && o.status.phasedOut)
  -- Advance to P1's main phase: Hill Giant STILL phased out because Disciple prevents phasing in!
  let g4 := advanceToNextTurnMainBrc g3 ⟨1⟩ 4
  let giantStillPhased := g4.objects.any (fun o => o.printed.name == "Hill Giant" && o.status.phasedOut)
  -- Destroy Disciple, then advance to P0's main phase -> Grizzly Bears phases back in!
  let dcnObj := namedPermanent g4 "Disciple of Caelus Nin"
  let g5 := g4.destroyPermanent dcnObj
  let g6 := advanceToNextTurnMainBrc g5 ⟨0⟩ 4
  dcnIn && bearPhased && giantPhased && giantStillPhased && onBattlefield g6 "Grizzly Bears"

#guard
  -- Ruling 16344: Permanent phased out "until [enchantment] leaves" stays phased out FOREVER if enchantment leaves while Disciple is on battlefield!
  let g0 := withWhiteMana (addToHand (addPermanent brcMain grizzlyBears ⟨0⟩ ⟨0⟩) testBrcPhaseUntilLeaves ⟨0⟩) ⟨0⟩ 4
  let jailCard := handCardNamed g0 ⟨0⟩ "Test Phase Jail Brc"
  let g1 := stepToChoiceBrc (mustApply (mustApply g0 ⟨0⟩ (.cast jailCard.id)) ⟨0⟩ .pay) 20
  let bear := namedPermanent g1 "Grizzly Bears"
  let g2 := Idle.settle (mustApply g1 ⟨0⟩ (.target (.permanent bear.id))) 20
  -- Put Disciple on battlefield, then destroy the enchantment
  let g3 := addPermanent g2 discipleOfCaelusNin ⟨1⟩ ⟨1⟩
  let jail := namedPermanent g3 "Test Phase Jail Brc"
  let g4 := g3.destroyPermanent jail
  let stayedOutWhileDcn := g4.objects.any (fun o => o.printed.name == "Grizzly Bears" && o.status.phasedOut && o.status.phasedOutPermanently)
  -- Now destroy Disciple and pass to P0's next untap/main: Bears STILL stays phased out forever!
  let dcn := namedPermanent g4 "Disciple of Caelus Nin"
  let g5 := g4.destroyPermanent dcn
  let g6 := advanceToNextTurnMainBrc g5 ⟨0⟩ 4
  stayedOutWhileDcn && g6.objects.any (fun o => o.printed.name == "Grizzly Bears" && o.status.phasedOut)

#guard
  -- Ruling 16333: If Disciple itself is phased out alongside another permanent you control, BOTH phase in simultaneously on your untap step!
  let g0 := addPermanent (addPermanent brcMain discipleOfCaelusNin ⟨0⟩ ⟨0⟩) grizzlyBears ⟨0⟩ ⟨0⟩
  let dcn := namedPermanent g0 "Disciple of Caelus Nin"
  let bear := namedPermanent g0 "Grizzly Bears"
  let g1 := g0.phaseOutPermanents #[dcn, bear]
  let g2 := advanceToNextTurnMainBrc g1 ⟨0⟩ 4
  onBattlefield g2 "Disciple of Caelus Nin" && onBattlefield g2 "Grizzly Bears"

/-! ### 10. Farid, Enterprising Salvager (ruling 16385) -/

#guard
  -- Nontoken artifact dying creates a colorless artifact token named Scrap with no abilities
  let g0 := addPermanent (addPermanent brcMain faridEnterprisingSalvager ⟨0⟩ ⟨0⟩) solRing ⟨0⟩ ⟨0⟩
  let sr := namedPermanent g0 "Sol Ring"
  let g1 := Idle.settle (g0.destroyPermanent sr) 20
  let scraps := g1.battlefield.filter (fun o => o.printed.isToken && g1.name o == "Scrap")
  scraps.size == 1 && scraps[0]!.printed.activatedAbilities.isEmpty && g1.isArtifact scraps[0]!

/-! ### 11. Geth, Lord of the Vault (rulings 16361, 16381) -/

#guard
  -- Reanimates target artifact/creature with exact MV == X from opponent's graveyard tapped under YOUR control; THAT opponent mills X!
  let g0 := withBlackMana (addPermanent (addToGraveyard brcMain testBrcArtifactCreature2 ⟨1⟩) gethLordOfTheVault ⟨0⟩ ⟨0⟩) ⟨0⟩ 6
  let libBefore0 := (g0.player ⟨0⟩).library.size
  let libBefore1 := (g0.player ⟨1⟩).library.size
  let geth := namedPermanent g0 "Geth, Lord of the Vault"
  let gyBot := namedGraveyardCard g0 ⟨1⟩ "Test Art Bot Brc"
  let g1 := mustApply g0 ⟨0⟩ (.activate geth.id 0)
  let g2 := mustApply g1 ⟨0⟩ (.chooseX 3)
  let g3 := mustApply g2 ⟨0⟩ (.target (.card gyBot.id))
  let g4 := Idle.settle (mustApply g3 ⟨0⟩ .pay) 20
  let bot := namedPermanent g4 "Test Art Bot Brc"
  g4.controlledBy bot ⟨0⟩ && bot.status.tapped &&
    (g4.player ⟨0⟩).library.size == libBefore0 &&
    (g4.player ⟨1⟩).library.size + 3 == libBefore1

/-! ### 12. Glint Raker (ruling 16342) -/

#guard
  -- Artifact with `{X}{X}` has MV 0; Sol Ring has MV 1 -> Glint Raker gets +1/+0 (2/3)
  let g0 := addPermanent (addPermanent (addPermanent brcMain glintRaker ⟨0⟩ ⟨0⟩) testBrcXArtifact ⟨0⟩ ⟨0⟩) solRing ⟨0⟩ ⟨0⟩
  let gr := namedPermanent g0 "Glint Raker"
  g0.power gr == 2 && g0.toughness gr == 3

/-! ### 13. Kayla's Music Box (ruling 16366 — face-down look, owner privacy, play multiple cards) -/

#guard
  -- Ability 1 exiles top card face down with `lookedAt` for owner; ability 2 lets owner play exiled cards until end of turn
  let g0 := withWhiteMana (addPermanent brcMain kaylasMusicBox ⟨0⟩ ⟨0⟩) ⟨0⟩ 2
  let g0 := addToLibraryTop g0 solRing ⟨0⟩
  let kmb := namedPermanent g0 "Kayla's Music Box"
  let g1 := Idle.settle (mustApply (mustApply g0 ⟨0⟩ (.activate kmb.id 0)) ⟨0⟩ .pay) 20
  let exCard? := g1.objects.find? (fun o => o.zone == .exile && o.printed.name == "Sol Ring")
  let ownerSaw := match exCard? with
    | some o => o.status.faceDown &&
        g1.events.any (fun e => match e.change with
          | .rules (.player (.lookedAt p ids)) => p == ⟨0⟩ && ids.contains o.id
          | _ => false)
    | none => false
  let oppSaw := match exCard? with
    | some o => g1.events.any (fun e => match e.change with
        | .rules (.player (.lookedAt p ids)) => p == ⟨1⟩ && ids.contains o.id
        | _ => false)
    | none => true
  -- Untap box, activate ability 2, cast Sol Ring from exile!
  let kmb1 := namedPermanent g1 "Kayla's Music Box"
  let g2 := setTapped g1 kmb1.id false
  let g3 := Idle.settle (mustApply g2 ⟨0⟩ (.activate kmb1.id 1)) 20
  let g4 := withGreenMana g3 ⟨0⟩ 1
  let srId := exCard?.map (·.id) |>.getD noSourceSentinelId
  let g5 := Idle.settle (mustApply (mustApply g4 ⟨0⟩ (.cast srId)) ⟨0⟩ .pay) 20
  ownerSaw && !oppSaw && onBattlefield g5 "Sol Ring"

/-! ### 14. Lithoform Engine (rulings 16363–16364, 16376, 16378, 16383) -/

#guard
  -- Ability 3 copies a permanent spell you control; copy resolves as a token that is NOT "created" (does not trigger "whenever you create a token")!
  let g0 := withGreenMana (addToHand (addPermanent (addPermanent brcMain lithoformEngine ⟨0⟩ ⟨0⟩)
    testBrcTokenDoubler ⟨0⟩ ⟨0⟩) grizzlyBears ⟨0⟩) ⟨0⟩ 8
  let bearCard := handCardNamed g0 ⟨0⟩ "Grizzly Bears"
  let le := namedPermanent g0 "Lithoform Engine"
  let g1 := mustApply (mustApply g0 ⟨0⟩ (.cast bearCard.id)) ⟨0⟩ .pay
  let stackBearId := g1.stack.back!.objectId
  let g2 := mustApply (mustApply (mustApply g1 ⟨0⟩ (.activate le.id 2)) ⟨0⟩ (.target (.card stackBearId))) ⟨0⟩ .pay
  let g3 := Idle.settle g2 30
  let bears := g3.battlefield.filter (fun o => g3.name o == "Grizzly Bears")
  let tokBears := bears.filter (fun o => o.printed.isToken)
  bears.size == 2 && tokBears.size == 1 && (g3.player ⟨0⟩).life == 20

/-! ### 15. Machine God's Effigy (rulings 16329, 16334–16336, 16349, 16365, 16371) -/

#guard
  -- Copies a creature as a noncreature artifact with `{T}: Add {U}`, does NOT target (copies Hexproof creature!),
  -- copies legendary supertype; copying a token is NOT a token
  let g0 := withBlueMana (addToHand (addPermanent brcMain testBrcHexproofArtCreature ⟨1⟩ ⟨1⟩) machineGodsEffigy ⟨0⟩) ⟨0⟩ 4
  let mge := handCardNamed g0 ⟨0⟩ "Machine God's Effigy"
  let hex := namedPermanent g0 "Test Hexproof Golem Brc"
  let g1 := stepToChoiceBrc (mustApply (mustApply g0 ⟨0⟩ (.cast mge.id)) ⟨0⟩ .pay) 20
  let g2 := Idle.settle (mustApply g1 ⟨0⟩ (.choosePermanents #[hex.id])) 20
  let copyObj := (g2.battlefield.filter (fun o => g2.controlledBy o ⟨0⟩ && g2.name o == "Test Hexproof Golem Brc"))[0]?
  match copyObj with
  | some c => g2.isArtifact c && !g2.isCreature c && !c.printed.isToken && g2.hasHexproof c
  | none => false

#guard
  -- Ruling 16335: Copying an animated basic Forest produces a basic artifact named Forest with `{T}: Add {U}` and NO `{T}: Add {G}`!
  let g0 := withGreenMana (withBlueMana (addToHand (addToHand (addPermanent brcMain forest ⟨0⟩ ⟨0⟩) testBrcAnimatePerm ⟨0⟩) machineGodsEffigy ⟨0⟩) ⟨0⟩ 4) ⟨0⟩ 4
  let anim := handCardNamed g0 ⟨0⟩ "Test Animate Perm Brc"
  let fObj := namedPermanent g0 "Forest"
  let g1 := Idle.settle (mustApply (mustApply (mustApply g0 ⟨0⟩ (.cast anim.id)) ⟨0⟩ (.target (.permanent fObj.id))) ⟨0⟩ .pay) 20
  let mge := handCardNamed g1 ⟨0⟩ "Machine God's Effigy"
  let g2 := stepToChoiceBrc (mustApply (mustApply g1 ⟨0⟩ (.cast mge.id)) ⟨0⟩ .pay) 20
  let g3 := Idle.settle (mustApply g2 ⟨0⟩ (.choosePermanents #[fObj.id])) 20
  let copyForest? := g3.battlefield.find? (fun o => o.id != fObj.id && g3.name o == "Forest")
  match copyForest? with
  | some cf =>
    g3.isArtifact cf && !g3.isLand cf && !g3.isCreature cf && g3.hasSupertype cf .basic &&
      !g3.hasSubtype cf .forest
  | none => false

#guard
  -- Ruling 16336: Copying an animated planeswalker gives a legendary artifact with loyalty abilities, 0 loyalty counters, and survives SBA!
  let g0 := withGreenMana (withBlueMana (addToHand (addToHand (addPermanent brcMain testBrcPlaneswalker ⟨0⟩ ⟨0⟩) testBrcAnimatePerm ⟨0⟩) machineGodsEffigy ⟨0⟩) ⟨0⟩ 4) ⟨0⟩ 4
  let anim := handCardNamed g0 ⟨0⟩ "Test Animate Perm Brc"
  let pw := namedPermanent g0 "Test Walker Brc"
  let g0 := g0.addCounters pw .loyalty 3
  let g1 := Idle.settle (mustApply (mustApply (mustApply g0 ⟨0⟩ (.cast anim.id)) ⟨0⟩ (.target (.permanent pw.id))) ⟨0⟩ .pay) 20
  let mge := handCardNamed g1 ⟨0⟩ "Machine God's Effigy"
  let g2 := stepToChoiceBrc (mustApply (mustApply g1 ⟨0⟩ (.cast mge.id)) ⟨0⟩ .pay) 20
  -- Legend rule triggers because both are legendary `Test Walker Brc`; keep the Effigy copy!
  let g3 := stepToChoiceBrc (mustApply g2 ⟨0⟩ (.choosePermanents #[pw.id])) 20
  let keepId := match g3.pending with
    | .chooseLegend _ _ ids => (ids.find? (· != pw.id)).getD pw.id
    | _ => pw.id
  let g4 := Idle.settle (mustApply g3 ⟨0⟩ (.keepLegend keepId)) 20
  let eff? := g4.findObject? keepId
  match eff? with
  | some e =>
    e.isOnBattlefield && g4.isArtifact e && !g4.isPlaneswalker e && !g4.isCreature e &&
      e.status.counterCount .loyalty == 0 && (g4.activatedAbilitiesOf e).size ≥ 2
  | none => false

/-! ### 16. March of Progress (rulings 16315, 16328, 16348, 16351 — normal & Overload!) -/

#guard
  -- Overloaded March of Progress copies ALL artifact creatures you control simultaneously (including Hexproof) without targeting!
  let g0 := withBlueMana (addToHand (addPermanent (addPermanent brcMain testBrcHexproofArtCreature ⟨0⟩ ⟨0⟩)
    testBrcArtifactCreature2 ⟨0⟩ ⟨0⟩) marchOfProgress ⟨0⟩) ⟨0⟩ 8
  let mop := handCardNamed g0 ⟨0⟩ "March of Progress"
  let g1 := mustApply g0 ⟨0⟩ (.cast mop.id)
  let g2 := mustApply g1 ⟨0⟩ (.announceAlternativeCast true) -- choose Overload {6}{U}
  let g3 := Idle.settle (mustApply g2 ⟨0⟩ .pay) 20
  let hexCnt := (g3.battlefield.filter (fun o => g3.name o == "Test Hexproof Golem Brc")).size
  let botCnt := (g3.battlefield.filter (fun o => g3.name o == "Test Art Bot Brc")).size
  hexCnt == 2 && botCnt == 2

/-! ### 17. Marionette Master (rulings 16319, 16338–16339, 16373) -/

#guard
  -- Artifact token dying triggers Marionette Master for its power (1 -> 1 life lost) (ruling 16319)
  let g0 := addPermanent brcMain marionetteMaster ⟨0⟩ ⟨0⟩
  let (g0, tr) := g0.createToken ⟨0⟩ treasureToken
  let g1 := (g0.destroyPermanent tr).receivePriority ⟨0⟩
  let g2 := Idle.settle (mustApply g1 ⟨0⟩ (.target (.player ⟨1⟩))) 20
  (g2.player ⟨1⟩).life == 19

/-! ### 18. Mirrorworks (rulings 16320, 16327, 16346, 16375) -/

#guard
  -- Paying {2} on Mirrorworks trigger creates a token copy of entering nontoken artifact even if original leaves before resolution (LKI)
  let g0 := withGreenMana (addToHand (addPermanent brcMain mirrorworks ⟨0⟩ ⟨0⟩) solRing ⟨0⟩) ⟨0⟩ 5
  let srCard := handCardNamed g0 ⟨0⟩ "Sol Ring"
  let g1 := mustApply (mustApply g0 ⟨0⟩ (.cast srCard.id)) ⟨0⟩ .pay
  let g2 := passBoth g1 -- resolves Sol Ring; Mirrorworks trigger goes on stack
  let srPerm := namedPermanent g2 "Sol Ring"
  let g3 := g2.destroyPermanent srPerm -- destroy original before Mirrorworks trigger resolves!
  let g4 := stepToChoiceBrc g3 10
  let g5 := mustApply g4 ⟨0⟩ .accept
  let g6 := Idle.settle (payIfNeededBrc g5 ⟨0⟩) 20
  let srToks := g6.battlefield.filter (fun o => o.printed.isToken && g6.name o == "Sol Ring")
  srToks.size == 1

/-! ### 19. Mishra, Eminent One (rulings 16330, 16352) -/

#guard
  -- Beginning of combat creates a 4/4 Construct artifact creature token named "Mishra's Warform" with haste copying target noncreature artifact
  let g0 := addPermanent (addPermanent brcMain mishraEminentOne ⟨0⟩ ⟨0⟩) solRing ⟨0⟩ ⟨0⟩
  let g1 := passBoth g0 -- advances from precombatMain to beginningOfCombat, pausing at target selection
  let sr := namedPermanent g1 "Sol Ring"
  let g2 := Idle.settle (mustApply g1 ⟨0⟩ (.target (.permanent sr.id))) 20
  let warform? := g2.battlefield.find? (fun o => o.printed.isToken && g2.name o == "Mishra's Warform")
  match warform? with
  | some wf =>
    g2.power wf == 4 && g2.toughness wf == 4 && g2.isArtifact wf && g2.isCreature wf &&
      g2.hasSubtype wf .construct && g2.hasHaste wf
  | none => false

/-! ### 20. Muzzio, Visionary Architect (ruling 16386) -/

#guard
  -- With 0 artifacts on battlefield, X = 0 so Muzzio looks at 0 cards cleanly
  let g0 := withBlueMana (addPermanent brcMain muzzioVisionaryArchitect ⟨0⟩ ⟨0⟩) ⟨0⟩ 4
  let muz := namedPermanent g0 "Muzzio, Visionary Architect"
  let libBefore := (g0.player ⟨0⟩).library.size
  let g1 := Idle.settle (mustApply (mustApply g0 ⟨0⟩ (.activate muz.id 0)) ⟨0⟩ .pay) 20
  (g1.player ⟨0⟩).library.size == libBefore

/-! ### 21. Mycosynth Wellspring & Nihil Spellbomb & Servo Schematic (rulings 16368, 16372, 16392) -/

#guard
  -- Nihil Spellbomb can target a player with an empty graveyard (ruling 16392)
  let g0 := addPermanent brcMain nihilSpellbomb ⟨0⟩ ⟨0⟩
  let ns := namedPermanent g0 "Nihil Spellbomb"
  let g1 := mustApply (mustApply g0 ⟨0⟩ (.activate ns.id 0)) ⟨0⟩ (.target (.player ⟨1⟩))
  let g2 := Idle.settle g1 20
  !onBattlefield g2 "Nihil Spellbomb"

#guard
  -- Servo Schematic creates a 1/1 Servo token when entering and when dying (ruling 16368)
  let g0 := withGreenMana (addToHand brcMain servoSchematic ⟨0⟩) ⟨0⟩ 2
  let ss := handCardNamed g0 ⟨0⟩ "Servo Schematic"
  let g1 := Idle.settle (mustApply (mustApply g0 ⟨0⟩ (.cast ss.id)) ⟨0⟩ .pay) 20
  let servos1 := (g1.battlefield.filter (fun o => o.printed.isToken && g1.hasSubtype o .servo)).size
  let g2 := Idle.settle (g1.destroyPermanent (namedPermanent g1 "Servo Schematic")) 20
  let servos2 := (g2.battlefield.filter (fun o => o.printed.isToken && g2.hasSubtype o .servo)).size
  servos1 == 1 && servos2 == 2

#guard
  -- Mycosynth Wellspring dies trigger still fires if destroyed before ETB trigger resolves (ruling 16372)
  let g0 := withGreenMana (addToHand brcMain mycosynthWellspring ⟨0⟩) ⟨0⟩ 2
  let mw := handCardNamed g0 ⟨0⟩ "Mycosynth Wellspring"
  let g1 := passBoth (mustApply (mustApply g0 ⟨0⟩ (.cast mw.id)) ⟨0⟩ .pay) -- enters, ETB trigger on stack
  let g2 := g1.destroyPermanent (namedPermanent g1 "Mycosynth Wellspring")
  let g3 := g2.receivePriority g2.activePlayer
  g3.stack.size == 2

/-! ### 22. Rootpath Purifier (rulings 16321, 16362, 16367) -/

#guard
  -- Ruling 16321 & 16362: Legendary nonbasic land becomes BOTH basic and legendary on battlefield AND in library;
  -- overrides Blood Moon (no longer a nonbasic land!)
  let g0 := addPermanent (addPermanent (addPermanent brcMain rootpathPurifier ⟨0⟩ ⟨0⟩)
    testBrcLegendLand ⟨0⟩ ⟨0⟩) bloodMoon ⟨1⟩ ⟨1⟩
  let g0 := addToLibraryTop g0 testBrcLegendLand ⟨0⟩
  let bfLand := namedPermanent g0 "Test Legend Land Brc"
  let libLandId := (g0.player ⟨0⟩).library.back!
  let libLand := g0.object! libLandId
  g0.hasSupertype bfLand .basic && g0.hasSupertype bfLand .legendary && !g0.hasSubtype bfLand .mountain &&
    g0.hasSupertype libLand .basic && g0.hasSupertype libLand .legendary

#guard
  -- Ruling 16367: Basic-land search (Mycosynth Wellspring) finds nonbasic land in library,
  -- whereas basic-land-type search (Forest) does NOT find a non-Forest basic land!
  let g0 := addPermanent brcMain rootpathPurifier ⟨0⟩ ⟨0⟩
  let g0 := emptyLibrary g0 ⟨0⟩
  let g0 := addToLibraryTop g0 testBrcLegendLand ⟨0⟩
  -- Basic land search finds Test Legend Land Brc:
  let g1 := withGreenMana (addToHand g0 mycosynthWellspring ⟨0⟩) ⟨0⟩ 2
  let mw := handCardNamed g1 ⟨0⟩ "Mycosynth Wellspring"
  let g2 := stepToChoiceBrc (mustApply (mustApply g1 ⟨0⟩ (.cast mw.id)) ⟨0⟩ .pay) 20
  let g3 := stepToChoiceBrc (mustApply g2 ⟨0⟩ .accept) 10
  let basicSearchFinds := match g3.pending with
    | .resolutionChoice _ (.chooseObjects spec) =>
      spec.candidates.any fun cid => (g3.findObject? cid).any (fun o : GameObject => o.printed.name == "Test Legend Land Brc")
    | _ => false
  -- Forest search does NOT find Test Legend Land Brc:
  let g4 := withGreenMana (addToHand g0 testBrcSearchForest ⟨0⟩) ⟨0⟩ 2
  let sf := handCardNamed g4 ⟨0⟩ "Test Search Forest Brc"
  let g5 := stepToChoiceBrc (mustApply (mustApply g4 ⟨0⟩ (.cast sf.id)) ⟨0⟩ .pay) 20
  let forestSearchFinds := match g5.pending with
    | .resolutionChoice _ (.chooseObjects spec) =>
      spec.candidates.any fun cid => (g5.findObject? cid).any (fun o : GameObject => o.printed.name == "Test Legend Land Brc")
    | _ => false
  basicSearchFinds && !forestSearchFinds

/-! ### 23. Sanwell, Avenger Ace (rulings 16340, 16358, 16394) -/

#guard
  -- Ruling 16340: If Sanwell itself becomes an artifact (e.g. Liquimetal Torque) and attacks, damage to Sanwell is prevented!
  let g0 := withRedMana (addToHand (addPermanent (addPermanent brcMain sanwellAvengerAce ⟨0⟩ ⟨0⟩) liquimetalTorque ⟨0⟩ ⟨0⟩) lightningBolt ⟨1⟩) ⟨1⟩ 2
  let lt := namedPermanent g0 "Liquimetal Torque"
  let sw := namedPermanent g0 "Sanwell, Avenger Ace"
  let g1 := Idle.settle (mustApply (mustApply g0 ⟨0⟩ (.activate lt.id 1)) ⟨0⟩ (.target (.permanent sw.id))) 20
  let g2 := skipToPending g1 .declareAttackers 40
  let g3 := mustApply g2 ⟨0⟩ (.declareAttackers #[sw.id])
  let g4 := mustApply g3 ⟨0⟩ .pass
  let bolt := handCardNamed g4 ⟨1⟩ "Lightning Bolt"
  let g5 := Idle.settle (mustApply (mustApply (mustApply g4 ⟨1⟩ (.cast bolt.id)) ⟨1⟩ (.target (.permanent sw.id))) ⟨1⟩ .pay) 30
  onBattlefield g5 "Sanwell, Avenger Ace"

/-! ### 24. Sharuum the Hegemon (ruling 16341) -/

#guard
  -- Legend rule puts second Sharuum in graveyard before ETB trigger goes on stack, so it can target itself!
  let g0 := withWhiteMana (withBlueMana (withBlackMana (addToHand (addPermanent brcMain sharuumTheHegemon ⟨0⟩ ⟨0⟩) sharuumTheHegemon ⟨0⟩) ⟨0⟩ 2) ⟨0⟩ 2) ⟨0⟩ 4
  let shCard := handCardNamed g0 ⟨0⟩ "Sharuum the Hegemon"
  let origSh := namedPermanent g0 "Sharuum the Hegemon"
  let g1 := stepToChoiceBrc (mustApply (mustApply g0 ⟨0⟩ (.cast shCard.id)) ⟨0⟩ .pay) 20
  let g2 := mustApply g1 ⟨0⟩ (.keepLegend origSh.id) -- keep original, put new Sharuum in graveyard
  let gySh := namedGraveyardCard g2 ⟨0⟩ "Sharuum the Hegemon"
  (g2.apply ⟨0⟩ (.target (.card gySh.id))).isOk

/-! ### 25. Silas Renn, Seeker Adept & Slobad, Goblin Tinkerer (rulings 16323, 16326, 16359, 16369, 16393, 16395) -/

#guard
  -- Slobad: Indestructible saves artifact creature from lethal damage through cleanup (ruling 16326)
  let g0 := withRedMana (addToHand (addPermanent (addPermanent (addPermanent brcMain slobadGoblinTinkerer ⟨0⟩ ⟨0⟩)
    testBrcArtifactCreature2 ⟨0⟩ ⟨0⟩) solRing ⟨0⟩ ⟨0⟩) lightningBolt ⟨1⟩) ⟨1⟩ 2
  let slobad := namedPermanent g0 "Slobad, Goblin Tinkerer"
  let bot := namedPermanent g0 "Test Art Bot Brc"
  let sr := namedPermanent g0 "Sol Ring"
  let g1 := mustApply g0 ⟨0⟩ (.activate slobad.id 0)
  let g2 := mustApply g1 ⟨0⟩ (.target (.permanent bot.id))
  let g3 := Idle.settle (mustApply g2 ⟨0⟩ (.choosePermanents #[sr.id])) 20
  let g4 := mustApply g3 ⟨0⟩ .pass
  let bolt := handCardNamed g4 ⟨1⟩ "Lightning Bolt"
  let g5 := Idle.settle (mustApply (mustApply (mustApply g4 ⟨1⟩ (.cast bolt.id)) ⟨1⟩ (.target (.permanent bot.id))) ⟨1⟩ .pay) 20
  let g6 := advanceToNextTurnMainBrc g5 ⟨1⟩ 4
  onBattlefield g6 "Test Art Bot Brc"

#guard
  -- Silas Renn: Combat damage grants cast permission for target artifact in graveyard this turn even after Silas leaves (ruling 16393)
  let g0 := withGreenMana (addPermanent (addToGraveyard brcMain solRing ⟨0⟩) silasRennSeekerAdept ⟨0⟩ ⟨0⟩) ⟨0⟩ 2
  let g1 := skipToPending g0 .declareAttackers 40
  let silas := namedPermanent g1 "Silas Renn, Seeker Adept"
  let g2 := mustApply g1 ⟨0⟩ (.declareAttackers #[silas.id])
  let g3 := stepToChoiceBrc g2 30
  let srGy := namedGraveyardCard g3 ⟨0⟩ "Sol Ring"
  let g4 := Idle.settle (mustApply g3 ⟨0⟩ (.target (.card srGy.id))) 20
  let g5 := withGreenMana (skipTo (g4.destroyPermanent (namedPermanent g4 "Silas Renn, Seeker Adept")) .postcombatMain 30) ⟨0⟩ 2
  let g6 := Idle.settle (mustApply (mustApply g5 ⟨0⟩ (.cast srGy.id)) ⟨0⟩ .pay) 20
  onBattlefield g6 "Sol Ring"

/-! ### 26. Smelting Vat (ruling 16343 — up to two noncreature artifacts with total MV <= sacrificed artifact's MV) -/

#guard
  -- Sacrificing a 3-MV artifact lets you pick two noncreature artifacts totaling MV <= 3 (e.g. MV 1 + MV 2), rejecting > 3!
  let g0 := withGreenMana (addPermanent (addPermanent brcMain smeltingVat ⟨0⟩ ⟨0⟩) testBrcBlueArtifact ⟨0⟩ ⟨0⟩) ⟨0⟩ 2
  let g0 := addToLibraryTop (addToLibraryTop (addToLibraryTop g0 testBrcRedArtifact ⟨0⟩) cranialPlating ⟨0⟩) solRing ⟨0⟩
  let vat := namedPermanent g0 "Smelting Vat"
  let blueRel := namedPermanent g0 "Test Blue Relic Brc"
  let g1 := mustApply g0 ⟨0⟩ (.activate vat.id 0)
  let g2 := mustApply g1 ⟨0⟩ .pay
  let g3 := stepToChoiceBrc (mustApply g2 ⟨0⟩ (.choosePermanents #[blueRel.id])) 20
  let cands := match g3.pending with | .resolutionChoice _ (.chooseObjects s) => s.candidates | _ => #[]
  let srId := (cands.find? fun cid => (g3.findObject? cid).any (fun o : GameObject => o.printed.name == "Sol Ring")).getD noSourceSentinelId
  let cpId := (cands.find? fun cid => (g3.findObject? cid).any (fun o : GameObject => o.printed.name == "Cranial Plating")).getD noSourceSentinelId
  let redId := (cands.find? fun cid => (g3.findObject? cid).any (fun o : GameObject => o.printed.name == "Test Red Relic Brc")).getD noSourceSentinelId
  let overBudgetRejected := !(g3.apply ⟨0⟩ (.choosePermanents #[redId])).isOk
  let g4 := Idle.settle (mustApply g3 ⟨0⟩ (.choosePermanents #[srId, cpId])) 20
  overBudgetRejected && onBattlefield g4 "Sol Ring" && onBattlefield g4 "Cranial Plating"

/-! ### 27. Staff of Titania (ruling 16332) -/

#guard
  -- Attacking equipped creature creates a 1/1 green Forest Dryad land creature token
  let g0 := addPermanent (addPermanent brcMain staffOfTitania ⟨0⟩ ⟨0⟩) grizzlyBears ⟨0⟩ ⟨0⟩
  let staff := namedPermanent g0 "Staff of Titania"
  let bear := namedPermanent g0 "Grizzly Bears"
  let g0 := g0.attachSourceToWithExpiry staff bear
  let g1 := skipToPending g0 .declareAttackers 40
  let g2 := Idle.settle (mustApply g1 ⟨0⟩ (.declareAttackers #[bear.id])) 20
  let dryad? := g2.battlefield.find? (fun o => o.printed.isToken && g2.hasSubtype o .dryad)
  match dryad? with
  | some d => g2.isLand d && g2.isCreature d && g2.hasSubtype d .forest && g2.hasSubtype d .dryad
  | none => false

/-! ### 28. Tawnos, Solemn Survivor (rulings 16317, 16331, 16355, 16384 — `.costPaidExiled`!) -/

#guard
  -- Ability 2 sacrifices 2 artifact tokens AND exiles a creature card from graveyard; copies ONLY the exiled card as an artifact in addition!
  let g0 := withWhiteMana (withBlueMana (withBlackMana (addToGraveyard (addPermanent brcMain tawnosSolemnSurvivor ⟨0⟩ ⟨0⟩) grizzlyBears ⟨0⟩) ⟨0⟩ 2) ⟨0⟩ 2) ⟨0⟩ 2
  let (g0, t1) := g0.createToken ⟨0⟩ treasureToken
  let (g0, t2) := g0.createToken ⟨0⟩ treasureToken
  let tawnos := namedPermanent g0 "Tawnos, Solemn Survivor"
  let gyBear := namedGraveyardCard g0 ⟨0⟩ "Grizzly Bears"
  let g1 := mustApply g0 ⟨0⟩ (.activate tawnos.id 1)
  let g2 := mustApply g1 ⟨0⟩ .pay
  let g3 := mustApply g2 ⟨0⟩ (.choosePermanents #[t1.id, t2.id])
  let g4 := Idle.settle (mustApply g3 ⟨0⟩ (.choosePermanents #[gyBear.id])) 20
  let bearTok? := g4.battlefield.find? (fun o => o.printed.isToken && g4.name o == "Grizzly Bears")
  let treasureStill := g4.battlefield.any (fun o => g4.hasSubtype o .treasure)
  match bearTok? with
  | some bt => g4.isArtifact bt && g4.isCreature bt && !treasureStill
  | none => false

/-! ### 29. The Archimandrite (rulings 16370, 16391) -/

#guard
  -- Ruling 16391: Upkeep with 2 cards in hand (< 4) gains 0 life and loses 0 life!
  -- Ruling 16370: Tap-three ability can tap summoning-sick creatures including The Archimandrite itself!
  let g0 := addPermanent (addPermanent (addPermanent brcMain theArchimandrite ⟨0⟩ ⟨0⟩)
    discipleOfCaelusNin ⟨0⟩ ⟨0⟩) tawnosSolemnSurvivor ⟨0⟩ ⟨0⟩
  let g0 := addToHand (addToHand g0 grizzlyBears ⟨0⟩) hillGiant ⟨0⟩
  -- Note: Disciple is Wizard, so add a third Advisor/Artificer/Monk (Digsite Engineer = Dwarf Artificer)
  let g0 := addPermanent g0 digsiteEngineer ⟨0⟩ ⟨0⟩
  let arch := namedPermanent g0 "The Archimandrite"
  let taw := namedPermanent g0 "Tawnos, Solemn Survivor"
  let dig := namedPermanent g0 "Digsite Engineer"
  let handBefore := (g0.player ⟨0⟩).hand.size
  let g1 := mustApply g0 ⟨0⟩ (.activate arch.id 0)
  let g2 := Idle.settle (mustApply g1 ⟨0⟩ (.choosePermanents #[arch.id, taw.id, dig.id])) 20
  (g2.player ⟨0⟩).hand.size == handBefore + 1 && (g2.player ⟨0⟩).life == 20

/-! ### 30. The Brothers' War (Ch I Powerstones, Ch II 3-player dynamic mutual attack, Ch III two distinct targets) -/

#guard
  -- Ch II in 3-player game: P0 chooses P1 and P2; P1's creature MUST attack P2 (cannot attack P0 or skip attacking)!
  let g0 := withRedMana (addToHand (addPermanent brcMain3p grizzlyBears ⟨1⟩ ⟨1⟩) theBrothersWar ⟨0⟩) ⟨0⟩ 4
  let tbw := handCardNamed g0 ⟨0⟩ "The Brothers' War"
  let g1 := Idle.settle (mustApply (mustApply g0 ⟨0⟩ (.cast tbw.id)) ⟨0⟩ .pay) 20
  let pstones := (g1.battlefield.filter (fun o => o.printed.isToken && g1.hasSubtype o .powerstone && o.status.tapped)).size
  -- Add 2nd lore counter to trigger Ch II, choose P1 and P2
  let g2 := (g1.addOneLoreCounter (namedPermanent g1 "The Brothers' War")).receivePriority ⟨0⟩
  let g3 := Idle.settle (mustApply g2 ⟨0⟩ (.targets #[.player ⟨1⟩, .player ⟨2⟩])) 20
  -- Advance to P1's declare attackers step
  let g4 := skipToPending (advanceToNextTurnMainBrc g3 ⟨1⟩ 4) .declareAttackers 40
  let bear := namedPermanent g4 "Grizzly Bears"
  let skipRejected := !(g4.apply ⟨1⟩ (.declareAttackers #[])).isOk
  let attackP0Rejected := !(g4.apply ⟨1⟩ (.declareAttackers #[bear.id] (some ⟨0⟩))).isOk
  let attackP2Ok := (g4.apply ⟨1⟩ (.declareAttackers #[bear.id] (some ⟨2⟩))).isOk
  pstones == 2 && skipRejected && attackP0Rejected && attackP2Ok

#guard
  -- Ch III deals damage equal to artifacts controlled to up to two DISTINCT targets (duplicate target rejected!)
  let g0 := addPermanent (addPermanent (addPermanent brcMain theBrothersWar ⟨0⟩ ⟨0⟩) solRing ⟨0⟩ ⟨0⟩) cranialPlating ⟨0⟩ ⟨0⟩
  -- Advance Ch I (creates 2 Powerstones), then Ch II (explicitly choose both players), then Ch III
  let g1 := Idle.settle ((g0.addOneLoreCounter (namedPermanent g0 "The Brothers' War")).receivePriority ⟨0⟩) 20
  let g2a := (g1.addOneLoreCounter (namedPermanent g1 "The Brothers' War")).receivePriority ⟨0⟩
  let g2b := Idle.settle (mustApply g2a ⟨0⟩ (.targets #[.player ⟨1⟩, .player ⟨0⟩])) 20
  let g3 := (g2b.addOneLoreCounter (namedPermanent g2b "The Brothers' War")).receivePriority ⟨0⟩
  let g3b := mustApply g3 ⟨0⟩ (.target (.player ⟨1⟩))
  let sameTargetRejected := !(g3b.apply ⟨0⟩ (.target (.player ⟨1⟩))).isOk
  let g4 := Idle.settle (mustApply g3b ⟨0⟩ (.target (.player ⟨0⟩))) 20
  -- Sol Ring + Cranial Plating + 2 Powerstones from Ch I = 4 artifacts -> 4 damage to each target (20 -> 16)
  sameTargetRejected && (g4.player ⟨1⟩).life == 16 && (g4.player ⟨0⟩).life == 16

/-! ### 31. Wire Surgeons (ruling 16345 — grantEncoreEqualManaCost) -/

#guard
  -- Artifact creature card in graveyard gains Encore equal to its mana cost ({2}{B}); activating exiles it and creates token copy attacking opponent!
  let g0 := withBlackMana (addToGraveyard (addPermanent brcMain wireSurgeons ⟨0⟩ ⟨0⟩) testBrcArtifactCreature2 ⟨0⟩) ⟨0⟩ 4
  let gyBot := namedGraveyardCard g0 ⟨0⟩ "Test Art Bot Brc"
  let hasEnc := (g0.currentKeywords gyBot).any (fun | .encore _ => true | _ => false)
  let g1 := Idle.settle (mustApply (mustApply g0 ⟨0⟩ (.activate gyBot.id 0)) ⟨0⟩ .pay) 20
  let botTok? := g1.battlefield.find? (fun o => o.printed.isToken && g1.name o == "Test Art Bot Brc")
  let exiledOrig := g1.objects.any (fun o => o.zone == .exile && o.printed.name == "Test Art Bot Brc")
  hasEnc && exiledOrig && botTok?.isSome

/-! ### 32. Wondrous Crucible (rulings 16353, 16360, 16374) -/

#guard
  -- End step mills 2, exiles nonland card at random, casts free copy while original stays exiled
  let g0 := addPermanent brcMain wondrousCrucible ⟨0⟩ ⟨0⟩
  let g0 := addToLibraryTop (addToLibraryTop g0 solRing ⟨0⟩) forest ⟨0⟩
  let g1 := skipTo g0 .end 30
  let g2 := stepToChoiceBrc g1 20
  let copyId := match g2.objects.find? (fun o => o.zone == .exile && o.isCopy && o.printed.name == "Sol Ring") with
    | some o => o.id
    | none => noSourceSentinelId
  let g3 := Idle.settle (payIfNeededBrc (mustApply g2 ⟨0⟩ (.cast copyId)) ⟨0⟩) 30
  let srTok := g3.battlefield.any (fun o => o.printed.isToken && g3.name o == "Sol Ring")
  let srStillExiled := g3.objects.any (fun o => o.zone == .exile && !o.isCopy && o.printed.name == "Sol Ring")
  srTok && srStillExiled

/-! ### 33. Wreck Hunter (ETB target player -> tapped Powerstone tokens for nonland cards put into THAT player's graveyard from battlefield this turn) -/

#guard
  -- Two nonland permanents of P1 die this turn; P0 flashes Wreck Hunter targeting P1 -> creates 2 tapped Powerstone tokens!
  let g0 := withBlackMana (addToHand (addPermanent (addPermanent brcMain grizzlyBears ⟨1⟩ ⟨1⟩) hillGiant ⟨1⟩ ⟨1⟩) wreckHunter ⟨0⟩) ⟨0⟩ 2
  let g1 := g0.destroyPermanent (namedPermanent g0 "Grizzly Bears")
  let g2 := g1.destroyPermanent (namedPermanent g1 "Hill Giant")
  let wh := handCardNamed g2 ⟨0⟩ "Wreck Hunter"
  let g3 := mustApply (mustApply g2 ⟨0⟩ (.cast wh.id)) ⟨0⟩ .pay
  let g4 := passBoth g3 -- resolves Wreck Hunter, ETB trigger needs target player
  let g5 := Idle.settle (mustApply g4 ⟨0⟩ (.target (.player ⟨1⟩))) 20
  let pstones := (g5.battlefield.filter (fun o => o.printed.isToken && g5.hasSubtype o .powerstone && o.status.tapped)).size
  pstones == 2

end Mtg.Engine.BrcRulingTests.Part2
