import Mtg.Engine.Catalog
import Mtg.Engine.Catalog.Fallout
import Mtg.Engine.Catalog.DuskmournCommander
import Mtg.Engine.Catalog.BloomburrowCommander
import Mtg.Engine.Game
import Mtg.Engine.Agent
import Mtg.Engine.Deck
import Mtg.Engine.OracleData
import Mtg.Engine.Tests.Common
import Mtg.Engine.Tests.RulingLookup

/-!
# Magic: The Gathering—Fallout (PIP) Oracle rulings table invariants & gameplay checks

Every official Gatherer judge ruling for *Magic: The Gathering—Fallout* (PIP) is
recorded in `uniqueOracleRulings` (549 unique comments across 234 ruled cards / 1002
card-ruling pairs: 284 new PIP rulings `11152–11435` plus 265 shared with earlier sets).
Full PIP catalog-to-ruling card-name coverage and `modellingError?` checks run natively
in `Mtg/OracleRoundtrip.lean`.

Live `Game` checks in `Part2` exercise official Gatherer PIP rulings and mechanics across:
- **Radiation (CR 729.1)**: inherent precombat main trigger, nonland mill life loss and rad
  counter removal, land mill no loss, fewer library cards than rad counters, exile-replacement
  mill (`Rest in Peace`-style), **Strong, the Brutish Thespian** life gain, **The Wise Mothman**
  batched nonland-mill +1/+1 counters, **Screeching Scorchbeast**, **Bloatfly Swarm** (including
  CR 615.12 unpreventable damage), **Survivor's Med Kit** RadAway, **Mariposa Military Base**
  optional tapped ETB with rad counters, and **Nuclear Fallout**.
- **Harold and Bob, First Numens**: returns as an Aura enchanting a Forest you control with
  `{T}: Add three mana of any one color. You get two rad counters.` and loses all other
  abilities; stays in graveyard if you control no Forest.
- **Enlist (CR 702.154a) & Aradesh, the Founder**: summoning-sick exclusion, haste inclusion,
  `+X/+0` resolution trigger, and Aradesh's intervening-if `"if it enlisted a creature this combat"`.
- **Fortify (CR 301.6) & C.A.M.P.**: attaching to a land, mana-color-sharing Junk token trigger,
  and SBA unattachment when the fortified land becomes a creature or leaves the battlefield.
- **Mutate (CR 702.140 / 731) & Gemrazer**: mutating over vs. under, Layer 1a merged abilities,
  `mutates` trigger, illegal-target fallback onto the battlefield, and CR 731.3c component split
  when leaving the battlefield.
- **Split + Fuse (`Wear // Tear`) & Adventure (`James, Wandering Dad // Follow Him`)**.
- **Mr. House, President and CEO** (Treasure-mana extra d6 rolls and die-roll triggers) and
  **Luck Bobblehead** (`evenCount` Treasures).
- **V.A.T.S.** (equal toughness targeting, toughness-change fizzle, and surviving-target destruction),
  **Battle of Hoover Dam** & **Struggle for Project Purity** (enter anchor choices),
  **Expert-Level Safe** (secret number match/mismatch), **Vault 11: Voter's Dilemma** (secret
  up-to-one vote destroying tied creatures or drawing when no creature gets votes),
  **Vault 21: House Gambit** (matching mana values), **Cait, Cage Brawler**, **Cass, Hand of
  Vengeance**, **Three Dog, Galaxy News DJ**, **Strong Back**, **Lily Bowen, Raging Grandma**,
  **Overseer of Vault 76**, **Mysterious Stranger**, **Mutational Advantage**, and
  **Desdemona, Freedom's Edge**.
-/

namespace Mtg.Engine.PipRulingTests.Part1
open Mtg.Engine

#guard uniqueOracleRulingCount == 13704
#guard uniquePipOracleRulingCount == 549
#guard uniquePipOracleRulings.all (fun r => (pipRuling r.id).id == r.id)
#guard uniquePipOracleRulings.all (fun r => r.sets.any (· == "pip"))
#guard (uniquePipOracleRulings.filter (fun r => r.id ≥ 11152)).size == 284

/-! ### Complete verbatim check for all 284 new PIP rulings (11152–11435) -/

#guard (checkRulingComments #[
  (11152, "\"Do this only once each turn\" lets you choose whether or not to create the appro"),
  (11153, "\"Shield\" is not an ability that permanents have and shield counters are not keyw"),
  (11154, "A creature attacks alone if it's the only creature declared as an attacker durin"),
  (11155, "A creature that's both a Zombie and a Mutant will get +X/+X only once from Hanco"),
  (11156, "A creature with exploit \"exploits a creature\" when the controller of an exploit "),
  (11157, "A creature you control that's both a Zombie and a Mutant will get only two +1/+1"),
  (11158, "A permanent that's both a Rogue and a Snake is counted only once for Butch DeLor"),
  (11159, "A token that's a copy of Harold and Bob won't return to the battlefield from its"),
  (11160, "A token that's not a copy of something else normally won't have a mana cost. Any"),
  (11161, "Activated abilities contain a colon. They're generally written \"[Cost]: [Effect]"),
  (11162, "Activating Agility Bobblehead's last ability targeting a creature that has alrea"),
  (11163, "After an escaped permanent spell resolves, it enters the battlefield and will re"),
  (11164, "Almost Perfect overwrites all previous effects that set the creature's base powe"),
  (11165, "Although the creature you put onto the battlefield is attacking, it was never de"),
  (11166, "Although the token is attacking, it was never declared as an attacking creature."),
  (11167, "An \"attacking creature\" is one that has been declared as an attacker or put onto"),
  (11168, "An Aura put onto the battlefield this way can't enchant an artifact or enchantme"),
  (11169, "Any effects (such as proliferate) that interact with counters a player gets, has"),
  (11170, "Any enters-the-battlefield abilities of the copied Aura will trigger when the to"),
  (11171, "Any enters-the-battlefield abilities of the copied creature will trigger when Sy"),
  (11172, "Aradesh's last ability has an intervening if clause. If a creature that attacks "),
  (11173, "As Codsworth's last ability resolves, if the target Aura or Equipment can't lega"),
  (11174, "As Single Combat resolves, first the player whose turn it is chooses a creature "),
  (11175, "As the enters-the-battlefield ability is resolving, any targets that couldn't be"),
  (11176, "Attaching Silver Shroud Costume to a creature that has already been blocked won'"),
  (11177, "Because damage remains marked on a creature until the damage is removed as the t"),
  (11178, "Because damage remains marked on a creature until the damage is removed as the t"),
  (11179, "Before secret votes are revealed, players may announce how they intend to vote, "),
  (11180, "Bighorner Rancher's second ability is a mana ability. It doesn't use the stack a"),
  (11181, "Both triggered abilities trigger at the same time. You may put them on the stack"),
  (11182, "Captain of the Watch grants +1/+1 and vigilance to all other Soldier creatures y"),
  (11183, "Crucible of Worlds doesn't allow you to activate abilities (such as cycling) of "),
  (11184, "Crucible of Worlds doesn't change the times when you can play those land cards. "),
  (11185, "Curie's last ability refers to the exiled creature, not the exiled card. In most"),
  (11186, "Curie's last ability won't copy whether the exiled creature was tapped or untapp"),
  (11187, "Dr. Madison Li's first ability resolves before the spell that caused it to trigg"),
  (11188, "Effects that modify a creature's power and/or toughness will still apply to the "),
  (11189, "Effects that modify a creature's power and/or toughness, such as the effect of t"),
  (11190, "Either of Ayula's modes can target any Bear you control, not just the Bear that "),
  (11191, "Entrapment Maneuver doesn't target the creature to be sacrificed. The target pla"),
  (11192, "Except for being a Synth artifact creature in addition to its other types, Synth"),
  (11193, "Except for the noted exceptions, the token copies exactly what was printed on th"),
  (11194, "Exiling the creature card with scavenge is part of the cost of activating the sc"),
  (11195, "For Ayula's second mode, if either target isn't a creature or is otherwise an il"),
  (11196, "For a planeswalker, excess damage means damage in excess of the planeswalker's l"),
  (11197, "For example, if you pay Securitron Squadron's squad cost three times, then you'l"),
  (11198, "For example, when Legate Lanius's first ability resolves, an opponent who contro"),
  (11199, "Fortification is to lands what Equipment is to creatures. Except for the differe"),
  (11200, "Fraying Sanity's triggered ability counts the number of cards that were put into"),
  (11201, "Getting the mana is not optional."),
  (11202, "If Agent Frank Horrigan enters the battlefield attacking, it doesn't have indest"),
  (11203, "If Assemble the Legion isn't on the battlefield when its ability resolves, use t"),
  (11204, "If Colonel Autumn isn't on the battlefield as an exploit ability of a creature y"),
  (11205, "If Craig Boone is no longer on the battlefield when the reflexive triggered abil"),
  (11206, "If Curie is no longer on the battlefield when its first ability resolves, use it"),
  (11207, "If Ian the Reckless isn't modified when it attacks, its ability won't trigger at"),
  (11208, "If Ian the Reckless leaves the battlefield before its last ability resolves, as "),
  (11209, "If Infesting Radroach is milled at the same time an opponent mills a nonland car"),
  (11210, "If Mantle of the Ancients becomes attached to a different creature in response t"),
  (11211, "If Mantle of the Ancients leaves the battlefield before its enters-the-battlefie"),
  (11212, "If Overseer of Vault 76 and one or more other creatures with power 3 or less ent"),
  (11213, "If Paladin Elizabeth Taggerdy is no longer on the battlefield when its battalion"),
  (11214, "If Plasma Caster is no longer on the battlefield or no longer attached to the sa"),
  (11215, "If Pre-War Formalwear can't be attached to the permanent returned to the battlef"),
  (11216, "If Securitron Squadron enters the battlefield at the same time as one or more cr"),
  (11217, "If Vault 13 leaves the battlefield before its first chapter ability resolves, th"),
  (11218, "If Vault 87 leaves the battlefield before its first chapter ability resolves, yo"),
  (11219, "If Watchful Radstag leaves the battlefield before its last ability resolves, the"),
  (11220, "If Yes Man isn't on the battlefield as its first ability resolves, or if the tar"),
  (11221, "If a card in your hand has {X} in its mana cost, X is 0."),
  (11222, "If a card you discard has {X} in its mana cost, X is considered to be 0."),
  (11223, "If a creature card has multiple instances of scavenge, you can activate either a"),
  (11224, "If a creature has a characteristic-defining ability that sets its power, indicat"),
  (11225, "If a creature's power is less than 0 when it's doubled, instead that creature ge"),
  (11226, "If a nonartifact, noncreature permanent (such as a planeswalker) would enter the"),
  (11227, "If a nontoken permanent that's a copy of Harold and Bob dies while it's a creatu"),
  (11228, "If a permanent has {X} in its mana cost, X is 0 when determining its mana value."),
  (11229, "If a player has fewer cards remaining in their library than the number of rad co"),
  (11230, "If a player is instructed to mill more than one card, Glowing One's last ability"),
  (11231, "If a player is instructed to put a card into their graveyard from their library "),
  (11232, "If a player is instructed to put a card into their graveyard from their library "),
  (11233, "If an Aura can be returned to the battlefield with Open the Vaults, it must be, "),
  (11234, "If an activated ability of a card in exile with a brain counter on it references"),
  (11235, "If an artifact or Human card is put into your graveyard during your main phase a"),
  (11236, "If an artifact or creature you control would enter the battlefield with a number"),
  (11237, "If an effect includes multiple instructions to put one or more counters on an ar"),
  (11238, "If an effect instructs you to \"double\" a creature's power, that creature gets +X"),
  (11239, "If an effect refers to a Clue, it means any Clue artifact, not just a Clue artif"),
  (11240, "If an effect refers to a Food, it means any Food artifact, not just a Food artif"),
  (11241, "If an effect refers to a Food, it means any Food artifact, not just a Food artif"),
  (11242, "If damage that can't be prevented is dealt to Bloatfly Swarm, you still remove t"),
  (11243, "If either target of Codsworth's last ability is an illegal target as the ability"),
  (11244, "If lethal damage is dealt to Strong, its enrage ability triggers. Strong leaves "),
  (11245, "If more than one player is instructed to mill at the same time (by the activated"),
  (11246, "If more than one player is instructed to mill at the same time (by the activated"),
  (11247, "If multiple artifact creatures you control attack, Assaultron Dominator's last a"),
  (11248, "If multiple players have Auras in their graveyards, the player whose turn it is "),
  (11249, "If multiple sources deal damage to Strong at the same time, most likely because "),
  (11250, "If one of the Aura tokens being created couldn't legally be attached to the appr"),
  (11251, "If the ability granted by Well Rested triggers in an untap step, it goes onto th"),
  (11252, "If the card exiled with Armory Paladin's last ability is an Aura or Equipment ca"),
  (11253, "If the copied Aura had {X} in its mana cost, X is 0."),
  (11254, "If the copied Aura was copying something else, the tokens enter the battlefield "),
  (11255, "If the copied creature is a token, Synth Infiltrator copies the original charact"),
  (11256, "If the copied creature is a token, the token that's created copies the original "),
  (11257, "If the copied creature is copying something else, then Synth Infiltrator enters "),
  (11258, "If the copied creature is copying something else, then the token enters the batt"),
  (11259, "If the creature Grim Reaper's Sprint would enchant is an illegal target by the t"),
  (11260, "If the creature card you scavenge has {X} in its mana cost, X is 0."),
  (11261, "If the fortified land produced more than one color of mana, you'll create a Junk"),
  (11262, "If the number of attacking creatures isn't greater than the number of quest coun"),
  (11263, "If the opponent doesn't control more creatures than you as their end step begins"),
  (11264, "If the spell resolves but the creature with squad leaves the battlefield before "),
  (11265, "If the target creature is an illegal target as Red Death's ability tries to reso"),
  (11266, "If the target creature is no longer on the battlefield or no longer blocking the"),
  (11267, "If the target land is an illegal target as Preston Garvey's first ability tries "),
  (11268, "If the target nonbasic land is an illegal target as The Motherlode's reflexive t"),
  (11269, "If there's nothing for Harold and Bob to legally enchant, it remains in its owne"),
  (11270, "If you \"double\" a creature's power more than once in a turn, each doubling effec"),
  (11271, "If you are instructed to put a card into your graveyard from your library withou"),
  (11272, "If you cast Entrapment Maneuver after combat damage has been dealt, only creatur"),
  (11273, "If you cast a spell \"without paying its mana cost,\" you can't choose to cast it "),
  (11274, "If you cast a spell from among cards in your graveyard that were milled this tur"),
  (11275, "If you cast a spell from among cards in your graveyard that were milled this tur"),
  (11276, "If you cast a spell with its escape permission, you can't choose to apply any ot"),
  (11277, "If you cast an artifact or Human spell from your graveyard using another permiss"),
  (11278, "If you cast one artifact or Human spell from your graveyard and then have a new "),
  (11279, "If you choose just one target for V.A.T.S., that creature will be destroyed when"),
  (11280, "If you control Harold and Bob, you'll return it to the battlefield when it dies "),
  (11281, "If you control both an artifact and an enchantment, you will draw two cards. If "),
  (11282, "If you control two Winding Constrictors, the number of counters placed on the ar"),
  (11283, "If you don't cast the exiled cards, they remain exiled. They can't be cast on la"),
  (11284, "If you lose control of Kellogg before its last ability resolves, you won't gain "),
  (11285, "If you proliferate twice, you don't have to choose the same set of players and/o"),
  (11286, "If you somehow can't discard a card (probably because you had no cards in hand a"),
  (11287, "If you somehow control Battle of Hoover Dam and no choice was made for it (perha"),
  (11288, "If you somehow control Struggle for Project Purity and no choice was made for it"),
  (11289, "If you would get counters of multiple kinds at the same time, Winding Constricto"),
  (11290, "If you've chosen both modes and one of Crush Contraband's targets becomes an ill"),
  (11291, "If, for some reason, the creature doesn't have the squad ability when it's on th"),
  (11292, "Improvise doesn't change Bottle-Cap Blast's mana cost or mana value, and it can'"),
  (11293, "Improvise doesn't change Synth Infiltrator's mana cost or mana value, and it can"),
  (11294, "In a game using the shared team turns option, such as an Archenemy or Two-Headed"),
  (11295, "In a multiplayer game, if you leave the game after Single Combat resolves but be"),
  (11296, "In the rare case that the target land is a legal target as Preston Garvey's firs"),
  (11297, "In the rare case where more than two quest counters are placed on Craig Boone be"),
  (11298, "In the rare case where the legal targets no longer all have equal toughness (pro"),
  (11299, "In the unusual case where one player owns multiple cards exiled with Vault 13 th"),
  (11300, "It doesn't matter what happens to the enlisted creature after Aradesh's last abi"),
  (11301, "Keep track of how many energy counters each player has. Potential ways to track "),
  (11302, "Keep track of how many rad counters each player has. Potential ways to track thi"),
  (11303, "Masterwork of Ingenuity enters the battlefield unattached. It doesn't enter atta"),
  (11304, "Multiple instances of double strike do not increase the number of strikes. That "),
  (11305, "Multiple instances of menace are redundant. The same is true for trample and lif"),
  (11306, "No player votes until Vault 11's last ability resolves. Any responses to the abi"),
  (11307, "Normally, a creature's base power is the power printed on the card, or, for a to"),
  (11308, "Nuka-Cola Vending Machine's last ability triggers whenever you sacrifice a Food "),
  (11309, "Once Armory Paladin's last ability resolves, it doesn't matter what happens to A"),
  (11310, "Once Nick Valentine has been blocked, making the blocking creature stop being an"),
  (11311, "Once Nightkin Ambusher has been blocked, giving the defending player a rad count"),
  (11312, "Once Paladin Elizabeth Taggerdy's battalion ability has triggered, it doesn't ma"),
  (11313, "Once Sentinel Sarah Lyons's battalion ability has triggered, it doesn't matter h"),
  (11314, "Once a commander's ward ability has triggered, causing that commander to lose wa"),
  (11315, "Once a creature's ward ability has triggered, causing that creature to lose ward"),
  (11316, "Once an artifact enters the battlefield under your control in a given turn, it d"),
  (11317, "Once an artifact enters the battlefield under your control in a given turn, it d"),
  (11318, "Once the equipped creature has been blocked, changing its color or the blocking "),
  (11319, "Once you announce that you're casting Lumbering Megasloth, no player may take ac"),
  (11320, "Once you announce that you're casting Ruthless Radrat, no player may take action"),
  (11321, "Once you announce that you're casting Sentry Bot, no player may take actions unt"),
  (11322, "Once you begin to cast the spell, losing control of Arcade Gannon won't affect t"),
  (11323, "Once you begin to cast the spell, losing control of Raul won't affect the spell."),
  (11324, "Only creatures are Humans. Planeswalkers such as Lukka and Narset who represent "),
  (11325, "Overseer of Vault 76's last ability lets you choose to remove exactly three ques"),
  (11326, "Piper Wright's last ability triggers whenever you sacrifice a Clue for any reaso"),
  (11327, "Players can't take actions between the time the creature is randomly chosen and "),
  (11328, "Rad counters are a kind of counter that a player may have. They're not associate"),
  (11329, "Rad counters don't go away as steps, phases, or turns end. They only go away whe"),
  (11330, "Red Death's ability isn't a mana ability even though it causes you to add mana. "),
  (11331, "Removing a shield counter when a permanent would be dealt damage or destroyed is"),
  (11332, "Removing a shield counter when a permanent would be dealt damage or destroyed is"),
  (11333, "Rex gains only activated abilities. It doesn't gain triggered abilities or stati"),
  (11334, "Rose's last ability triggers when you sacrifice a Junk for any reason, not just "),
  (11335, "Sentinel Sarah Lyons doesn't have to have been on the battlefield at the point i"),
  (11336, "Sentinel Sarah Lyons's second ability only cares if one or more artifacts entere"),
  (11337, "Shaun's last ability will exile all Synth tokens you control, not just Synth tok"),
  (11338, "Shield counters don't prevent players from sacrificing permanents."),
  (11339, "Sierra's last ability triggers whenever you sacrifice a Food for any reason, not"),
  (11340, "Similarly, the power of the creature attacking you is checked only when MacCread"),
  (11341, "Since Three Dog's reflexive triggered ability doesn't target, Aura tokens create"),
  (11342, "Some Equipment creature cards in other sets have reconfigure, a different abilit"),
  (11343, "Some cards from other releases may instruct you to roll dice other than six-side"),
  (11344, "Some creatures have base power 0 and an ability that gives them a bonus based on"),
  (11345, "Some spells and abilities that cause you to proliferate may require targets. If "),
  (11346, "Some spells and abilities that create Junk tokens may require targets. If each t"),
  (11347, "Stolen Strategy doesn't change when you can cast the exiled card. For example, i"),
  (11348, "Strong Back's abilities reduce only the amount of generic mana in equip abilitie"),
  (11349, "Strong Back's third ability won't reduce its own cost."),
  (11350, "Strong's last ability changes what happens when the inherent triggered ability a"),
  (11351, "The Aura or Equipment you target with Codsworth's last ability doesn't have to b"),
  (11352, "The Master's last ability will override any characteristic-defining abilities th"),
  (11353, "The Motherlode's reflexive triggered ability prevents all creatures without flyi"),
  (11354, "The Soldier tokens created by Caesar's ability enter the battlefield tapped and "),
  (11355, "The ability that causes Agent Frank Horrigan to have indestructible starts to ap"),
  (11356, "The ability that defines Brotherhood Vertibird's power works in all zones, not j"),
  (11357, "The ability that defines Robobrain War Mind's power functions in all zones, not "),
  (11358, "The amount of life you gain from Bighorner Rancher's last ability is determined "),
  (11359, "The attacking player chooses whether to tap a creature for an enlist ability imm"),
  (11360, "The card you return with Dogmeat's first ability doesn't have to be one of the c"),
  (11361, "The cards are milled all at once, which means abilities that trigger \"whenever o"),
  (11362, "The copies of Radstorm created by its storm ability are put directly onto the st"),
  (11363, "The cost-reduction ability of Lumbering Megasloth doesn't change its mana cost o"),
  (11364, "The cost-reduction ability of Sentry Bot doesn't change its mana cost or mana va"),
  (11365, "The creature chosen at random isn't targeted, so a creature with shroud or an op"),
  (11366, "The die rolls caused by Mr. House's last ability have no inherent effect. Abilit"),
  (11367, "The effect of Cathedral Acolyte's first ability applies to any creature you cont"),
  (11368, "The number of counters that a card's scavenge ability puts on a creature is base"),
  (11369, "The number of rad counters the attacking player gets when the \"Enclave\" triggere"),
  (11370, "The power of your attacking creature is checked only when MacCready's first abil"),
  (11371, "The set of creatures affected by Paladin Danse's last ability is determined as t"),
  (11372, "The set of permanents affected by Mutational Advantage is determined at the time"),
  (11373, "The target of Vault 87's first chapter ability only needs to be a non-Mutant whe"),
  (11374, "The three attacking creatures don't have to be attacking the same player, planes"),
  (11375, "The token copy will have Watchful Radstag's abilities. It will also be able to c"),
  (11376, "The token copy won't copy counters or damage marked on Watchful Radstag, nor wil"),
  (11377, "The token enters the battlefield unattached."),
  (11378, "The token has all three of Bloodforged Battle-Axe's abilities, including the one"),
  (11379, "The token will enter the battlefield and then have counters put on it. In most c"),
  (11380, "The tokens copy exactly what was printed on the original Aura and nothing else ("),
  (11381, "The value of X is calculated only once, as Charisma Bobblehead's last ability re"),
  (11382, "The value of X is determined only as Fraying Sanity's triggered ability resolves"),
  (11383, "The value of X is determined only once, as Intelligence Bobblehead's last abilit"),
  (11384, "The value of X is determined only once, as Luck Bobblehead's last ability resolv"),
  (11385, "The value of X is determined only once, as Perception Bobblehead's last ability "),
  (11386, "The value of X is determined only once, as Strength Bobblehead's last ability re"),
  (11387, "There is an inherent triggered ability associated with having rad counters. This"),
  (11388, "To determine how many Soldier tokens are created, use the toughness of the sacri"),
  (11389, "To double the number of +1/+1 counters on Lily Bowen, put a number of +1/+1 coun"),
  (11390, "To enlist a creature, that creature must be untapped, it must not be attacking ("),
  (11391, "To secretly choose the numbers, you and the target opponent should each write do"),
  (11392, "To secretly vote, each player writes down their chosen option without showing it"),
  (11393, "Use Feral Ghoul's power as it last existed on the battlefield to determine how m"),
  (11394, "Use the greatest power among Mutants you control as Vault 87's last ability reso"),
  (11395, "Use the number of artifact creatures you control when Robobrain War Mind's secon"),
  (11396, "Use the number of artifacts you control at the time Sentinel Sarah Lyons's batta"),
  (11397, "Use the number of creatures attacking you as Sentry Bot's third ability resolves"),
  (11398, "Use the number of nonbasic lands the target opponent controls when The Motherlod"),
  (11399, "Use the number of rad counters among all players still in the game when Vault 12"),
  (11400, "Watchful Radstag \"evolves\" when its evolve ability resolves and a +1/+1 counter "),
  (11401, "Watchful Radstag's last ability won't trigger if a +1/+1 counter is put on it fo"),
  (11402, "When Yes Man's controller leaves the game, if that player wasn't its owner, the "),
  (11403, "When Yes Man's owner leaves the game, Yes Man leaves the game along with that pl"),
  (11404, "When a player taps a creature for an attacking creature's enlist ability, that a"),
  (11405, "When you pay {E} equal to the target nonland permanent's mana value during the r"),
  (11406, "While Young Deathclaws is on the battlefield, the scavenge cost of a creature ca"),
  (11407, "While proliferating twice, players can't respond between proliferating the first"),
  (11408, "White Glove Gourmand doesn't need to have been on the battlefield when the Human"),
  (11409, "White Glove Gourmand's last ability will trigger only once during your end step,"),
  (11410, "Winding Constrictor's effect can't apply to itself as it's entering the battlefi"),
  (11411, "You can choose any permanent that has a counter, including ones controlled by op"),
  (11412, "You can choose not to have Synth Infiltrator enter the battlefield as a copy of "),
  (11413, "You can sacrifice the creature with exploit if it's still on the battlefield. If"),
  (11414, "You can't return Aura cards that can't legally be attached to the target creatur"),
  (11415, "You can't sacrifice a Junk token to pay multiple costs. For example, you can't s"),
  (11416, "You can't spend mana generated by Codsworth's second ability to activate abiliti"),
  (11417, "You can't try to attach an Aura or Equipment to a creature if that Aura or Equip"),
  (11418, "You cast the copy while Mysterious Stranger's last ability is resolving and stil"),
  (11419, "You choose how many targets Agility Bobblehead's last ability has as you activat"),
  (11420, "You choose how many targets Endurance Bobblehead's last ability has as you activ"),
  (11421, "You choose the target of Behemoth of Vault 0's last ability when it triggers, bu"),
  (11422, "You choose whether to cast a spell from among the cards you're looking at as Per"),
  (11423, "You choose whether to sacrifice a creature and which creature to sacrifice as an"),
  (11424, "You choose which player, planeswalker, or battle the creature you put onto the b"),
  (11425, "You declare which player, planeswalker, or battle the token is attacking as you "),
  (11426, "You don't choose a target for Craig Boone's last ability at the time it triggers"),
  (11427, "You don't choose a target nonbasic land at the time The Motherlode's last abilit"),
  (11428, "You don't choose modes or a target for Caesar, Legion's Emperor's ability at the"),
  (11429, "You don't get to look at the cards exiled by Expert-Level Safe's abilities."),
  (11430, "You may tap only one creature for an enlist ability of an attacking creature, an"),
  (11431, "You must follow the normal timing permissions and restrictions of the spell you "),
  (11432, "You pay all costs and follow all normal timing rules for cards played from exile"),
  (11433, "You pay all costs and follow all normal timing rules for the card played from ex"),
  (11434, "You pay all costs and follow all normal timing rules for the card played from ex"),
  (11435, "You win the game only if you rolled 6 exactly seven times while resolving a sing")
]).isNone

end Mtg.Engine.PipRulingTests.Part1

namespace Mtg.Engine.PipRulingTests.Part2
open Mtg.Engine
open Mtg.Engine.Catalog
open Mtg.Engine.Tests

private def pipTestMain : Game :=
  emptyHand (emptyHand (skipTo started .precombatMain 40) ⟨0⟩) ⟨1⟩

private def readyBfPip (g : Game) : Game :=
  { g with objects := g.objects.map fun o =>
    if o.isOnBattlefield then { o with status := { o.status with summoningSick := false } } else o }

private def hasPermanentPip (g : Game) (p : PlayerId) (nm : String) : Bool :=
  (g.permanentsOf p).any (fun o => g.name o == nm)

private def countPermanentsPip (g : Game) (p : PlayerId) (nm : String) : Nat :=
  ((g.permanentsOf p).filter (fun o => g.name o == nm)).size

private def giveRadPip (g : Game) (p : PlayerId) (n : Nat) : Game :=
  g.record (GameEvent.playerCounters g.turnNumber p .rad (.put n) (some p) (.gameRule .radiation))

private def clearLibraryPip (g : Game) (p : PlayerId) : Game :=
  let objs := g.objects.filter fun o => o.zone != Zone.library p
  { g with
    objects := objs
    stateIndex := g.stateIndex.rebuildObjects objs
    players := g.players.map fun (pl : Player) =>
      if pl.id == p then { pl with library := #[] } else pl }

private def advanceToNextOwnStepPip (g : Game) (p : PlayerId) (targetStep : Step) (fuel : Nat := 180) : Game :=
  let startTurn := g.turnNumber
  let rec go (cur : Game) (n : Nat) : Game :=
    match n with
    | 0 => cur
    | k + 1 =>
      if cur.turnNumber > startTurn && cur.activePlayer == p && cur.step == targetStep then cur
      else
        let next :=
          match cur.pending with
          | .none =>
            match cur.apply cur.priority .pass with
            | .ok g' => g'
            | .error _ => cur
          | .declareAttackers => mustApply cur cur.activePlayer (.declareAttackers #[])
          | .declareBlockers => mustApply cur ⟨1 - cur.activePlayer.idx⟩ (.declareBlockers #[])
          | _ => Idle.settle cur 10
        go next k
  go g fuel

private def testRestInPeacePip : CardDef :=
  fromOracle [
    "Graveyard Exiler Test PIP",
    "{1}{W}",
    "Enchantment",
    "If a card or token would be put into a graveyard from anywhere, exile it instead."
  ]

private def testUnprevBurnPip : CardDef :=
  fromOracle [
    "Unpreventable Bolt Test PIP",
    "{1}{R}",
    "Instant",
    "Damage can't be prevented this turn. Unpreventable Bolt Test PIP deals 3 damage to target creature."
  ]

private def testAuraPip : CardDef :=
  fromOracle [
    "Test Blessing PIP",
    "{2}{W}",
    "Enchantment — Aura",
    "Enchant creature",
    "Enchanted creature gets +1/+1."
  ]

private def testEquipPip : CardDef :=
  fromOracle [
    "Test Sword PIP",
    "{1}",
    "Artifact — Equipment",
    "Equipped creature gets +1/+0.",
    "Equip {3}"
  ]

private def testProWhiteCreaturePip : CardDef :=
  fromOracle [
    "White Warder Test PIP",
    "{1}{B}",
    "Creature — Knight",
    "2/2",
    "Protection from white"
  ]

private def testTreasurePip : CardDef :=
  fromOracle [
    "Test Treasure PIP",
    "Artifact — Treasure",
    "{T}, Sacrifice this artifact: Add one mana of any color."
  ]

private def testGiantGrowthPip : CardDef :=
  fromOracle [
    "Test Pump PIP",
    "{G}",
    "Instant",
    "Target creature gets +2/+2 until end of turn."
  ]

/-! ### 1. Radiation (CR 729.1): precombat main trigger, nonland loss, fewer cards, RIP exile, Strong -/

#guard
  -- 3 rad counters, top 4 of library (draw 1 in draw step = Forest, then mill 3 = Bears, Forest, Bolt):
  -- 2 nonland cards milled -> lose 2 life and remove 2 rad counters (1 rad counter remaining).
  let g0 := clearLibraryPip pipTestMain ⟨0⟩
  let g0 := addToLibraryTop (addToLibraryTop (addToLibraryTop (addToLibraryTop g0 lightningBolt ⟨0⟩) forest ⟨0⟩) grizzlyBears ⟨0⟩) forest ⟨0⟩
  let g0 := giveRadPip g0 ⟨0⟩ 3
  let life0 := (g0.player ⟨0⟩).life
  let gMain := advanceToNextOwnStepPip g0 ⟨0⟩ .precombatMain
  let gDone := Idle.settle gMain 40
  (gDone.player ⟨0⟩).life == life0 - 2 &&
    (gDone.player ⟨0⟩).counterCount .rad == 1 &&
    !gDone.over

#guard
  -- Fewer cards in library than rad counters: 4 rad counters, only 3 cards total (draw 1 = Forest, mill 2 = Bears + Forest):
  -- mills 2 cards (1 nonland, 1 land), loses 1 life, removes 1 rad counter (leaving 3), does NOT lose game!
  let g0 := clearLibraryPip pipTestMain ⟨0⟩
  let g0 := addToLibraryTop (addToLibraryTop (addToLibraryTop g0 forest ⟨0⟩) grizzlyBears ⟨0⟩) forest ⟨0⟩
  let g0 := giveRadPip g0 ⟨0⟩ 4
  let life0 := (g0.player ⟨0⟩).life
  let gMain := advanceToNextOwnStepPip g0 ⟨0⟩ .precombatMain
  let gDone := Idle.settle gMain 40
  (gDone.player ⟨0⟩).life == life0 - 1 &&
    (gDone.player ⟨0⟩).counterCount .rad == 3 &&
    !gDone.over

#guard
  -- Rest in Peace replacement: milled nonlands go to exile instead of graveyard, yet radiation
  -- STILL counts them as milled nonland cards -> player loses 2 life and removes 2 rad counters!
  let g0 := addPermanent (clearLibraryPip pipTestMain ⟨0⟩) testRestInPeacePip ⟨1⟩ ⟨1⟩
  let g0 := addToLibraryTop (addToLibraryTop (addToLibraryTop g0 lightningBolt ⟨0⟩) grizzlyBears ⟨0⟩) forest ⟨0⟩
  let g0 := giveRadPip g0 ⟨0⟩ 2
  let life0 := (g0.player ⟨0⟩).life
  let gMain := advanceToNextOwnStepPip g0 ⟨0⟩ .precombatMain
  let gDone := Idle.settle gMain 40
  (gDone.player ⟨0⟩).life == life0 - 2 &&
    (gDone.player ⟨0⟩).counterCount .rad == 0 &&
    (gDone.objects.filter fun o => o.zone == .exile && (gDone.name o == "Grizzly Bears" || gDone.name o == "Lightning Bolt")).size == 2

#guard
  -- Strong, the Brutish Thespian: player GAINS life rather than losing life from radiation,
  -- and still removes rad counters!
  let g0 := addPermanent (clearLibraryPip pipTestMain ⟨0⟩) strongTheBrutishThespian ⟨0⟩ ⟨0⟩
  let g0 := addToLibraryTop (addToLibraryTop (addToLibraryTop g0 lightningBolt ⟨0⟩) grizzlyBears ⟨0⟩) forest ⟨0⟩
  let g0 := giveRadPip g0 ⟨0⟩ 2
  let life0 := (g0.player ⟨0⟩).life
  let gMain := advanceToNextOwnStepPip g0 ⟨0⟩ .precombatMain
  let gDone := Idle.settle gMain 40
  (gDone.player ⟨0⟩).life == life0 + 2 &&
    (gDone.player ⟨0⟩).counterCount .rad == 0

/-! ### 2. The Wise Mothman, Screeching Scorchbeast, Nuclear Fallout, Survivor's Med Kit, Mariposa -/

#guard
  -- The Wise Mothman: batched radiation mill of 2 nonlands triggers Mothman ONCE with X = 2,
  -- putting a +1/+1 counter on each of 2 chosen target creatures!
  let g0 := addPermanent (addPermanent (clearLibraryPip pipTestMain ⟨0⟩) theWiseMothman ⟨0⟩ ⟨0⟩) grizzlyBears ⟨0⟩ ⟨0⟩
  let g0 := addToLibraryTop (addToLibraryTop (addToLibraryTop g0 lightningBolt ⟨0⟩) shock ⟨0⟩) forest ⟨0⟩
  let g0 := giveRadPip g0 ⟨0⟩ 2
  let moth := namedPermanent g0 "The Wise Mothman"
  let bear := namedPermanent g0 "Grizzly Bears"
  let gMain := advanceToNextOwnStepPip g0 ⟨0⟩ .precombatMain
  -- Radiation resolves first; then Mothman triggers and prompts for up to 2 target creatures
  let gAfterRad := passBoth gMain
  let gTargeted :=
    match gAfterRad.pending with
    | .chooseTargets .. =>
      mustApply gAfterRad ⟨0⟩ (.targets #[.permanent moth.id, .permanent bear.id])
    | _ => gAfterRad
  let gDone := Idle.settle gTargeted 40
  (namedPermanent gDone "The Wise Mothman").status.counterCount .plusOnePlusOne == 1 &&
    (namedPermanent gDone "Grizzly Bears").status.counterCount .plusOnePlusOne == 1

#guard
  -- Screeching Scorchbeast: batched radiation mill of 2 nonlands creates 2 Zombie Mutant tokens (once per turn).
  let g0 := addPermanent (clearLibraryPip pipTestMain ⟨0⟩) screechingScorchbeast ⟨0⟩ ⟨0⟩
  let g0 := addToLibraryTop (addToLibraryTop (addToLibraryTop g0 lightningBolt ⟨0⟩) shock ⟨0⟩) forest ⟨0⟩
  let g0 := giveRadPip g0 ⟨0⟩ 2
  let gMain := advanceToNextOwnStepPip g0 ⟨0⟩ .precombatMain
  let gAfterRad := passBoth gMain
  let gAfterTrig := passBoth gAfterRad
  let gAccepted :=
    match gAfterTrig.pending with
    | .resolutionChoice p _ => mustApply gAfterTrig p .accept
    | _ => gAfterTrig
  let gDone := Idle.settle gAccepted 40
  countPermanentsPip gDone ⟨0⟩ "Zombie Mutant" == 2

#guard
  -- Nuclear Fallout (X = 2): creatures get -4/-4 until end of turn (killing 3/3 Hill Giant) and each player gets 2 rad counters.
  let g0 := addPermanent pipTestMain hillGiant ⟨1⟩ ⟨1⟩
  let g0 := withBlackMana (addToHand (g0.addMana ⟨0⟩ .colorless 2) nuclearFallout ⟨0⟩) ⟨0⟩ 2
  let nf := handCardNamed g0 ⟨0⟩ "Nuclear Fallout"
  let g1 := mustApply (mustApply (mustApply g0 ⟨0⟩ (.cast nf.id)) ⟨0⟩ (.chooseX 2)) ⟨0⟩ .pay
  let gDone := Idle.settle g1 40
  !hasPermanentPip gDone ⟨1⟩ "Hill Giant" &&
    (gDone.player ⟨0⟩).counterCount .rad == 2 &&
    (gDone.player ⟨1⟩).counterCount .rad == 2

#guard
  -- Survivor's Med Kit: mode 2 (RadAway) removes all rad counters from target player and sacrifices the Med Kit.
  let g0 := readyBfPip (giveRadPip (addPermanent pipTestMain survivorsMedKit ⟨0⟩ ⟨0⟩) ⟨0⟩ 5)
  let g0 := g0.addMana ⟨0⟩ .colorless 1
  let kit := namedPermanent g0 "Survivor's Med Kit"
  let g1 := mustApply g0 ⟨0⟩ (.activate kit.id 0)
  let g2 := mustApply g1 ⟨0⟩ (.chooseMode 2)
  let g3 := mustApply g2 ⟨0⟩ (.target (.player ⟨0⟩))
  let gDone := Idle.settle (mustApply g3 ⟨0⟩ .pay) 40
  (gDone.player ⟨0⟩).counterCount .rad == 0 &&
    !hasPermanentPip gDone ⟨0⟩ "Survivor's Med Kit"

#guard
  -- Mariposa Military Base: accepting optional enter-tapped gives 2 rad counters; declining enters untapped with 0 rad counters.
  let g0 := addToHand pipTestMain mariposaMilitaryBase ⟨0⟩
  let land := handCardNamed g0 ⟨0⟩ "Mariposa Military Base"
  let gPlay := mustApply g0 ⟨0⟩ (.playLand land.id)
  let gAcc := Idle.settle (mustApply gPlay ⟨0⟩ (.chooseMode 0)) 20
  let gDec := Idle.settle (mustApply gPlay ⟨0⟩ (.chooseMode 1)) 20
  (namedPermanent gAcc "Mariposa Military Base").status.tapped &&
    (gAcc.player ⟨0⟩).counterCount .rad == 2 &&
    !(namedPermanent gDec "Mariposa Military Base").status.tapped &&
    (gDec.player ⟨0⟩).counterCount .rad == 0

/-! ### 3. Bloatfly Swarm (CR 615.12 preventable vs. unpreventable damage) -/

#guard
  -- Bloatfly Swarm enters with 5 +1/+1 counters; Lightning Bolt (3 preventable damage) is prevented,
  -- removes 3 +1/+1 counters (leaving 2), and gives each player 3 rad counters!
  let g0 := withBlackMana (addToHand (pipTestMain.addMana ⟨0⟩ .colorless 3) bloatflySwarm ⟨0⟩) ⟨0⟩ 1
  let bf := handCardNamed g0 ⟨0⟩ "Bloatfly Swarm"
  let g1 := Idle.settle (mustApply (mustApply g0 ⟨0⟩ (.cast bf.id)) ⟨0⟩ .pay) 40
  let swarm := namedPermanent g1 "Bloatfly Swarm"
  let g2 := withRedMana (addToHand g1 lightningBolt ⟨1⟩) ⟨1⟩ 1
  let bolt := handCardNamed g2 ⟨1⟩ "Lightning Bolt"
  let g2 := mustApply g2 ⟨0⟩ .pass
  let g3 := Idle.settle (mustApply (mustApply (mustApply g2 ⟨1⟩ (.cast bolt.id)) ⟨1⟩ (.target (.permanent swarm.id))) ⟨1⟩ .pay) 40
  let swarmAfter := namedPermanent g3 "Bloatfly Swarm"
  swarm.status.counterCount .plusOnePlusOne == 5 &&
    swarmAfter.status.counterCount .plusOnePlusOne == 2 &&
    swarmAfter.status.damage == 0 &&
    (g3.player ⟨0⟩).counterCount .rad == 3 &&
    (g3.player ⟨1⟩).counterCount .rad == 3

#guard
  -- CR 615.12: Unpreventable 3 damage to Bloatfly Swarm (5 +1/+1 counters):
  -- Damage is NOT prevented AND still removes 3 +1/+1 counters (leaving 2/2 with 3 damage -> dies to SBA)
  -- AND still gives each player 3 rad counters!
  let g0 := withBlackMana (addToHand (pipTestMain.addMana ⟨0⟩ .colorless 3) bloatflySwarm ⟨0⟩) ⟨0⟩ 1
  let bf := handCardNamed g0 ⟨0⟩ "Bloatfly Swarm"
  let g1 := Idle.settle (mustApply (mustApply g0 ⟨0⟩ (.cast bf.id)) ⟨0⟩ .pay) 40
  let swarm := namedPermanent g1 "Bloatfly Swarm"
  let g2 := withRedMana (addToHand (g1.addMana ⟨1⟩ .colorless 1) testUnprevBurnPip ⟨1⟩) ⟨1⟩ 1
  let burn := handCardNamed g2 ⟨1⟩ "Unpreventable Bolt Test PIP"
  let g2 := mustApply g2 ⟨0⟩ .pass
  let g3 := Idle.settle (mustApply (mustApply (mustApply g2 ⟨1⟩ (.cast burn.id)) ⟨1⟩ (.target (.permanent swarm.id))) ⟨1⟩ .pay) 40
  !hasPermanentPip g3 ⟨0⟩ "Bloatfly Swarm" &&
    (g3.player ⟨0⟩).counterCount .rad == 3 &&
    (g3.player ⟨1⟩).counterCount .rad == 3

/-! ### 4. Harold and Bob, First Numens -/

#guard
  -- Dies while controlling a Forest -> returns as Aura enchanting that Forest with granted mana+rad ability,
  -- losing creature type and reach/vigilance!
  let g0 := addPermanent (addPermanent pipTestMain haroldAndBobFirstNumens ⟨0⟩ ⟨0⟩) forest ⟨0⟩ ⟨0⟩
  let g0 := withRedMana (addToHand g0 lightningBolt ⟨0⟩) ⟨0⟩ 1
  let hb := namedPermanent g0 "Harold and Bob, First Numens"
  let forObj := namedPermanent g0 "Forest"
  let bolt := handCardNamed g0 ⟨0⟩ "Lightning Bolt"
  let g1 := mustApply (mustApply (mustApply g0 ⟨0⟩ (.cast bolt.id)) ⟨0⟩ (.target (.permanent hb.id))) ⟨0⟩ .pay
  let g2 := passBoth g1
  let g3 := passBoth g2
  let g4 :=
    match g3.pending with
    | .resolutionChoice p _ => mustApply g3 p (.choosePermanents #[forObj.id])
    | _ => g3
  let gDone := Idle.settle g4 40
  let hbAura := namedPermanent gDone "Harold and Bob, First Numens"
  gDone.isAura hbAura && !gDone.isCreature hbAura &&
    hbAura.attachedTo == some forObj.id &&
    !gDone.hasSimpleKeyword hbAura .reach &&
    !(gDone.activatedAbilitiesOf (namedPermanent gDone "Forest")).isEmpty

#guard
  -- Dies while controlling NO Forest -> stays in graveyard!
  let g0 := addPermanent pipTestMain haroldAndBobFirstNumens ⟨0⟩ ⟨0⟩
  let g0 := withRedMana (addToHand g0 lightningBolt ⟨0⟩) ⟨0⟩ 1
  let hb := namedPermanent g0 "Harold and Bob, First Numens"
  let bolt := handCardNamed g0 ⟨0⟩ "Lightning Bolt"
  let g1 := Idle.settle (mustApply (mustApply (mustApply g0 ⟨0⟩ (.cast bolt.id)) ⟨0⟩ (.target (.permanent hb.id))) ⟨0⟩ .pay) 40
  !hasPermanentPip g1 ⟨0⟩ "Harold and Bob, First Numens" &&
    g1.objects.any (fun o => o.zone == .graveyard ⟨0⟩ && g1.name o == "Harold and Bob, First Numens")

/-! ### 5. Enlist (CR 702.154a) & Aradesh, the Founder -/

#guard
  -- Attacking with Aradesh (1/4, Enlist) and tapping an eligible non-summoning-sick Hill Giant (3/3):
  -- Giant taps, Enlist trigger gives Aradesh +3/+0 (4/4), AND Aradesh's intervening-if triggers,
  -- giving Aradesh double strike AND drawing a card (power 4 >= 4)!
  let g0 := readyBfPip (addPermanent (addPermanent pipTestMain aradeshTheFounder ⟨0⟩ ⟨0⟩) hillGiant ⟨0⟩ ⟨0⟩)
  let g0 := addToLibraryTop g0 forest ⟨0⟩
  let aradesh := namedPermanent g0 "Aradesh, the Founder"
  let giant := namedPermanent g0 "Hill Giant"
  let gAtk := skipToPending g0 .declareAttackers 40
  let g1 := mustApply gAtk ⟨0⟩ (.declareAttackers #[aradesh.id])
  let g2 := mustApply g1 ⟨0⟩ (.choosePermanents #[giant.id])
  let g3 := mustApply g2 ⟨0⟩ (.stackTriggers #[1, 0])
  let gDone := Idle.settle g3 40
  let arAfter := namedPermanent gDone "Aradesh, the Founder"
  let giantAfter := namedPermanent gDone "Hill Giant"
  giantAfter.status.tapped &&
    gDone.power arAfter == 4 &&
    gDone.hasSimpleKeyword arAfter .doubleStrike &&
    (gDone.handObjects ⟨0⟩).size == 1

#guard
  -- Summoning-sick non-haste creature CANNOT be enlisted -> Aradesh attacks alone without enlisting,
  -- stays 1/4, does NOT gain double strike, and does NOT draw a card!
  let g0 := readyBfPip (addPermanent pipTestMain aradeshTheFounder ⟨0⟩ ⟨0⟩)
  let g0 := addPermanent g0 hillGiant ⟨0⟩ ⟨0⟩
  let g0 := addToLibraryTop g0 forest ⟨0⟩
  let aradesh := namedPermanent g0 "Aradesh, the Founder"
  let gAtk := skipToPending g0 .declareAttackers 40
  let gDone := Idle.settle (mustApply gAtk ⟨0⟩ (.declareAttackers #[aradesh.id])) 40
  let arAfter := namedPermanent gDone "Aradesh, the Founder"
  !(namedPermanent gDone "Hill Giant").status.tapped &&
    gDone.power arAfter == 1 &&
    !gDone.hasSimpleKeyword arAfter .doubleStrike &&
    (gDone.handObjects ⟨0⟩).size == 0

/-! ### 6. Fortify (CR 301.6) & C.A.M.P. -/

#guard
  -- Activate C.A.M.P.'s Fortify {3} targeting a Forest; then tap Forest for {G} while controlling a green
  -- Grizzly Bears -> puts a +1/+1 counter on Bears AND creates a Junk token (shares green color)!
  let g0 := readyBfPip (addPermanent (addPermanent (addPermanent pipTestMain camp ⟨0⟩ ⟨0⟩) forest ⟨0⟩ ⟨0⟩) grizzlyBears ⟨0⟩ ⟨0⟩)
  let g0 := g0.addMana ⟨0⟩ .colorless 3
  let campObj := namedPermanent g0 "C.A.M.P."
  let forObj := namedPermanent g0 "Forest"
  let bear := namedPermanent g0 "Grizzly Bears"
  let g1 := mustApply (mustApply (mustApply g0 ⟨0⟩ (.activate campObj.id 0)) ⟨0⟩ (.target (.permanent forObj.id))) ⟨0⟩ .pay
  let gFort := Idle.settle g1 40
  let attachedOk := (namedPermanent gFort "C.A.M.P.").attachedTo == some forObj.id
  let gTap := mustApply gFort ⟨0⟩ (.tapForMana forObj.id (.colored .green))
  let gTgt := mustApply gTap ⟨0⟩ (.target (.permanent bear.id))
  let gDone := Idle.settle gTgt 40
  attachedOk &&
    (namedPermanent gDone "Grizzly Bears").status.counterCount .plusOnePlusOne == 1 &&
    countPermanentsPip gDone ⟨0⟩ "Junk" == 1

/-! ### 7. Mutate (CR 702.140 / 731) & Gemrazer -/

#guard
  -- Mutate Gemrazer ON TOP of Llanowar Elves ({1}{G}{G}):
  -- Merged permanent is 4/4 Gemrazer with reach, trample, AND Llanowar Elves's mana ability,
  -- AND `mutates` trigger destroys opponent's artifact (Sol Ring)!
  -- When merged permanent dies, BOTH cards go to owner's graveyard (CR 731.3c)!
  let g0 := readyBfPip (addPermanent (addPermanent pipTestMain llanowarElves ⟨0⟩ ⟨0⟩) camp ⟨1⟩ ⟨1⟩)
  let g0 := withGreenMana (addToHand (g0.addMana ⟨0⟩ .colorless 1) gemrazer ⟨0⟩) ⟨0⟩ 2
  let gem := handCardNamed g0 ⟨0⟩ "Gemrazer"
  let elf := namedPermanent g0 "Llanowar Elves"
  let oppArt := namedPermanent g0 "C.A.M.P."
  let g1 := mustApply g0 ⟨0⟩ (.cast gem.id)
  let g2 := mustApply g1 ⟨0⟩ (.announceAlternativeCast true)
  let g3 := mustApply g2 ⟨0⟩ (.target (.permanent elf.id))
  let g4 := passBoth (mustApply g3 ⟨0⟩ .pay)
  let g5 := mustApply g4 ⟨0⟩ (.chooseMode 0)
  let g6 := mustApply g5 ⟨0⟩ (.target (.permanent oppArt.id))
  let gMut := Idle.settle g6 40
  let merged := gMut.object! elf.id
  let overOk := gMut.name merged == "Gemrazer" &&
    gMut.power merged == 4 && gMut.toughness merged == 4 &&
    gMut.hasSimpleKeyword merged .reach && gMut.hasSimpleKeyword merged .trample &&
    !(gMut.activatedAbilitiesOf merged).isEmpty &&
    merged.mergedUnder.size == 1 &&
    !hasPermanentPip gMut ⟨1⟩ "C.A.M.P."
  -- Kill merged permanent with two Lightning Bolts (6 damage >= 4 toughness):
  let gKill := withRedMana (addToHand (addToHand gMut lightningBolt ⟨0⟩) lightningBolt ⟨0⟩) ⟨0⟩ 2
  let b1 := handCardNamed gKill ⟨0⟩ "Lightning Bolt"
  let gKill := Idle.settle (mustApply (mustApply (mustApply gKill ⟨0⟩ (.cast b1.id)) ⟨0⟩ (.target (.permanent merged.id))) ⟨0⟩ .pay) 40
  let b2 := handCardNamed gKill ⟨0⟩ "Lightning Bolt"
  let gSplit := Idle.settle (mustApply (mustApply (mustApply gKill ⟨0⟩ (.cast b2.id)) ⟨0⟩ (.target (.permanent merged.id))) ⟨0⟩ .pay) 40
  let splitOk := !hasPermanentPip gSplit ⟨0⟩ "Gemrazer" &&
    gSplit.objects.any (fun o => o.zone == .graveyard ⟨0⟩ && gSplit.name o == "Gemrazer") &&
    gSplit.objects.any (fun o => o.zone == .graveyard ⟨0⟩ && gSplit.name o == "Llanowar Elves")
  overOk && splitOk

#guard
  -- Mutate Gemrazer UNDERNEATH Llanowar Elves:
  -- Permanent stays 1/1 Llanowar Elves, gains reach + trample via Layer 1a mergedPermanent, and destroys opponent's artifact!
  let g0 := readyBfPip (addPermanent (addPermanent pipTestMain llanowarElves ⟨0⟩ ⟨0⟩) camp ⟨1⟩ ⟨1⟩)
  let g0 := withGreenMana (addToHand (g0.addMana ⟨0⟩ .colorless 1) gemrazer ⟨0⟩) ⟨0⟩ 2
  let gem := handCardNamed g0 ⟨0⟩ "Gemrazer"
  let elf := namedPermanent g0 "Llanowar Elves"
  let oppArt := namedPermanent g0 "C.A.M.P."
  let g1 := mustApply g0 ⟨0⟩ (.cast gem.id)
  let g2 := mustApply g1 ⟨0⟩ (.announceAlternativeCast true)
  let g3 := mustApply g2 ⟨0⟩ (.target (.permanent elf.id))
  let g4 := passBoth (mustApply g3 ⟨0⟩ .pay)
  let g5 := mustApply g4 ⟨0⟩ (.chooseMode 1)
  let g6 := mustApply g5 ⟨0⟩ (.target (.permanent oppArt.id))
  let gMut := Idle.settle g6 40
  let merged := gMut.object! elf.id
  gMut.name merged == "Llanowar Elves" &&
    gMut.power merged == 1 && gMut.toughness merged == 1 &&
    gMut.hasSimpleKeyword merged .reach && gMut.hasSimpleKeyword merged .trample &&
    !hasPermanentPip gMut ⟨1⟩ "C.A.M.P."

#guard
  -- Mutate illegal-target fallback (CR 702.140b): if target creature dies in response,
  -- Gemrazer resolves onto the battlefield as a normal 4/4 creature and does NOT trigger `mutates`!
  let g0 := readyBfPip (addPermanent (addPermanent pipTestMain llanowarElves ⟨0⟩ ⟨0⟩) camp ⟨1⟩ ⟨1⟩)
  let g0 := withGreenMana (addToHand (g0.addMana ⟨0⟩ .colorless 1) gemrazer ⟨0⟩) ⟨0⟩ 2
  let g0 := withRedMana (addToHand g0 lightningBolt ⟨1⟩) ⟨1⟩ 1
  let gem := handCardNamed g0 ⟨0⟩ "Gemrazer"
  let elf := namedPermanent g0 "Llanowar Elves"
  let bolt := handCardNamed g0 ⟨1⟩ "Lightning Bolt"
  let g1 := mustApply (mustApply (mustApply (mustApply g0 ⟨0⟩ (.cast gem.id)) ⟨0⟩ (.announceAlternativeCast true)) ⟨0⟩ (.target (.permanent elf.id))) ⟨0⟩ .pay
  let g2 := mustApply g1 ⟨0⟩ .pass
  let g3 := mustApply (mustApply (mustApply g2 ⟨1⟩ (.cast bolt.id)) ⟨1⟩ (.target (.permanent elf.id))) ⟨1⟩ .pay
  let gDone := Idle.settle g3 40
  hasPermanentPip gDone ⟨0⟩ "Gemrazer" &&
    !hasPermanentPip gDone ⟨0⟩ "Llanowar Elves" &&
    hasPermanentPip gDone ⟨1⟩ "C.A.M.P."

#guard
  -- Copying a mutating creature spell (CR 707.10 / 707.10f / 608.3d / 702.140c / 731.2d):
  -- Mutate Gemrazer onto Llanowar Elves, copy it with Choreographed Sparks (mode 1), put copy ON TOP,
  -- then put original Gemrazer UNDER. The copy must merge (not enter as a separate token),
  -- make the merged permanent a token (topmost component is a token) with haste, trigger `mutates`
  -- once on the copy merge and twice on the second merge, and when destroyed leave only the two
  -- physical cards (Gemrazer + Llanowar Elves) in the graveyard while the token ceases to exist (CR 731.3c / 704.5d).
  let g0 := readyBfPip (addPermanent (addPermanent (addPermanent (addPermanent pipTestMain llanowarElves ⟨0⟩ ⟨0⟩) camp ⟨1⟩ ⟨1⟩) camp ⟨1⟩ ⟨1⟩) camp ⟨1⟩ ⟨1⟩)
  let g0 := withRedMana (withGreenMana (addToHand (addToHand (g0.addMana ⟨0⟩ .colorless 1) gemrazer ⟨0⟩) choreographedSparks ⟨0⟩) ⟨0⟩ 2) ⟨0⟩ 2
  let gem := handCardNamed g0 ⟨0⟩ "Gemrazer"
  let sparks := handCardNamed g0 ⟨0⟩ "Choreographed Sparks"
  let elf := namedPermanent g0 "Llanowar Elves"
  -- Cast Gemrazer for its mutate cost targeting Llanowar Elves:
  let g1 := mustApply (mustApply (mustApply (mustApply g0 ⟨0⟩ (.cast gem.id)) ⟨0⟩ (.announceAlternativeCast true)) ⟨0⟩ (.target (.permanent elf.id))) ⟨0⟩ .pay
  let gemOnStackId := g1.stack[0]!.objectId
  -- Hold priority and cast Choreographed Sparks mode 1 copying the mutating Gemrazer spell:
  let g2 := mustApply g1 ⟨0⟩ (.cast sparks.id)
  let g3 := mustApply g2 ⟨0⟩ (.chooseMode 1)
  let g4 := mustApply (mustApply g3 ⟨0⟩ (.target (.card gemOnStackId))) ⟨0⟩ .pay
  -- Resolve Choreographed Sparks so the copy of mutating Gemrazer is on top of the stack:
  let gCopied := passBoth g4
  let copyEntry := gCopied.stack.back!
  let copyObj := gCopied.object! copyEntry.objectId
  let copyFlagOk := copyObj.isCopy && GameEvent.castWithMutate gCopied.events copyObj.id
  -- Resolve the copy of Gemrazer -> prompts mutateOverOrUnder; put copy ON TOP (mode 0):
  let gCopyChoice := passBoth gCopied
  let gCopyTop := mustApply gCopyChoice ⟨0⟩ (.chooseMode 0)
  -- Target one of opponent's C.A.M.P.s with the copy's `mutates` trigger and resolve it:
  let oppArt1 := namedPermanent gCopyTop "C.A.M.P."
  let gAfterCopyTrig := passBoth (mustApply gCopyTop ⟨0⟩ (.target (.permanent oppArt1.id)))
  let merged1 := gAfterCopyTrig.object! elf.id
  let copyTopOk := gAfterCopyTrig.name merged1 == "Gemrazer" &&
    merged1.printed.isToken &&
    merged1.mergedUnder.size == 1 &&
    !merged1.mergedUnder[0]!.isToken &&
    gAfterCopyTrig.hasSimpleKeyword merged1 .haste &&
    gAfterCopyTrig.hasSimpleKeyword merged1 .reach &&
    countPermanentsPip gAfterCopyTrig ⟨0⟩ "Gemrazer" == 1 &&
    countPermanentsPip gAfterCopyTrig ⟨1⟩ "C.A.M.P." == 2
  -- Resolve original Gemrazer -> prompts mutateOverOrUnder; put original UNDER (mode 1):
  let gOrigChoice := passBoth gAfterCopyTrig
  let gOrigUnder := mustApply gOrigChoice ⟨0⟩ (.chooseMode 1)
  -- Two Gemrazer components => two `mutates` triggers; target the remaining two C.A.M.P.s:
  let oppArt2 := namedPermanent gOrigUnder "C.A.M.P."
  let gTrigA := mustApply gOrigUnder ⟨0⟩ (.target (.permanent oppArt2.id))
  let oppArt3 := (gTrigA.battlefield.filter (fun o => gTrigA.name o == "C.A.M.P." && o.id != oppArt2.id))[0]!
  let gTrigB := mustApply gTrigA ⟨0⟩ (.target (.permanent oppArt3.id))
  let gAfterOrig := Idle.settle gTrigB 40
  let merged2 := gAfterOrig.object! elf.id
  let origUnderOk := gAfterOrig.name merged2 == "Gemrazer" &&
    merged2.printed.isToken &&
    merged2.mergedUnder.size == 2 &&
    countPermanentsPip gAfterOrig ⟨0⟩ "Gemrazer" == 1 &&
    countPermanentsPip gAfterOrig ⟨1⟩ "C.A.M.P." == 0
  -- Destroy the 3-component merged permanent (token top + nontoken Elves + nontoken Gemrazer):
  let gKill := withRedMana (addToHand (addToHand gAfterOrig lightningBolt ⟨0⟩) lightningBolt ⟨0⟩) ⟨0⟩ 2
  let b1 := handCardNamed gKill ⟨0⟩ "Lightning Bolt"
  let gKill := Idle.settle (mustApply (mustApply (mustApply gKill ⟨0⟩ (.cast b1.id)) ⟨0⟩ (.target (.permanent merged2.id))) ⟨0⟩ .pay) 40
  let b2 := handCardNamed gKill ⟨0⟩ "Lightning Bolt"
  let gSplit := Idle.settle (mustApply (mustApply (mustApply gKill ⟨0⟩ (.cast b2.id)) ⟨0⟩ (.target (.permanent merged2.id))) ⟨0⟩ .pay) 40
  let gyGems := (gSplit.objects.filter (fun o => o.zone == .graveyard ⟨0⟩ && gSplit.name o == "Gemrazer")).size
  let gyElves := (gSplit.objects.filter (fun o => o.zone == .graveyard ⟨0⟩ && gSplit.name o == "Llanowar Elves")).size
  let splitOk := countPermanentsPip gSplit ⟨0⟩ "Gemrazer" == 0 && gyGems == 1 && gyElves == 1
  copyFlagOk && copyTopOk && origUnderOk && splitOk

#guard
  -- Copying a mutating creature spell put UNDER nontoken target (CR 731.2d):
  -- Permanent remains nontoken (topmost component is Llanowar Elves), gains Gemrazer's abilities,
  -- then original Gemrazer mutates ON TOP keeping it nontoken; on death only physical cards stay in graveyard.
  let g0 := readyBfPip (addPermanent (addPermanent pipTestMain llanowarElves ⟨0⟩ ⟨0⟩) camp ⟨1⟩ ⟨1⟩)
  let g0 := withRedMana (withGreenMana (addToHand (addToHand (g0.addMana ⟨0⟩ .colorless 1) gemrazer ⟨0⟩) choreographedSparks ⟨0⟩) ⟨0⟩ 2) ⟨0⟩ 2
  let gem := handCardNamed g0 ⟨0⟩ "Gemrazer"
  let sparks := handCardNamed g0 ⟨0⟩ "Choreographed Sparks"
  let elf := namedPermanent g0 "Llanowar Elves"
  let g1 := mustApply (mustApply (mustApply (mustApply g0 ⟨0⟩ (.cast gem.id)) ⟨0⟩ (.announceAlternativeCast true)) ⟨0⟩ (.target (.permanent elf.id))) ⟨0⟩ .pay
  let gemOnStackId := g1.stack[0]!.objectId
  let g2 := mustApply (mustApply g1 ⟨0⟩ (.cast sparks.id)) ⟨0⟩ (.chooseMode 1)
  let gCopied := passBoth (mustApply (mustApply g2 ⟨0⟩ (.target (.card gemOnStackId))) ⟨0⟩ .pay)
  -- Resolve copy -> put UNDER (mode 1):
  let gCopyUnder := mustApply (passBoth gCopied) ⟨0⟩ (.chooseMode 1)
  let oppArt := namedPermanent gCopyUnder "C.A.M.P."
  let gAfterCopy := passBoth (mustApply gCopyUnder ⟨0⟩ (.target (.permanent oppArt.id)))
  let merged1 := gAfterCopy.object! elf.id
  let copyUnderOk := gAfterCopy.name merged1 == "Llanowar Elves" &&
    !merged1.printed.isToken &&
    merged1.mergedUnder.size == 1 &&
    merged1.mergedUnder[0]!.isToken &&
    gAfterCopy.hasSimpleKeyword merged1 .reach &&
    countPermanentsPip gAfterCopy ⟨0⟩ "Gemrazer" == 0 &&
    countPermanentsPip gAfterCopy ⟨0⟩ "Llanowar Elves" == 1 &&
    countPermanentsPip gAfterCopy ⟨1⟩ "C.A.M.P." == 0
  -- Resolve original Gemrazer -> put ON TOP (mode 0); no artifacts left for triggers so settles cleanly:
  let gAfterOrig := Idle.settle (mustApply (passBoth gAfterCopy) ⟨0⟩ (.chooseMode 0)) 40
  let merged2 := gAfterOrig.object! elf.id
  let origTopOk := gAfterOrig.name merged2 == "Gemrazer" &&
    !merged2.printed.isToken &&
    merged2.mergedUnder.size == 2 &&
    countPermanentsPip gAfterOrig ⟨0⟩ "Gemrazer" == 1
  copyUnderOk && origTopOk

#guard
  -- Copy of mutating creature spell with illegal target (CR 702.140b / 608.3f / 400.7a):
  -- If Llanowar Elves dies in response, the copy enters as a standalone Gemrazer TOKEN with haste
  -- and the original enters as a nontoken Gemrazer; neither triggers `mutates`.
  let g0 := readyBfPip (addPermanent (addPermanent pipTestMain llanowarElves ⟨0⟩ ⟨0⟩) camp ⟨1⟩ ⟨1⟩)
  let g0 := withRedMana (withGreenMana (addToHand (addToHand (g0.addMana ⟨0⟩ .colorless 1) gemrazer ⟨0⟩) choreographedSparks ⟨0⟩) ⟨0⟩ 2) ⟨0⟩ 2
  let g0 := withRedMana (addToHand g0 lightningBolt ⟨1⟩) ⟨1⟩ 1
  let gem := handCardNamed g0 ⟨0⟩ "Gemrazer"
  let sparks := handCardNamed g0 ⟨0⟩ "Choreographed Sparks"
  let elf := namedPermanent g0 "Llanowar Elves"
  let bolt := handCardNamed g0 ⟨1⟩ "Lightning Bolt"
  let g1 := mustApply (mustApply (mustApply (mustApply g0 ⟨0⟩ (.cast gem.id)) ⟨0⟩ (.announceAlternativeCast true)) ⟨0⟩ (.target (.permanent elf.id))) ⟨0⟩ .pay
  let gemOnStackId := g1.stack[0]!.objectId
  let g2 := mustApply (mustApply g1 ⟨0⟩ (.cast sparks.id)) ⟨0⟩ (.chooseMode 1)
  let gCopied := passBoth (mustApply (mustApply g2 ⟨0⟩ (.target (.card gemOnStackId))) ⟨0⟩ .pay)
  -- Opponent responds by killing Llanowar Elves before the copy resolves:
  let gP1 := mustApply gCopied ⟨0⟩ .pass
  let gBolted := mustApply (mustApply (mustApply gP1 ⟨1⟩ (.cast bolt.id)) ⟨1⟩ (.target (.permanent elf.id))) ⟨1⟩ .pay
  let gDone := Idle.settle gBolted 40
  let gems := gDone.battlefield.filter (fun o => gDone.controlledBy o ⟨0⟩ && gDone.name o == "Gemrazer")
  let tokGems := gems.filter (fun o => o.printed.isToken && gDone.hasSimpleKeyword o .haste)
  let cardGems := gems.filter (fun o => !o.printed.isToken)
  gems.size == 2 && tokGems.size == 1 && cardGems.size == 1 &&
    !hasPermanentPip gDone ⟨0⟩ "Llanowar Elves" &&
    hasPermanentPip gDone ⟨1⟩ "C.A.M.P."

#guard
  -- CR 731.3e (card-only graveyard replacement on a TOKEN merged permanent — Leyline of the Void):
  -- Token Llanowar Elves on top, nontoken Gemrazer underneath; opponent controls Leyline of the Void.
  -- Destroying the merged token puts the token component into its owner's graveyard (where it ceases
  -- via CR 704.5d), while the nontoken Gemrazer card underneath is exiled by Leyline of the Void.
  let elfTok : CardDef := { llanowarElves with isToken := true }
  let g0 := readyBfPip (addPermanent pipTestMain elfTok ⟨0⟩ ⟨0⟩)
  let g0 := withGreenMana (addToHand (g0.addMana ⟨0⟩ .colorless 1) gemrazer ⟨0⟩) ⟨0⟩ 2
  let gem := handCardNamed g0 ⟨0⟩ "Gemrazer"
  let elf := namedPermanent g0 "Llanowar Elves"
  let g1 := mustApply (mustApply (mustApply (mustApply g0 ⟨0⟩ (.cast gem.id)) ⟨0⟩ (.announceAlternativeCast true)) ⟨0⟩ (.target (.permanent elf.id))) ⟨0⟩ .pay
  let gMut := addPermanent (Idle.settle (mustApply (passBoth g1) ⟨0⟩ (.chooseMode 1)) 40) leylineOfTheVoid ⟨1⟩ ⟨1⟩
  let m := gMut.object! elf.id
  let gKill := withRedMana (addToHand gMut lightningBolt ⟨0⟩) ⟨0⟩ 1
  let bolt := handCardNamed gKill ⟨0⟩ "Lightning Bolt"
  let gDone := Idle.settle (mustApply (mustApply (mustApply gKill ⟨0⟩ (.cast bolt.id)) ⟨0⟩ (.target (.permanent m.id))) ⟨0⟩ .pay) 40
  let gemExiled := gDone.objects.any (fun o => o.zone == .exile && !o.printed.isToken && gDone.name o == "Gemrazer")
  let gemNotInGy := !gDone.objects.any (fun o => o.zone == .graveyard ⟨0⟩ && gDone.name o == "Gemrazer")
  let tokWentToGy := gDone.events.any fun e =>
    match e.change with
    | .rules (.zone (.moved _ aft .battlefield (.graveyard p) _ _ _ _ _)) => p == ⟨0⟩ && aft.token && aft.name == "Llanowar Elves"
    | _ => false
  let tokCeasedFromGy := gDone.events.any fun e =>
    match e.change with
    | .rules (.zone (.ceasedToExist eo)) => eo.token && eo.zone == .graveyard ⟨0⟩ && eo.name == "Llanowar Elves"
    | _ => false
  m.printed.isToken && gemExiled && gemNotInGy && tokWentToGy && tokCeasedFromGy

#guard
  -- CR 731.3e (card-only graveyard replacement with exile counter on TOKEN merged permanent — Dauthi Voidwalker):
  -- Token Llanowar Elves on top, nontoken Gemrazer underneath; opponent controls Dauthi Voidwalker.
  -- Destroying the merged token exiles Gemrazer WITH a void counter while the token ceases from graveyard.
  let elfTok : CardDef := { llanowarElves with isToken := true }
  let g0 := readyBfPip (addPermanent pipTestMain elfTok ⟨0⟩ ⟨0⟩)
  let g0 := withGreenMana (addToHand (g0.addMana ⟨0⟩ .colorless 1) gemrazer ⟨0⟩) ⟨0⟩ 2
  let gem := handCardNamed g0 ⟨0⟩ "Gemrazer"
  let elf := namedPermanent g0 "Llanowar Elves"
  let g1 := mustApply (mustApply (mustApply (mustApply g0 ⟨0⟩ (.cast gem.id)) ⟨0⟩ (.announceAlternativeCast true)) ⟨0⟩ (.target (.permanent elf.id))) ⟨0⟩ .pay
  let gMut := addPermanent (Idle.settle (mustApply (passBoth g1) ⟨0⟩ (.chooseMode 1)) 40) dauthiVoidwalker ⟨1⟩ ⟨1⟩
  let m := gMut.object! elf.id
  let gKill := withRedMana (addToHand gMut lightningBolt ⟨0⟩) ⟨0⟩ 1
  let bolt := handCardNamed gKill ⟨0⟩ "Lightning Bolt"
  let gDone := Idle.settle (mustApply (mustApply (mustApply gKill ⟨0⟩ (.cast bolt.id)) ⟨0⟩ (.target (.permanent m.id))) ⟨0⟩ .pay) 40
  let gemExiledWithVoid := gDone.objects.any (fun o =>
    o.zone == .exile && !o.printed.isToken && gDone.name o == "Gemrazer" && o.status.counterCount .void == 1)
  let gemNotInGy := !gDone.objects.any (fun o => o.zone == .graveyard ⟨0⟩ && gDone.name o == "Gemrazer")
  m.printed.isToken && gemExiledWithVoid && gemNotInGy

#guard
  -- CR 731.3e (card-only graveyard replacement on a NONTOKEN merged permanent containing a token — Leyline of the Void):
  -- Nontoken Gemrazer on top, Token Llanowar Elves underneath; opponent controls Leyline of the Void.
  -- Because the merged permanent is not a token, Leyline of the Void applies to ALL components,
  -- exiling BOTH Gemrazer and the Elves token (which then ceases to exist from exile per CR 704.5d,
  -- never entering any graveyard).
  let elfTok : CardDef := { llanowarElves with isToken := true }
  let g0 := readyBfPip (addPermanent pipTestMain elfTok ⟨0⟩ ⟨0⟩)
  let g0 := withGreenMana (addToHand (g0.addMana ⟨0⟩ .colorless 1) gemrazer ⟨0⟩) ⟨0⟩ 2
  let gem := handCardNamed g0 ⟨0⟩ "Gemrazer"
  let elf := namedPermanent g0 "Llanowar Elves"
  let g1 := mustApply (mustApply (mustApply (mustApply g0 ⟨0⟩ (.cast gem.id)) ⟨0⟩ (.announceAlternativeCast true)) ⟨0⟩ (.target (.permanent elf.id))) ⟨0⟩ .pay
  let gMut := addPermanent (Idle.settle (mustApply (passBoth g1) ⟨0⟩ (.chooseMode 0)) 40) leylineOfTheVoid ⟨1⟩ ⟨1⟩
  let m := gMut.object! elf.id
  let gKill := withBlackMana (addToHand gMut murder ⟨0⟩) ⟨0⟩ 3
  let mur := handCardNamed gKill ⟨0⟩ "Murder"
  let gDone := Idle.settle (mustApply (mustApply (mustApply gKill ⟨0⟩ (.cast mur.id)) ⟨0⟩ (.target (.permanent m.id))) ⟨0⟩ .pay) 40
  let gemExiled := gDone.objects.any (fun o => o.zone == .exile && !o.printed.isToken && gDone.name o == "Gemrazer")
  let tokMovedToExile := gDone.events.any fun e =>
    match e.change with
    | .rules (.zone (.moved _ aft .battlefield .exile _ _ _ _ _)) => aft.token && aft.name == "Llanowar Elves"
    | _ => false
  let tokNeverToGy := !gDone.events.any fun e =>
    match e.change with
    | .rules (.zone (.moved _ aft .battlefield (.graveyard _) _ _ _ _ _)) => aft.token && aft.name == "Llanowar Elves"
    | _ => false
  let tokCeasedFromExile := gDone.events.any fun e =>
    match e.change with
    | .rules (.zone (.ceasedToExist eo)) => eo.token && eo.zone == .exile && eo.name == "Llanowar Elves"
    | _ => false
  !m.printed.isToken && gemExiled && tokMovedToExile && tokNeverToGy && tokCeasedFromExile

#guard
  -- CR 702.140a–c (mutate targets a non-Human creature with the SAME OWNER as the spell, NOT the caster):
  -- On player 1's turn, player 1 casts Gemrazer owned by player 0 (from exile with play permission) for
  -- its mutate cost while player 1 controls Grizzly Bears (owned by player 1) and player 0 controls
  -- Llanowar Elves (owned by player 0). Targeting Grizzly Bears (owned by player 1) must be rejected;
  -- targeting Llanowar Elves (owned by player 0) must succeed and merge on resolution (rather than
  -- falling back to CR 702.140b), keeping player 0 in control (CR 731.2c).
  let gTurn1 := emptyHand (emptyHand (skipTo (passBoth (skipTo pipTestMain .end 80)) .precombatMain 80) ⟨0⟩) ⟨1⟩
  -- Without any non-Human creature owned by player 0, player 1 has NO legal mutate targets for player 0's Gemrazer:
  let gBearOnly := readyBfPip (addPermanent gTurn1 grizzlyBears ⟨1⟩ ⟨1⟩)
  let gBearOnly := insertObject gBearOnly gemrazer ⟨0⟩ .exile
  let gemBearOnly := (gBearOnly.objects.filter (fun o => o.zone == .exile && gBearOnly.name o == "Gemrazer"))[0]!
  let noTargetOk := (gBearOnly.legalMutateTargetsOf ⟨1⟩ gemBearOnly).isEmpty
  -- With player 0's Llanowar Elves on the battlefield alongside player 1's Grizzly Bears:
  let g0 := readyBfPip (addPermanent (addPermanent gTurn1 llanowarElves ⟨0⟩ ⟨0⟩) grizzlyBears ⟨1⟩ ⟨1⟩)
  let g0 := withGreenMana (g0.addMana ⟨1⟩ .colorless 1) ⟨1⟩ 2
  let g0 := insertObject g0 gemrazer ⟨0⟩ .exile
  let gemObj := (g0.objects.filter (fun o => o.zone == .exile && g0.name o == "Gemrazer"))[0]!
  let gemId := gemObj.id
  let g0 := g0.createEffect (.playPermission gemId { player := ⟨1⟩, landsAllowed := false }) (cause := some (.gameRule .spellCast))
  let elf := namedPermanent g0 "Llanowar Elves"
  let bear := namedPermanent g0 "Grizzly Bears"
  let legalTargetsOk := gTurn1.activePlayer == ⟨1⟩ &&
    g0.legalMutateTargetsOf ⟨1⟩ gemObj == #[.permanent elf.id]
  let g1 := mustApply g0 ⟨1⟩ (.cast gemId)
  let g2 := mustApply g1 ⟨1⟩ (.announceAlternativeCast true)
  -- Targeting player 1's Grizzly Bears must fail as illegal:
  let bearRejected :=
    match g2.apply ⟨1⟩ (.target (.permanent bear.id)) with
    | .error _ => true
    | .ok _ => false
  -- Targeting player 0's Llanowar Elves succeeds and resolves by merging (player 1 chooses over = 0):
  let g3 := mustApply (mustApply g2 ⟨1⟩ (.target (.permanent elf.id))) ⟨1⟩ .pay
  let gChoice := passBoth g3
  let gDone := Idle.settle (mustApply gChoice ⟨1⟩ (.chooseMode 0)) 40
  let merged := gDone.object! elf.id
  let mergeOk := gDone.name merged == "Gemrazer" &&
    merged.mergedUnder.size == 1 &&
    gDone.controlledBy merged ⟨0⟩ &&
    !hasPermanentPip gDone ⟨1⟩ "Gemrazer" &&
    hasPermanentPip gDone ⟨1⟩ "Grizzly Bears"
  noTargetOk && legalTargetsOk && bearRejected && mergeOk

/-! ### 8. Split + Fuse (`Wear // Tear`) & Adventure (`James, Wandering Dad // Follow Him`) -/

#guard
  -- Cast Wear // Tear FUSED from hand ({1}{R} + {W} = {1}{R}{W}) destroying both an artifact and an enchantment!
  let g0 := addPermanent (addPermanent pipTestMain camp ⟨1⟩ ⟨1⟩) testRestInPeacePip ⟨1⟩ ⟨1⟩
  let g0 := withWhiteMana (withRedMana (addToHand (g0.addMana ⟨0⟩ .colorless 1) wearTear ⟨0⟩) ⟨0⟩ 1) ⟨0⟩ 1
  let wt := handCardNamed g0 ⟨0⟩ "Wear"
  let art := namedPermanent g0 "C.A.M.P."
  let ench := namedPermanent g0 "Graveyard Exiler Test PIP"
  let g1 := mustApply (mustApply (mustApply (mustApply g0 ⟨0⟩ (.castFused wt.id))
    ⟨0⟩ (.target (.permanent art.id))) ⟨0⟩ (.target (.permanent ench.id))) ⟨0⟩ .pay
  let gDone := Idle.settle g1 40
  !hasPermanentPip gDone ⟨1⟩ "C.A.M.P." &&
    !hasPermanentPip gDone ⟨1⟩ "Graveyard Exiler Test PIP"

#guard
  -- Cast Follow Him (Adventure, X = 2) -> investigates twice (2 Clue tokens) and exiles on adventure;
  -- then cast James, Wandering Dad from exile!
  let g0 := withBlueMana (addToHand (pipTestMain.addMana ⟨0⟩ .colorless 4) jamesWanderingDad ⟨0⟩) ⟨0⟩ 3
  let james := handCardNamed g0 ⟨0⟩ "James, Wandering Dad"
  let g1 := mustApply (mustApply (mustApply g0 ⟨0⟩ (.castAdventure james.id)) ⟨0⟩ (.chooseX 2)) ⟨0⟩ .pay
  let gAdv := Idle.settle g1 40
  let cluesOk := countPermanentsPip gAdv ⟨0⟩ "Clue" == 2
  let exiledJames := (gAdv.objects.find? fun o => o.zone == .exile && gAdv.name o == "James, Wandering Dad").get!
  let gCastJames := Idle.settle (mustApply (mustApply gAdv ⟨0⟩ (.cast exiledJames.id)) ⟨0⟩ .pay) 40
  cluesOk && hasPermanentPip gCastJames ⟨0⟩ "James, Wandering Dad"

/-! ### 9. Mr. House, President and CEO & Luck Bobblehead -/

#guard
  -- Mr. House: sacrifice 2 Treasures for mana + 2 colorless to activate `{4}, {T}` -> rolls 3 six-sided dice!
  -- Any roll >= 4 creates a 3/3 Robot token, and any roll >= 6 also creates a Treasure token.
  let g0 := readyBfPip (addPermanent (addPermanent (addPermanent pipTestMain mrHousePresidentAndCeo ⟨0⟩ ⟨0⟩) testTreasurePip ⟨0⟩ ⟨0⟩) testTreasurePip ⟨0⟩ ⟨0⟩)
  let g0 := g0.addMana ⟨0⟩ .colorless 2
  let house := namedPermanent g0 "Mr. House, President and CEO"
  let treas := (g0.permanentsOf ⟨0⟩).filter fun o => g0.name o == "Test Treasure PIP"
  let g1 := mustApply g0 ⟨0⟩ (.tapForMana treas[0]!.id (.colored .red))
  let g2 := mustApply g1 ⟨0⟩ (.tapForMana treas[1]!.id (.colored .white))
  let g3 := Idle.settle (mustApply (mustApply g2 ⟨0⟩ (.activate house.id 0)) ⟨0⟩ .pay) 60
  let dieEvents := g3.events.filter fun e => match e.change with | .rules (.player (.dieRolled ..)) => true | _ => false
  dieEvents.size == 3

#guard
  -- Luck Bobblehead: with 2 Bobbleheads on battlefield, activating `{1}, {T}` rolls 2 six-sided dice.
  let g0 := readyBfPip (addPermanent (addPermanent pipTestMain luckBobblehead ⟨0⟩ ⟨0⟩) intelligenceBobblehead ⟨0⟩ ⟨0⟩)
  let g0 := g0.addMana ⟨0⟩ .colorless 1
  let lb := namedPermanent g0 "Luck Bobblehead"
  let g1 := Idle.settle (mustApply (mustApply g0 ⟨0⟩ (.activate lb.id 1)) ⟨0⟩ .pay) 40
  let dieEvents := g1.events.filter fun e => match e.change with | .rules (.player (.dieRolled ..)) => true | _ => false
  dieEvents.size == 2

/-! ### 10. V.A.T.S., Battle of Hoover Dam, Expert-Level Safe, Vault 11, Vault 21 -/

#guard
  -- V.A.T.S.: can target two 2/2 creatures together, REJECTS targeting a 2/2 and a 3/3 together,
  -- and destroys both 2/2s on resolution!
  let g0 := addPermanent (addPermanent (addPermanent pipTestMain grizzlyBears ⟨1⟩ ⟨1⟩) grizzlyBears ⟨1⟩ ⟨1⟩) hillGiant ⟨1⟩ ⟨1⟩
  let g0 := withBlackMana (addToHand (g0.addMana ⟨0⟩ .colorless 2) vats ⟨0⟩) ⟨0⟩ 2
  let vatsCard := handCardNamed g0 ⟨0⟩ "V.A.T.S."
  let bears := (g0.permanentsOf ⟨1⟩).filter fun o => g0.name o == "Grizzly Bears"
  let giant := namedPermanent g0 "Hill Giant"
  let gProp := mustApply g0 ⟨0⟩ (.cast vatsCard.id)
  let diffToughRejected := !(gProp.apply ⟨0⟩ (.targets #[.permanent bears[0]!.id, .permanent giant.id])).isOk
  let gTwo := mustApply gProp ⟨0⟩ (.targets #[.permanent bears[0]!.id, .permanent bears[1]!.id])
  let gDone := Idle.settle (mustApply gTwo ⟨0⟩ .pay) 40
  diffToughRejected && countPermanentsPip gDone ⟨1⟩ "Grizzly Bears" == 0 &&
    hasPermanentPip gDone ⟨1⟩ "Hill Giant"

#guard
  -- Battle of Hoover Dam: choose Legion (mode 1) as it enters; when a creature you control dies,
  -- puts two +1/+1 counters on target creature you control!
  let g0 := addPermanent (addPermanent pipTestMain grizzlyBears ⟨0⟩ ⟨0⟩) hillGiant ⟨0⟩ ⟨0⟩
  let g0 := withWhiteMana (addToHand (g0.addMana ⟨0⟩ .colorless 3) battleOfHooverDam ⟨0⟩) ⟨0⟩ 1
  let hoover := handCardNamed g0 ⟨0⟩ "Battle of Hoover Dam"
  let bear := namedPermanent g0 "Grizzly Bears"
  let giant := namedPermanent g0 "Hill Giant"
  let g1 := passBoth (mustApply (mustApply g0 ⟨0⟩ (.cast hoover.id)) ⟨0⟩ .pay)
  let g2 := Idle.settle (mustApply g1 ⟨0⟩ (.chooseMode 1)) 40
  let g3 := withRedMana (addToHand g2 lightningBolt ⟨0⟩) ⟨0⟩ 1
  let bolt := handCardNamed g3 ⟨0⟩ "Lightning Bolt"
  let g4 := passBoth (mustApply (mustApply (mustApply g3 ⟨0⟩ (.cast bolt.id)) ⟨0⟩ (.target (.permanent bear.id))) ⟨0⟩ .pay)
  let g5 := mustApply g4 ⟨0⟩ (.target (.permanent giant.id))
  let gDone := Idle.settle g5 40
  (namedPermanent gDone "Hill Giant").status.counterCount .plusOnePlusOne == 2

#guard
  -- Expert-Level Safe: enters exiling top 2 cards face down; activating `{1}, {T}` where both players
  -- choose matching number `2` sacrifices Safe and puts both exiled cards into owner's hand!
  let g0 := addToLibraryTop (addToLibraryTop (clearLibraryPip pipTestMain ⟨0⟩) grizzlyBears ⟨0⟩) hillGiant ⟨0⟩
  let g0 := addToHand (g0.addMana ⟨0⟩ .colorless 3) expertLevelSafe ⟨0⟩
  let safeCard := handCardNamed g0 ⟨0⟩ "Expert-Level Safe"
  let g1 := Idle.settle (mustApply (mustApply g0 ⟨0⟩ (.cast safeCard.id)) ⟨0⟩ .pay) 40
  let safe := namedPermanent g1 "Expert-Level Safe"
  let g2 := passBoth (mustApply (mustApply (mustApply g1 ⟨0⟩ (.activate safe.id 0)) ⟨0⟩ (.target (.player ⟨1⟩))) ⟨0⟩ .pay)
  let g3 := mustApply g2 ⟨0⟩ (.chooseMode 2)
  let gDone := Idle.settle (mustApply g3 ⟨1⟩ (.chooseMode 2)) 40
  !hasPermanentPip gDone ⟨0⟩ "Expert-Level Safe" &&
    (gDone.handObjects ⟨0⟩).size == 2

#guard
  -- Vault 11: Voter's Dilemma Chapter II — if both players vote for no creature (empty choice),
  -- each player draws a card! If players tie on two different creatures, BOTH are destroyed!
  let g0 := addPermanent (addPermanent (addPermanent pipTestMain vault11VotersDilemma ⟨0⟩ ⟨0⟩) grizzlyBears ⟨1⟩ ⟨1⟩) hillGiant ⟨1⟩ ⟨1⟩
  let g0 := addToLibraryTop (addToLibraryTop g0 forest ⟨0⟩) mountain ⟨1⟩
  let gCh1 := Idle.addSagaLore g0 "Vault 11: Voter's Dilemma"
  let v11 := namedPermanent gCh1 "Vault 11: Voter's Dilemma"
  let gCh2 := passBoth ((gCh1.addOneLoreCounter v11).receivePriority ⟨0⟩)
  -- Branch A: both decline (0 votes total) -> each player draws a card!
  let gNoVote := Idle.settle (mustApply (mustApply gCh2 ⟨0⟩ (.choosePermanents #[])) ⟨1⟩ (.choosePermanents #[])) 40
  -- Branch B: P0 votes Bears, P1 votes Giant (1-1 tie) -> BOTH destroyed!
  let bear := namedPermanent gCh2 "Grizzly Bears"
  let giant := namedPermanent gCh2 "Hill Giant"
  let gTie := Idle.settle (mustApply (mustApply gCh2 ⟨0⟩ (.choosePermanents #[bear.id])) ⟨1⟩ (.choosePermanents #[giant.id])) 40
  (gNoVote.handObjects ⟨0⟩).size == 1 && (gNoVote.handObjects ⟨1⟩).size == 1 &&
    hasPermanentPip gNoVote ⟨1⟩ "Grizzly Bears" &&
    !hasPermanentPip gTie ⟨1⟩ "Grizzly Bears" && !hasPermanentPip gTie ⟨1⟩ "Hill Giant"

#guard
  -- Vault 21: House Gambit Chapter III — revealing 2 MV-2 cards and 1 MV-3 card creates 2 Treasure tokens!
  let g0 := addPermanent pipTestMain vault21HouseGambit ⟨0⟩ ⟨0⟩
  let gCh1 := Idle.addSagaLore g0 "Vault 21: House Gambit"
  let gCh2 := Idle.addSagaLore gCh1 "Vault 21: House Gambit"
  let gCh2 := addToHand (addToHand (addToHand gCh2 grizzlyBears ⟨0⟩) grizzlyBears ⟨0⟩) hillGiant ⟨0⟩
  let v21 := namedPermanent gCh2 "Vault 21: House Gambit"
  let gCh3 := passBoth ((gCh2.addOneLoreCounter v21).receivePriority ⟨0⟩)
  let handIds := ((gCh3.handObjects ⟨0⟩).filter fun o =>
    gCh3.name o == "Grizzly Bears" || gCh3.name o == "Hill Giant").map (·.id)
  let gDone := Idle.settle (mustApply gCh3 ⟨0⟩ (.choosePermanents handIds)) 40
  countPermanentsPip gDone ⟨0⟩ "Treasure" == 2

/-! ### 11. Cait, Cass, Three Dog, Strong Back, Lily Bowen, Overseer, Mysterious Stranger, Mutational Advantage, Desdemona -/

#guard
  -- Cait, Cage Brawler: attacking triggers draw-then-discard; P0 discards MV 4 (Craw Wurm / Hill Giant MV 3)
  -- while P1 discards MV 1 (Shock) -> Cait gets two +1/+1 counters!
  let g0 := readyBfPip (addPermanent pipTestMain caitCageBrawler ⟨0⟩ ⟨0⟩)
  let g0 := addToLibraryTop (addToLibraryTop g0 hillGiant ⟨0⟩) shock ⟨1⟩
  let cait := namedPermanent g0 "Cait, Cage Brawler"
  let gAtk := skipToPending g0 .declareAttackers 40
  let g1 := passBoth (mustApply gAtk ⟨0⟩ (.declareAttackers #[cait.id]))
  let gDone := Idle.settle g1 40
  (namedPermanent gDone "Cait, Cage Brawler").status.counterCount .plusOnePlusOne == 2

#guard
  -- Cass, Hand of Vengeance: when a creature enchanted by an Aura AND equipped by an Equipment dies,
  -- Cass returns the Aura from graveyard AND attaches the Equipment from battlefield to target creature!
  let g0 := addPermanent (addPermanent (addPermanent pipTestMain cassHandOfVengeance ⟨0⟩ ⟨0⟩) grizzlyBears ⟨0⟩ ⟨0⟩) hillGiant ⟨0⟩ ⟨0⟩
  let bear := namedPermanent g0 "Grizzly Bears"
  let giant := namedPermanent g0 "Hill Giant"
  let g0 := addAttachedAura g0 testAuraPip bear ⟨0⟩ ⟨0⟩
  let g0 := addAttachedAura g0 testEquipPip bear ⟨0⟩ ⟨0⟩
  let g0 := withRedMana (addToHand g0 lightningBolt ⟨0⟩) ⟨0⟩ 1
  let b1 := handCardNamed g0 ⟨0⟩ "Lightning Bolt"
  let g2 := passBoth (mustApply (mustApply (mustApply g0 ⟨0⟩ (.cast b1.id)) ⟨0⟩ (.target (.permanent bear.id))) ⟨0⟩ .pay)
  let g3 := mustApply g2 ⟨0⟩ (.target (.permanent giant.id))
  let g4 := passBoth g3
  let auraGy := namedGraveyardCard g4 ⟨0⟩ "Test Blessing PIP"
  let eqBf := namedPermanent g4 "Test Sword PIP"
  let g5 := mustApply g4 ⟨0⟩ (.choosePermanents #[auraGy.id])
  let gDone := Idle.settle (mustApply g5 ⟨0⟩ (.choosePermanents #[eqBf.id])) 40
  (namedPermanent gDone "Test Blessing PIP").attachedTo == some giant.id &&
    (namedPermanent gDone "Test Sword PIP").attachedTo == some giant.id

#guard
  -- Three Dog, Galaxy News DJ: Aura token copy attaches to Grizzly Bears, but SKIPS creature with
  -- protection from white (Three Dog Ruling 2)!
  let g0 := readyBfPip (addPermanent (addPermanent (addPermanent pipTestMain threeDogGalaxyNewsDj ⟨0⟩ ⟨0⟩) grizzlyBears ⟨0⟩ ⟨0⟩) testProWhiteCreaturePip ⟨0⟩ ⟨0⟩)
  let td := namedPermanent g0 "Three Dog, Galaxy News DJ"
  let bear := namedPermanent g0 "Grizzly Bears"
  let proW := namedPermanent g0 "White Warder Test PIP"
  let g0 := addAttachedAura g0 testAuraPip td ⟨0⟩ ⟨0⟩
  let aura := namedPermanent g0 "Test Blessing PIP"
  let gAtk := (skipToPending g0 .declareAttackers 40).addMana ⟨0⟩ .colorless 2
  let g1 := passBoth (mustApply gAtk ⟨0⟩ (.declareAttackers #[td.id, bear.id, proW.id]))
  let g2 := mustApply g1 ⟨0⟩ .accept
  let g3 := mustApply g2 ⟨0⟩ (.choosePermanents #[aura.id])
  let gDone := Idle.settle g3 40
  (gDone.permanentsOf ⟨0⟩).any (fun o => gDone.name o == "Test Blessing PIP" && o.attachedTo == some bear.id) &&
    !(gDone.permanentsOf ⟨0⟩).any (fun o => gDone.name o == "Test Blessing PIP" && o.attachedTo == some proW.id)

#guard
  -- Strong Back: reduces Equip {3} cost to {0} AND reduces Aura spell {2}{W} targeting enchanted creature to {W}!
  let g0 := addPermanent (addPermanent pipTestMain grizzlyBears ⟨0⟩ ⟨0⟩) testEquipPip ⟨0⟩ ⟨0⟩
  let bear := namedPermanent g0 "Grizzly Bears"
  let sword := namedPermanent g0 "Test Sword PIP"
  let g0 := addAttachedAura g0 strongBack bear ⟨0⟩ ⟨0⟩
  -- Equip {3} for {0} mana!
  let gEq := Idle.settle (mustApply (mustApply g0 ⟨0⟩ (.activate sword.id 0)) ⟨0⟩ (.target (.permanent bear.id))) 40
  -- Cast {2}{W} Aura targeting enchanted creature with ONLY {W} mana!
  let g1 := withWhiteMana (addToHand gEq testAuraPip ⟨0⟩) ⟨0⟩ 1
  let auraCard := handCardNamed g1 ⟨0⟩ "Test Blessing PIP"
  let gDone := Idle.settle (mustApply (mustApply (mustApply g1 ⟨0⟩ (.cast auraCard.id)) ⟨0⟩ (.target (.permanent bear.id))) ⟨0⟩ .pay) 40
  (namedPermanent gDone "Test Sword PIP").attachedTo == some bear.id &&
    (namedPermanent gDone "Test Blessing PIP").attachedTo == some bear.id

#guard
  -- Lily Bowen, Raging Grandma: with 20 +1/+1 counters (power > 16) at upkeep, removes all but 1
  -- (removing 19 counters -> 1 left) and controller gains 19 life!
  let g0 := addPermanent pipTestMain lilyBowenRagingGrandma ⟨0⟩ ⟨0⟩
  let lily := namedPermanent g0 "Lily Bowen, Raging Grandma"
  let g0 := g0.addPlusOnePlusOneTo (g0.object! lily.id) 20
  let life0 := (g0.player ⟨0⟩).life
  let gUpk := advanceToNextOwnStepPip g0 ⟨0⟩ .upkeep
  let gDone := Idle.settle gUpk 40
  (namedPermanent gDone "Lily Bowen, Raging Grandma").status.counterCount .plusOnePlusOne == 1 &&
    (gDone.player ⟨0⟩).life == life0 + 19

#guard
  -- Mysterious Stranger: ETB still fires when one player's graveyard is empty (`forEachSkipEmpty`),
  -- exiling the instant/sorcery from the non-empty graveyard!
  let g0 := addToGraveyard pipTestMain lightningBolt ⟨1⟩
  let g0 := withRedMana (addToHand (g0.addMana ⟨0⟩ .colorless 2) mysteriousStranger ⟨0⟩) ⟨0⟩ 2
  let ms := handCardNamed g0 ⟨0⟩ "Mysterious Stranger"
  let gyBolt := namedGraveyardCard g0 ⟨1⟩ "Lightning Bolt"
  let g1 := passBoth (mustApply (mustApply g0 ⟨0⟩ (.cast ms.id)) ⟨0⟩ .pay)
  let g2 := mustApply g1 ⟨0⟩ (.target (.card gyBolt.id))
  let gDone := Idle.settle g2 40
  gDone.objects.any (fun o => o.zone == .exile && gDone.name o == "Lightning Bolt")

#guard
  -- Mutational Advantage: locks permanents with counters at resolution time for BOTH hexproof/indestructible
  -- AND damage prevention (a creature that had no counter at resolution does NOT get damage prevented)!
  let g0 := addPermanent (addPermanent pipTestMain grizzlyBears ⟨0⟩ ⟨0⟩) hillGiant ⟨0⟩ ⟨0⟩
  let bear := namedPermanent g0 "Grizzly Bears"
  let giant := namedPermanent g0 "Hill Giant"
  let g0 := g0.addPlusOnePlusOneTo (g0.object! bear.id) 1
  let g0 := withBlueMana (withGreenMana (addToHand (g0.addMana ⟨0⟩ .colorless 1) mutationalAdvantage ⟨0⟩) ⟨0⟩ 1) ⟨0⟩ 1
  let ma := handCardNamed g0 ⟨0⟩ "Mutational Advantage"
  let g1 := passBoth (mustApply (mustApply g0 ⟨0⟩ (.cast ma.id)) ⟨0⟩ .pay)
  let g2 := Idle.settle (mustApply g1 ⟨0⟩ (.targets #[])) 40
  let g3 := withRedMana (addToHand (addToHand g2 lightningBolt ⟨0⟩) lightningBolt ⟨0⟩) ⟨0⟩ 2
  let b1 := handCardNamed g3 ⟨0⟩ "Lightning Bolt"
  let g4 := Idle.settle (mustApply (mustApply (mustApply g3 ⟨0⟩ (.cast b1.id)) ⟨0⟩ (.target (.permanent bear.id))) ⟨0⟩ .pay) 40
  let b2 := handCardNamed g4 ⟨0⟩ "Lightning Bolt"
  let gDone := Idle.settle (mustApply (mustApply (mustApply g4 ⟨0⟩ (.cast b2.id)) ⟨0⟩ (.target (.permanent giant.id))) ⟨0⟩ .pay) 40
  (namedPermanent gDone "Grizzly Bears").status.damage == 0 &&
    !hasPermanentPip gDone ⟨0⟩ "Hill Giant"

#guard
  -- Desdemona, Freedom's Edge: attacking grants a graveyard creature (MV <= 3) Escape equal to its mana cost
  -- plus exile 2 other cards from graveyard, allowing casting it from graveyard!
  let g0 := readyBfPip (addPermanent pipTestMain desdemonaFreedomsEdge ⟨0⟩ ⟨0⟩)
  let g0 := addToGraveyard (addToGraveyard (addToGraveyard g0 grizzlyBears ⟨0⟩) forest ⟨0⟩) mountain ⟨0⟩
  let desd := namedPermanent g0 "Desdemona, Freedom's Edge"
  let gyBear := namedGraveyardCard g0 ⟨0⟩ "Grizzly Bears"
  let gAtk := skipToPending g0 .declareAttackers 40
  let g1 := mustApply gAtk ⟨0⟩ (.declareAttackers #[desd.id])
  let g2 := Idle.settle (mustApply g1 ⟨0⟩ (.target (.card gyBear.id))) 40
  let gMain2 := skipTo g2 .postcombatMain 40
  let gMain2 := withGreenMana (gMain2.addMana ⟨0⟩ .colorless 1) ⟨0⟩ 1
  let gyF := namedGraveyardCard gMain2 ⟨0⟩ "Forest"
  let gyM := namedGraveyardCard gMain2 ⟨0⟩ "Mountain"
  let gCast := mustApply gMain2 ⟨0⟩ (.cast gyBear.id)
  let gEsc :=
    match gCast.pending with
    | .resolutionChoice p _ => mustApply gCast p (.choosePermanents #[gyF.id, gyM.id])
    | _ => gCast
  let gDone := Idle.settle (mustApply gEsc ⟨0⟩ .pay) 40
  hasPermanentPip gDone ⟨0⟩ "Grizzly Bears"

#guard
  -- Overseer of Vault 76: removing 3 quest counters from among permanents you control (2 on Overseer + 1 on Bears)
  -- triggers "When you do", putting a +1/+1 counter on each creature you control and granting vigilance!
  let g0 := addPermanent (addPermanent pipTestMain overseerOfVault76 ⟨0⟩ ⟨0⟩) grizzlyBears ⟨0⟩ ⟨0⟩
  let ov := namedPermanent g0 "Overseer of Vault 76"
  let bear := namedPermanent g0 "Grizzly Bears"
  let g0 := g0.addCounters ov .quest 2
  let g0 := g0.addCounters (g0.object! bear.id) .quest 1
  let gComb := passBoth g0
  let gRes := passBoth gComb
  let gAcc := mustApply gRes ⟨0⟩ .accept
  let gDone := Idle.settle gAcc 40
  (namedPermanent gDone "Overseer of Vault 76").status.counterCount .quest == 0 &&
    (namedPermanent gDone "Grizzly Bears").status.counterCount .quest == 0 &&
    (namedPermanent gDone "Overseer of Vault 76").status.counterCount .plusOnePlusOne == 1 &&
    (namedPermanent gDone "Grizzly Bears").status.counterCount .plusOnePlusOne == 1 &&
    gDone.hasKeyword (namedPermanent gDone "Grizzly Bears") (· == KeywordAbility.simple .vigilance)

#guard
  -- Struggle for Project Purity: choosing Enclave (mode 1) causes an opponent attacking you with 2 creatures
  -- to get 4 rad counters!
  let g0 := readyBfPip (addPermanent (addPermanent pipTestMain grizzlyBears ⟨1⟩ ⟨1⟩) hillGiant ⟨1⟩ ⟨1⟩)
  let g0 := withBlueMana (addToHand (g0.addMana ⟨0⟩ .colorless 3) struggleForProjectPurity ⟨0⟩) ⟨0⟩ 1
  let sfp := handCardNamed g0 ⟨0⟩ "Struggle for Project Purity"
  let g1 := passBoth (mustApply (mustApply g0 ⟨0⟩ (.cast sfp.id)) ⟨0⟩ .pay)
  let g2 := Idle.settle (mustApply g1 ⟨0⟩ (.chooseMode 1)) 40
  let gOpp := advanceToNextOwnStepPip g2 ⟨1⟩ .precombatMain
  let gAtk := skipToPending gOpp .declareAttackers 40
  let bear := namedPermanent gAtk "Grizzly Bears"
  let giant := namedPermanent gAtk "Hill Giant"
  let gDone := Idle.settle (mustApply gAtk ⟨1⟩ (.declareAttackers #[bear.id, giant.id])) 40
  (gDone.player ⟨1⟩).counterCount .rad == 4

end Mtg.Engine.PipRulingTests.Part2
