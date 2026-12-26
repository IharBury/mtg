import Mtg.Engine.Catalog
import Mtg.Engine.Catalog.LostCavernsOfIxalanCommander
import Mtg.Engine.Game
import Mtg.Engine.Agent
import Mtg.Engine.Deck
import Mtg.Engine.OracleData
import Mtg.Engine.Tests.Common
import Mtg.Engine.Tests.RulingLookup

/-!
# The Lost Caverns of Ixalan Commander (LCC) Oracle rulings table invariants & gameplay checks

Every official Gatherer judge ruling for *The Lost Caverns of Ixalan Commander* (LCC) is recorded
in `uniqueOracleRulings` (768 unique comments across 252 ruled cards / 991 card-ruling pairs:
273 new LCC rulings `12279–12551` plus 495 shared with earlier sets; official Scryfall `wotc`
rulings fill split card *Commit // Memory* omitted by the new Gatherer web frontend). Full LCC
catalog-to-ruling card-name coverage and `modellingError?` checks run natively in
`Mtg/OracleRoundtrip.lean`.

Live `Game` checks in `Part2` exercise official Gatherer LCC rulings and mechanics across:
- **Craft** (CR 702.167a–c): *Altar of the Wretched // Wretched Bonemass* (exile one or more creatures,
  keyword sharing, CDA power sum on exiled cards), *Eye of Ojer Taq // Apex Observatory* (craft with
  two sharing a card type, as-enters shared card type choice, next spell free cast), *Ore-Rich Stalactite //
  Cosmium Catalyst* (craft with four or more red graveyard cards), *Paleontologist's Pick-Axe // Dinosaur
  Headdress* (as-attached craft card choice, Layer-1a copy of printed card), *Tetzin, Gnome Champion //
  The Golden-Gear Colossus* (double-faced artifact trigger & transform), non-DFC copy staying in exile
  (CR 712.11a), and token materials ceasing to exist.
- **Signature LCC Mechanics & Rulings**: *Amulet of Vigor* & *Charismatic Conqueror* (`enteredTapped?`),
  *Wayta, Trainer Prodigy* (enrage/damage-dealt trigger doubling), *Kopala, Warden of Waves* (spell and
  activated-ability target tax vs. triggered abilities), *Coat of Arms* (shared creature type dynamic buff),
  *Coercive Portal* (Will of the council majority/tie vote), *New Blood* (Layer 3 creature-type text change),
  *Topography Tracker* (explore doubling via CR 614.5), *Siren Stormtamer* (countering spell/ability
  targeting you or creature you control), *Admiral Beckett Brass* (3+ distinct Pirates combat damage),
  *Timothar, Baron of Bats* (graveyard check, Bat token linked return, non-copiable granted trigger),
  *Mimic Vat* (imprint replacement returning previous exiled card), *Ruinous Intrusion* (exiled mana value),
  *Deathgorge Scavenger* (creature vs. noncreature graveyard exile), *The Grim Captain's Locker* (graveyard
  escape grant), and *Wrathful Raptors* (non-Dinosaur any-target damage trigger).
-/

namespace Mtg.Engine.LccRulingTests.Part1
open Mtg.Engine

#guard uniqueOracleRulingCount == 14458
#guard uniqueLccOracleRulingCount == 768
#guard uniqueLccOracleRulings.all (fun r => (lccRuling r.id).id == r.id)
#guard uniqueLccOracleRulings.all (fun r => r.sets.any (· == "lcc"))
#guard (uniqueLccOracleRulings.filter (fun r => r.id ≥ 12279)).size == 273

/-! ### Complete verbatim check for all 273 new LCC rulings (12279–12551) -/

#guard (checkRulingComments #[
  (12279, "\"Any target that isn't a Dinosaur\" means any non-Dinosaur creature, any planeswa"),
  (12280, "\"Artifact\" isn't a creature type."),
  (12281, "A Vampire spell is a spell with the creature type Vampire on its type line, rega"),
  (12282, "A mana cost of {X}{X} means that you pay twice X. For example, if you want X to "),
  (12283, "A spell or ability that counters spells can still target Shifting Ceratops. When"),
  (12284, "A spell you cast that's both creature types costs {1} less to cast, not {2} less"),
  (12285, "Activated abilities contain a colon. They're generally written \"[Cost]: [Effect]"),
  (12286, "Activated abilities contain a colon. They're generally written \"[Cost]: [Effect]"),
  (12287, "Activating Departed Deckhand's last ability after a creature has become blocked "),
  (12288, "Activating Kumena's first ability after it has become blocked won't cause it to "),
  (12289, "Activating Thassa's last ability after the target creature has been blocked won'"),
  (12290, "Activating the first ability of Daring Saboteur after it has become blocked won'"),
  (12291, "Admiral Beckett Brass's triggered ability checks what happened earlier in the tu"),
  (12292, "Admiral Brass, Unsinkable's effect will overwrite any previous effects that set "),
  (12293, "Although Ragavan is attacking, it was never declared as an attacking creature (f"),
  (12294, "Although the creature is attacking, it was never declared as an attacking creatu"),
  (12295, "Any \"enters\" abilities of the exiled card will trigger when the token is put ont"),
  (12296, "Any choices made when the triggered ability resolves won't have been made yet wh"),
  (12297, "Any effects that say the creature can't attack affect only the declaration of at"),
  (12298, "Any enters-the-battlefield abilities of the copied creature will trigger when th"),
  (12299, "As Xenagos enters the battlefield, your devotion to red and green will determine"),
  (12300, "Atzocan Seer's second ability doesn't include the {T} symbol. You can activate t"),
  (12301, "Auras attached to the exiled permanents will be put into their owners' graveyard"),
  (12302, "Azure Fleet Admiral's last ability normally means that it can't be blocked while"),
  (12303, "Because damage remains marked on a creature until it's removed as the turn ends,"),
  (12304, "Because damage remains marked on a creature until it's removed as the turn ends,"),
  (12305, "Because damage remains marked on a creature until it's removed as the turn ends,"),
  (12306, "Because damage remains marked on a creature until the damage is removed as the t"),
  (12307, "Blade of the Bloodchief's ability triggers regardless of who controlled the crea"),
  (12308, "Card types that may appear in a normal game of Magic are artifact, battle, creat"),
  (12309, "Cards with the ability word \"descend N\" have abilities that care if you have at "),
  (12310, "Casting Oathsworn Vampire from your graveyard follows the normal rules for casti"),
  (12311, "Chalice of the Void has to be on the battlefield at the end of casting a spell f"),
  (12312, "Coercive Recruiter's ability can target any creature, even one that's untapped o"),
  (12313, "Combat damage can be assigned to other Dinosaurs you control as normal, but most"),
  (12314, "Compare the revealed cards to the creature as it last existed before it died, no"),
  (12315, "Counters put on Xenagos remain on it while it's not a creature, even if they hav"),
  (12316, "Damage dealt by Raging Regisaur's triggered ability isn't combat damage."),
  (12317, "Damage dealt to an opponent usually causes that opponent to lose life. An oppone"),
  (12318, "Damage dealt to creatures remains on those creatures until the cleanup step or u"),
  (12319, "Deeproot Elite's ability can target the Merfolk that caused it to trigger. It ca"),
  (12320, "Destroying a creature with Patron of the Vein's first ability causes its last ab"),
  (12321, "Drana's last ability triggers after combat damage has been dealt, so only attack"),
  (12322, "Each creature with lifelink dealing combat damage causes a separate life-gaining"),
  (12323, "Each of your Merfolk creatures will explore during the resolution of Hakbal of t"),
  (12324, "Each time Dinosaur Headdress becomes attached to a creature, you choose one of t"),
  (12325, "Effects that reduce the generic mana cost of a spell (such as that of Marauding "),
  (12326, "Emperor Mihail II lets you look at the top card of your library whenever you wan"),
  (12327, "Exiling the card as the first ability resolves is optional. If you choose not to"),
  (12328, "Fist of Suns's ability is an alternative cost to cast a spell. You can't combine"),
  (12329, "For Amulet of Vigor's ability to trigger, a permanent must enter tapped due to a"),
  (12330, "For the ability to trigger, the creature has to actually change from untapped to"),
  (12331, "Gaining vigilance any time after the moment you choose to attack with a creature"),
  (12332, "If Apex Altisaur fights a creature while either of its abilities is resolving, b"),
  (12333, "If Blade of the Bloodchief leaves the battlefield before its triggered ability r"),
  (12334, "If Bronzebeak Foragers leaves the battlefield before its first ability resolves,"),
  (12335, "If Cordial Vampire dies at the same time as one or more other creatures, its abi"),
  (12336, "If Cruel Celebrant dies at the same time as one or more other creatures and/or p"),
  (12337, "If Elenda dies at the same time as another creature, both of its triggered abili"),
  (12338, "If Elenda's Hierophant is dealt lethal damage at the same time that you gain lif"),
  (12339, "If Heirloom Blade leaves the battlefield at the same time that the equipped crea"),
  (12340, "If Mimic Vat's second ability is activated during a turn's end step, the token w"),
  (12341, "If Patron of the Vein and a creature an opponent controls die simultaneously (pe"),
  (12342, "If Sage of Fables enters at the same time as another Wizard (due to Living End, "),
  (12343, "If Seafloor Oracle is dealt lethal damage at the same time a Merfolk you control"),
  (12344, "If Sorin, Lord of Innistrad somehow becomes a creature, it can be chosen as a ta"),
  (12345, "If Sunfrill Imitator copies a legendary creature, Sunfrill Imitator will also be"),
  (12346, "If The Indomitable is countered or dies after being cast from your graveyard, it"),
  (12347, "If Tishana enters the battlefield while you have no cards in hand, it will be pu"),
  (12348, "If Wrathful Raptors and one or more other Dinosaurs you control are dealt damage"),
  (12349, "If Xenagos is attacking or blocking and it stops being a creature, it will be re"),
  (12350, "If Xenagos stops being a creature, it loses the type creature and the creature t"),
  (12351, "If a Vampire you control is dealt lethal damage at the same time as another crea"),
  (12352, "If a Wizard would normally enter with a certain number of +1/+1 counters on it, "),
  (12353, "If a card that isn't a double-faced card becomes a copy of a card with craft, it"),
  (12354, "If a copy of a spell or a token is put into its owner's library, it's moved ther"),
  (12355, "If a creature an opponent controls enters the battlefield at the same time that "),
  (12356, "If a creature has been dealt damage, that damage remains marked on it until the "),
  (12357, "If a creature has more than one creature type, and one of those types matches th"),
  (12358, "If a creature is attacking a planeswalker, that planeswalker's controller is the"),
  (12359, "If a creature isn't destroyed this way for some reason, such as having indestruc"),
  (12360, "If a creature that isn't of the chosen type somehow gets a divinity counter on i"),
  (12361, "If a creature with undying is destroyed by Sorin, Lord of Innistrad's third abil"),
  (12362, "If a creature you control with trample is unblocked, the full amount of combat d"),
  (12363, "If a melded permanent dies and triggers Mimic Vat's triggered ability, both of i"),
  (12364, "If a permanent is sacrificed to pay a cost of a spell or ability, Carmen, Cruel "),
  (12365, "If a planeswalker that's also a creature dies, Cruel Celebrant's ability trigger"),
  (12366, "If a spell is put into its owner's library, it's removed from the stack and thus"),
  (12367, "If a triggered ability is linked to a second ability, copies of that triggered a"),
  (12368, "If an effect causes Xenagos to lose all abilities, its ability that causes it to"),
  (12369, "If an exiled permanent card leaves exile, perhaps because of Bronzebeak Foragers"),
  (12370, "If another creature enters the battlefield as a copy of the Bat token or another"),
  (12371, "If another creature you control is dealt lethal damage at the same time that Bel"),
  (12372, "If another effect causes Carmen, Cruel Skymarcher's power to be less than the ma"),
  (12373, "If another player gains control of Merchant Raiders, the creature will no longer"),
  (12374, "If any of the exiled cards has a characteristic-defining ability that defines it"),
  (12375, "If enough -1/-1 counters are put on Bloodtracker at the same time to make its to"),
  (12376, "If lethal damage is dealt to a Dinosaur you control while you control Wrathful R"),
  (12377, "If more than one player was dealt combat damage by three Pirates, you target onl"),
  (12378, "If multiple creatures you control (possibly including Butcher of Malakir itself)"),
  (12379, "If multiple nontoken creatures are put into their owners' graveyards from the ba"),
  (12380, "If multiple replacement and/or prevention effects could apply to a Dinosaur you "),
  (12381, "If multiple sources deal damage to a Dinosaur you control while you control Wrat"),
  (12382, "If multiple sources would deal damage to another Dinosaur you control, all but 1"),
  (12383, "If one Pirate deals combat damage multiple times, most likely because it has dou"),
  (12384, "If one or more Pirates you control deal damage to multiple players at once (for "),
  (12385, "If the affected creature gains an ability after Warkite Marauder's ability resol"),
  (12386, "If the chosen card has {X} in its mana cost, X is 0."),
  (12387, "If the copied creature is a token, Sunfrill Imitator copies the original charact"),
  (12388, "If the copied creature is copying something else, then Sunfrill Imitator becomes"),
  (12389, "If the creature that dies is an instant or sorcery card that's been manifested, "),
  (12390, "If the creature you control targeted by the target spell or ability leaves the b"),
  (12391, "If the equipped creature and another creature are dealt lethal damage at the sam"),
  (12392, "If the equipped creature has no creature type, no card can share a creature type"),
  (12393, "If the equipped creature itself is put into a graveyard, Blade of the Bloodchief"),
  (12394, "If the exiled card has {X} in its mana cost (such as Protean Hydra), X is consid"),
  (12395, "If the exiled card is somehow no longer in exile when the Bat token's triggered "),
  (12396, "If the materials required include multiple objects, you may exile some of them f"),
  (12397, "If the permanent is tapped as the ability resolves, the opponent can't choose to"),
  (12398, "If the spell that targets Departed Deckhand has no other targets, it won't resol"),
  (12399, "If the target artifact or creature is an illegal target as Ravenform tries to re"),
  (12400, "If the target creature is an illegal target when Apex Altisaur's last ability tr"),
  (12401, "If the target's owner's library contains no cards, the target spell or permanent"),
  (12402, "If the token is a copy of a noncreature card, it will still have haste, though t"),
  (12403, "If the triggered ability divides damage or distributes counters among a number o"),
  (12404, "If the triggered ability is modal (that is, if it says, \"Choose one —\" or simila"),
  (12405, "If there are zero charge counters on Chalice of the Void, it counters each spell"),
  (12406, "If two or more creature cards leave your graveyard as a single event, Skeleton C"),
  (12407, "If you and an opponent both lose life simultaneously, and this causes your life "),
  (12408, "If you and an opponent each control a Butcher of Malakir and a creature is put i"),
  (12409, "If you apply Fist of Suns's alternative cost to a spell with {X} in its mana cos"),
  (12410, "If you can't exile the card, perhaps because another effect moved the card befor"),
  (12411, "If you cast a creature spell that enters the battlefield as a copy of Wakening S"),
  (12412, "If you cast a spell for which mana of any color can be spent to cast it, you may"),
  (12413, "If you cast a spell with the chapter II/III ability, it becomes a new object. If"),
  (12414, "If you control more than one Amulet of Vigor, each Amulet's ability triggers whe"),
  (12415, "If you control more than one Butcher of Malakir and a creature you control is pu"),
  (12416, "If you control multiple Merfolk, you choose the order in which they explore. Mak"),
  (12417, "If you control ten permanents but don't control a permanent or resolving spell w"),
  (12418, "If you don't control another nontoken Pirate at the moment Fathom Fleet Captain "),
  (12419, "If you don't reveal a creature card that shares a type with the creature that di"),
  (12420, "If you gain an amount of life \"for each\" of something, that life is gained as on"),
  (12421, "If you have a creature with more than one creature type, count all creatures whi"),
  (12422, "If you lose the game before the creature put onto the battlefield under your con"),
  (12423, "If you pay {W}{U}{B}{R}{G} rather than pay the mana cost of a spell with {X} in "),
  (12424, "If you put Wakening Sun's Avatar onto the battlefield from your hand without cas"),
  (12425, "If you put an Aura on an opponent's permanent, you still control the Aura, and m"),
  (12426, "If you sacrifice Carmen, Cruel Skymarcher, its second ability will still trigger"),
  (12427, "If you somehow control a Kindred Boon with no chosen creature type, its activate"),
  (12428, "If you somehow control two copies of Wayta, Trainer Prodigy, a creature you cont"),
  (12429, "In a Two-Headed Giant game, Cruel Celebrant's ability causes the opposing team t"),
  (12430, "In a Two-Headed Giant game, combat damage dealt by Pirates your teammate control"),
  (12431, "In a Two-Headed Giant game, life gained by your teammate won't cause the second "),
  (12432, "In some cases involving linked abilities, an ability requires information about "),
  (12433, "Kopala's abilities won't affect triggered abilities (starting with \"when,\" \"when"),
  (12434, "Marauding Raptor's cost reduction doesn't affect itself."),
  (12435, "March of the Canonized's last ability will trigger only if your devotion to whit"),
  (12436, "Multiple instances of reach, trample, and/or haste on the same creature are redu"),
  (12437, "New Blood changes the creature type each time it appears in the creature's type "),
  (12438, "New Blood's effect changes only the text printed on the creature. It can't chang"),
  (12439, "Oathsworn Vampire's last ability cares only whether you gained life in the turn,"),
  (12440, "Once a creature with toughness 2 or less has blocked this creature, changing the"),
  (12441, "Once a creature you control has become blocked, putting a +1/+1 counter on it wo"),
  (12442, "Once you attack with one or more nontoken Vampires, Mavren Fein's ability will c"),
  (12443, "Once you decide to discover using Pantlaza's ability, that ability will stop tri"),
  (12444, "Only tapped Pirates and tapped Vehicles count toward the casting permission from"),
  (12445, "Patron of the Vein's last ability puts a +1/+1 counter on each Vampire you contr"),
  (12446, "Players can't do anything after they finish voting but before the spell or abili"),
  (12447, "Quartzwood Crasher's second ability includes damage dealt by Quartzwood Crasher "),
  (12448, "Regal Behemoth's last ability is a triggered mana ability. It doesn't use the st"),
  (12449, "Resolving Skeleton Crew's last ability won't cause its second ability to trigger"),
  (12450, "Runic Armasaur's ability doesn't trigger when an opponent activates an ability o"),
  (12451, "Runic Armasaur's ability doesn't trigger when an opponent activates an ability o"),
  (12452, "Runic Armasaur's ability resolves before the ability that caused it to trigger. "),
  (12453, "Sharing multiple creature types doesn't give an additional bonus. Coat of Arms c"),
  (12454, "Siren Stormtamer's activated ability can target a spell or ability that has mult"),
  (12455, "Some descend triggered abilities include intervening \"if\" clauses (i.e. \"if you "),
  (12456, "Spells and abilities that target more than one Merfolk you control cost only {2}"),
  (12457, "Strionic Resonator targets a triggered ability that has triggered and is on the "),
  (12458, "Sunfrill Imitator copies exactly what was printed on the original creature, with"),
  (12459, "The \"cards exiled with King Narfi's Betrayal\" are only the cards exiled by that "),
  (12460, "The +1/+1 counter won't affect Llanowar Reborn in any way unless another effect "),
  (12461, "The +1/+1 counter won't change how much damage Drana or any other attacking crea"),
  (12462, "The +1/+1 counters are put on the equipped creature, not Blade of the Bloodchief"),
  (12463, "The Indomitable checks if you control three or more tapped Pirates and/or Vehicl"),
  (12464, "The ability of Deeproot Waters resolves before the spell that caused it to trigg"),
  (12465, "The ability of each Bat token you create refers only to the card you exile durin"),
  (12466, "The ability stopping the creature from untapping will continue to apply to it ev"),
  (12467, "The back face of a double-faced card doesn't have a mana cost. A double-faced pe"),
  (12468, "The back face of a nonmodal double-faced permanent has no mana cost. Mana symbol"),
  (12469, "The back faces of some cards with craft refer to cards \"used to craft\" it. This "),
  (12470, "The casting permission granted by The Indomitable's last ability doesn't change "),
  (12471, "The chapter I ability doesn't target any cards in graveyards. For each graveyard"),
  (12472, "The chapter II/III ability doesn't change when you can cast the exiled cards. In"),
  (12473, "The control-change effect of Admiral Beckett Brass's triggered ability lasts ind"),
  (12474, "The controller of the Bat token as it deals combat damage to a player will be th"),
  (12475, "The creature gets the counter if it would enter under your control. It doesn't m"),
  (12476, "The creature is returned to its owner's hand only if it's still on the battlefie"),
  (12477, "The creature that gets the counters is the one that's equipped by Blade of the B"),
  (12478, "The creature you gain control of won't be a Vampire if you don't choose a creatu"),
  (12479, "The delayed triggered ability that exiles Ragavan triggers at end of combat even"),
  (12480, "The effect of Vorel's ability will essentially double the counters on the target"),
  (12481, "The effect reduces the total cost of the spell, regardless of whether you chose "),
  (12482, "The effects from more than one Sage of Fables are cumulative. That is, if you ha"),
  (12483, "The effects of two Temple Altisaurs won't reduce the damage from one source belo"),
  (12484, "The emblems are cumulative. If you get two of them, creatures you control will g"),
  (12485, "The equipped creature copies exactly what's printed on the exiled card and nothi"),
  (12486, "The imprint ability will trigger whenever a nontoken creature is put into any gr"),
  (12487, "The land stays an Island until the flood counter is removed, even if Xolatoyac, "),
  (12488, "The last ability of Etchings of the Chosen can target any creature you control, "),
  (12489, "The last ability triggers whenever you cast any Merfolk spell, not just when you"),
  (12490, "The middle ability can't target cards that were discarded on previous turns or p"),
  (12491, "The number of Vampires you control is counted only as Champion of Dusk's ability"),
  (12492, "The number of charge counters on Chalice of the Void matters only at the time th"),
  (12493, "The number of creatures you control is counted only as Tishana's last ability re"),
  (12494, "The owner of a copy of a spell is the player under whose control it was put onto"),
  (12495, "The phrase \"the vote is tied\" refers only to when there is more than one choice "),
  (12496, "The player who creates a token is its owner."),
  (12497, "The second ability of Elenda's Hierophant triggers just once for each life-gaini"),
  (12498, "The token created by the second ability will be a copy of whatever card is exile"),
  (12499, "The token is exiled at the beginning of the next end step regardless of who cont"),
  (12500, "The tokens all enter the battlefield at the same time."),
  (12501, "The triggered ability can target any creature, including one that is already tap"),
  (12502, "The triggered ability will resolve before Bygone Marvels does. If Bygone Marvels"),
  (12503, "The type-changing ability that can make Xenagos not be a creature functions only"),
  (12504, "The type-changing effect can change part of a word (such as \"non-Human\") if the "),
  (12505, "The value of X is based on the number of creatures the player controls of the ch"),
  (12506, "The value of X is calculated only once, as the ability resolves. If the creature"),
  (12507, "There's no way to get both bonuses at once while Deathgorge Scavenger's ability "),
  (12508, "This is a triggered ability, not an activated ability. It doesn't allow you to t"),
  (12509, "Timothar's last ability is linked to the ability it grants the Bat token. If a r"),
  (12510, "Timothar's last ability triggers when any nontoken Vampire you control dies, not"),
  (12511, "To activate Kumena's abilities, you may tap any untapped Merfolk you control, in"),
  (12512, "To determine how many Vampire tokens are created, use Elenda's power as it last "),
  (12513, "To determine the total cost of a Dinosaur spell, start with the mana cost or alt"),
  (12514, "To determine the total cost of an opponent's spell that targets a Merfolk you co"),
  (12515, "To have any effect, Merfolk Sovereign's activated ability must be activated befo"),
  (12516, "To pay the additional cost of New Blood, you may tap any untapped Vampire you co"),
  (12517, "Triggered abilities use the word \"when,\" \"whenever,\" or \"at.\" They're often writ"),
  (12518, "Use the permanent's characteristics as it last existed on the battlefield to det"),
  (12519, "Vona's last ability can be activated during any step or phase of your turn, incl"),
  (12520, "Warkite Marauder's ability overwrites all previous effects that set the creature"),
  (12521, "Wayta, Trainer Prodigy's last ability affects only triggered abilities whose tri"),
  (12522, "Wayta, Trainer Prodigy's last ability doesn't copy the triggered ability; it jus"),
  (12523, "Wayward Swordtooth's middle ability is cumulative if you control more than one. "),
  (12524, "When Xenagos enters the battlefield, your devotion to red and green will determi"),
  (12525, "When comparing the stats as the evolve ability resolves, it's possible that the "),
  (12526, "When comparing the stats of the two creature for evolve, you always compare powe"),
  (12527, "When the triggered ability resolves, first the player whose turn it is (if that "),
  (12528, "While resolving Fathom Fleet Captain's triggered ability, you can't pay {2} mult"),
  (12529, "Xenagos's abilities function as long as it's on the battlefield, regardless of w"),
  (12530, "You can discard either one Pirate card or two cards which may or may not be Pira"),
  (12531, "You can target a token creature with Sorin, Lord of Innistrad's third ability, b"),
  (12532, "You can target any double-faced artifact you control with The Golden-Gear Coloss"),
  (12533, "You choose the target player as you cast Pact of the Serpent, but you don't choo"),
  (12534, "You choose what word you're changing as New Blood resolves. You don't have to ch"),
  (12535, "You choose whether or not to cast the exiled card as Cosmium Catalyst's activate"),
  (12536, "You choose which opponent or opposing planeswalker Ragavan is attacking as you c"),
  (12537, "You draw a card and discard a card all while Benthic Biomancer's triggered abili"),
  (12538, "You may activate the second ability even if no card has been exiled with Mimic V"),
  (12539, "You may choose Merfolk Skydiver as the target of its own ability."),
  (12540, "You may exile a noncreature card with Mimic Vat's first ability. For example, if"),
  (12541, "You may exile tokens you control as part of the materials required. However, bec"),
  (12542, "You may not play lands exiled with the last ability."),
  (12543, "You must choose an existing creature type, such as Squirrel or Knight. You can't"),
  (12544, "You must choose an existing creature type, such as Vampire or Warrior. Card type"),
  (12545, "You must control three or more creatures with different powers at the time the c"),
  (12546, "You must pay all costs and follow all normal timing rules for spells cast with R"),
  (12547, "You still pay The Indomitable's costs when casting it from your graveyard."),
  (12548, "You'll reveal cards until you find one that shares at least one creature type wi"),
  (12549, "You'll sacrifice Departed Deckhand even if you counter the spell that targets it"),
  (12550, "Zacama's damage-dealing ability can be activated during combat, perhaps targetin"),
  (12551, "Zacama's triggered ability triggers if you cast it from any zone. It doesn't tri")
]).isNone

/-! ### Split-card (*Commit // Memory*) and Craft DFC ruling coverage -/

#guard (uniqueLccOracleRulings.filter (fun r => r.cards.contains "Commit // Memory")).size == 13
#guard (uniqueLccOracleRulings.filter (fun r => r.cards.contains "Altar of the Wretched // Wretched Bonemass")).size ≥ 5
#guard (uniqueLccOracleRulings.filter (fun r => r.cards.contains "Eye of Ojer Taq // Apex Observatory")).size ≥ 5
#guard (uniqueLccOracleRulings.filter (fun r => r.cards.contains "Ore-Rich Stalactite // Cosmium Catalyst")).size ≥ 5
#guard (uniqueLccOracleRulings.filter (fun r => r.cards.contains "Paleontologist's Pick-Axe // Dinosaur Headdress")).size ≥ 5
#guard (uniqueLccOracleRulings.filter (fun r => r.cards.contains "Tetzin, Gnome Champion // The Golden-Gear Colossus")).size ≥ 5

end Mtg.Engine.LccRulingTests.Part1


/-! ### Part 2: Live `Game` checks exercising official LCC Oracle rulings & signature mechanics -/

namespace Mtg.Engine.LccRulingTests.Part2

open Mtg.Engine
open Mtg.Engine.Catalog
open Mtg.Engine.Tests
open Mtg.Engine.FraRulingTests

private def lccMain : Game :=
  emptyHand (emptyHand (skipTo started .precombatMain 40) ⟨0⟩) ⟨1⟩

private def readyBfLcc (g : Game) : Game :=
  { g with objects := g.objects.map fun o =>
    if o.isOnBattlefield then { o with status := { o.status with summoningSick := false } } else o }

private def clearLibLcc (g : Game) (p : PlayerId) : Game :=
  let objs := g.objects.filter fun o => o.zone != Zone.library p
  { g with
    objects := objs
    stateIndex := g.stateIndex.rebuildObjects objs
    players := g.players.map fun (pl : Player) =>
      if pl.id == p then { pl with library := #[] } else pl }

private def hasPermanentLcc (g : Game) (p : PlayerId) (nm : String) : Bool :=
  (g.permanentsOf p).any (fun o => g.name o == nm)

private def isErrLcc {α : Type} : Except String α → Bool
  | .error _ => true
  | .ok _ => false

private def testArtifactTokenLcc : CardDef :=
  fromOracle [
    "Bauble LCC",
    "{0}",
    "Artifact"
  ]

private def testArtifactCreatureLcc : CardDef :=
  fromOracle [
    "Bronze Golem LCC",
    "{2}",
    "Artifact Creature — Golem",
    "2/2"
  ]

private def testVampireLcc : CardDef :=
  fromOracle [
    "Blood Vassal LCC",
    "{1}{B}",
    "Creature — Vampire",
    "2/2"
  ]

private def testVampire2Lcc : CardDef :=
  fromOracle [
    "Night Noble LCC",
    "{2}{B}",
    "Creature — Vampire",
    "3/2"
  ]

private def testPirateDoubleStrikeLcc : CardDef :=
  fromOracle [
    "Twin-Blade Pirate LCC",
    "{2}{R}",
    "Creature — Human Pirate",
    "1/1",
    "Double strike"
  ]

private def testPirate1Lcc : CardDef :=
  fromOracle [
    "Deckhand One LCC",
    "{1}{U}",
    "Creature — Human Pirate",
    "1/1"
  ]

private def testPirate2Lcc : CardDef :=
  fromOracle [
    "Deckhand Two LCC",
    "{1}{B}",
    "Creature — Human Pirate",
    "1/1"
  ]

private def testPirate3Lcc : CardDef :=
  fromOracle [
    "Deckhand Three LCC",
    "{1}{R}",
    "Creature — Human Pirate",
    "1/1"
  ]

private def testHumanSoldierLcc : CardDef :=
  fromOracle [
    "Town Guard LCC",
    "{1}{W}",
    "Creature — Human Soldier",
    "2/2"
  ]

private def testTwoTargetBoltLcc : CardDef :=
  fromOracle [
    "Forked Spark LCC",
    "{R}",
    "Instant",
    "Forked Spark LCC deals 1 damage to each of two target creatures."
  ]

private def testTriggerTargetDamageLcc : CardDef :=
  fromOracle [
    "Spark Imp LCC",
    "{1}{R}",
    "Creature — Imp",
    "1/1",
    "When this creature enters, it deals 1 damage to target creature."
  ]

private def testLifeGainCounterLcc : CardDef :=
  fromOracle [
    "Pridemate LCC",
    "{1}{W}",
    "Creature — Cat Soldier",
    "2/2",
    "Whenever you gain life, put a +1/+1 counter on this creature."
  ]

private def testLifelinkCreatureLcc : CardDef :=
  fromOracle [
    "Sun Knight LCC",
    "{1}{W}",
    "Creature — Human Knight",
    "2/2",
    "Lifelink"
  ]

private def testDinoTokenLcc : CardDef :=
  { (fromOracle [
      "Beast Token LCC",
      "Creature — Beast",
      "3/3"
    ]) with isToken := true }

private def testPingerLcc : CardDef :=
  fromOracle [
    "Spark Mage LCC",
    "{1}{R}",
    "Creature — Human Wizard",
    "1/1",
    "{T}: This creature deals 1 damage to target creature."
  ]

private def testGyExileLcc : CardDef :=
  fromOracle [
    "Grave Purge LCC",
    "{B}",
    "Instant",
    "Exile target card from a graveyard."
  ]

private def testTapInstantLcc : CardDef :=
  fromOracle [
    "Frost Snap LCC",
    "{U}",
    "Instant",
    "Tap target creature."
  ]

private def testTrainingGroundsLcc : CardDef :=
  fromOracle [
    "Training Grounds LCC",
    "{U}",
    "Enchantment",
    "Activated abilities of creatures you control cost {2} less to activate. This effect can't reduce the mana in that cost to less than one mana."
  ]

private def testCost1PingerLcc : CardDef :=
  fromOracle [
    "Spark One LCC",
    "{1}{R}",
    "Creature — Human Wizard",
    "1/1",
    "{1}: This creature deals 1 damage to target creature."
  ]

private def testCost2PingerLcc : CardDef :=
  fromOracle [
    "Spark Two LCC",
    "{1}{R}",
    "Creature — Human Wizard",
    "1/1",
    "{2}: This creature deals 1 damage to target creature."
  ]

private def testGyPingCreatureLcc : CardDef :=
  fromOracle [
    "Cinder Ghoul LCC",
    "{1}{R}",
    "Creature — Goblin",
    "1/1",
    "{R}, Exile this card from your graveyard: It deals 1 damage to target creature."
  ]

private def testCyclingCreatureLcc : CardDef :=
  fromOracle [
    "Cycling Beast LCC",
    "{2}{G}",
    "Creature — Beast",
    "3/3",
    "Cycling {1}"
  ]

private def testGyDrawCreatureLcc : CardDef :=
  fromOracle [
    "Grave Scribe LCC",
    "{2}{B}",
    "Creature — Zombie",
    "2/2",
    "{1}, Exile this card from your graveyard: Draw a card."
  ]

/-! ### Craft (CR 702.167): Non-DFC copy stays in exile (ruling 12353 / CR 712.11a) -/

#guard
  let g0 :=
    withBlackMana
      (addPermanent
        (addPermanent
          (addPermanent (lccMain.addMana ⟨0⟩ .colorless 2) testArtifactTokenLcc ⟨0⟩ ⟨0⟩)
          grizzlyBears ⟨0⟩ ⟨0⟩)
        altarOfTheWretched ⟨0⟩ ⟨0⟩)
      ⟨0⟩ 2
  let bauble := namedPermanent g0 "Bauble LCC"
  let bears := namedPermanent g0 "Grizzly Bears"
  -- Make the single-faced Bauble LCC a copy of Altar of the Wretched
  let gCopy := g0.createEffect (.layered (.objects #[bauble.id]) (.copy altarOfTheWretched) .indefinite)
  let gAct := mustApply (mustApply gCopy ⟨0⟩ (.activate bauble.id 1)) ⟨0⟩ .pay
  let gDone := Idle.settle (mustApply gAct ⟨0⟩ (.choosePermanents #[bears.id])) 40
  -- CR 712.11a: Bauble LCC is not a DFC, so it remains in exile and does NOT return as Wretched Bonemass!
  !hasPermanentLcc gDone ⟨0⟩ "Wretched Bonemass" &&
    !hasPermanentLcc gDone ⟨0⟩ "Bauble LCC" &&
    gDone.objects.any (fun o => o.zone == .exile && o.printed.name == "Bauble LCC")

/-! ### Craft (CR 702.167): Token material ceases to exist and does not count for crafted-with (ruling 12541) -/

#guard
  let g0 :=
    withBlackMana
      (addPermanent
        (addPermanent
          (addPermanent (lccMain.addMana ⟨0⟩ .colorless 2) altarOfTheWretched ⟨0⟩ ⟨0⟩)
          testDinoTokenLcc ⟨0⟩ ⟨0⟩)
        grizzlyBears ⟨0⟩ ⟨0⟩)
      ⟨0⟩ 2
  let altar := namedPermanent g0 "Altar of the Wretched"
  let tok := namedPermanent g0 "Beast Token LCC"
  let bears := namedPermanent g0 "Grizzly Bears"
  let gAct := mustApply (mustApply g0 ⟨0⟩ (.activate altar.id 1)) ⟨0⟩ .pay
  let gDone := Idle.settle (mustApply gAct ⟨0⟩ (.choosePermanents #[tok.id, bears.id])) 40
  let bm := namedPermanent gDone "Wretched Bonemass"
  -- Only nontoken Grizzly Bears (power 2) remains in exile; the 3/3 token ceased to exist (not power 5!)
  bm.status.craftedWith.size == 1 &&
    gDone.power bm == 2 && gDone.toughness bm == 2

/-! ### Craft (CR 702.167): Wretched Bonemass tracks CDA `*/*` power on exiled card (ruling 12374) -/

#guard
  let g0 :=
    withBlackMana
      (addToHand
        (addToHand
          (addToHand
            (addToGraveyard
              (addPermanent (lccMain.addMana ⟨0⟩ .colorless 2) altarOfTheWretched ⟨0⟩ ⟨0⟩)
              tishanaVoiceOfThunder ⟨0⟩)
            plains ⟨0⟩)
          island ⟨0⟩)
        swamp ⟨0⟩)
      ⟨0⟩ 2
  let altar := namedPermanent g0 "Altar of the Wretched"
  let tishGy := namedGraveyardCard g0 ⟨0⟩ "Tishana, Voice of Thunder"
  let gAct := mustApply (mustApply g0 ⟨0⟩ (.activate altar.id 1)) ⟨0⟩ .pay
  let gCraft := Idle.settle (mustApply gAct ⟨0⟩ (.choosePermanents #[tishGy.id])) 40
  let bm := namedPermanent gCraft "Wretched Bonemass"
  let p3 := gCraft.power bm == 3 && gCraft.toughness bm == 3
  -- Add a 4th card to hand -> Tishana's CDA in exile becomes 4/4 -> Wretched Bonemass becomes 4/4!
  let g4 := addToHand gCraft forest ⟨0⟩
  let bm4 := namedPermanent g4 "Wretched Bonemass"
  p3 && g4.power bm4 == 4 && g4.toughness bm4 == 4

/-! ### Craft (CR 702.167): Tetzin, Gnome Champion // The Golden-Gear Colossus (ruling 12532) -/

#guard
  let g0 :=
    addToGraveyard
      (addToGraveyard
        (addToGraveyard
          (addToGraveyard
            (addToGraveyard
              (addToGraveyard
                (addPermanent
                  (addPermanent (lccMain.addMana ⟨0⟩ .colorless 4)
                    tetzinGnomeChampion ⟨0⟩ ⟨0⟩)
                  eyeOfOjerTaq ⟨0⟩ ⟨0⟩)
                testArtifactTokenLcc ⟨0⟩)
              testArtifactTokenLcc ⟨0⟩)
            testArtifactTokenLcc ⟨0⟩)
          testArtifactTokenLcc ⟨0⟩)
        testArtifactTokenLcc ⟨0⟩)
      testArtifactTokenLcc ⟨0⟩
  let tetz := namedPermanent g0 "Tetzin, Gnome Champion"
  let eye := namedPermanent g0 "Eye of Ojer Taq"
  let baubles := (g0.objects.filter (fun o => o.zone == .graveyard ⟨0⟩ && g0.name o == "Bauble LCC")).map (·.id)
  -- Tetzin has 1 activated ability: Craft (index 0)
  let gAct := mustApply (mustApply g0 ⟨0⟩ (.activate tetz.id 0)) ⟨0⟩ .pay
  let gPaid := mustApply gAct ⟨0⟩ (.choosePermanents baubles)
  let gTrig := passBoth gPaid
  -- Target Eye of Ojer Taq with The Golden-Gear Colossus's ETB trigger
  let gDone := Idle.settle (mustApply gTrig ⟨0⟩ (.target (.permanent eye.id))) 40
  let gnomes := (gDone.permanentsOf ⟨0⟩).filter (fun o => gDone.name o == "Gnome")
  hasPermanentLcc gDone ⟨0⟩ "The Golden-Gear Colossus" &&
    hasPermanentLcc gDone ⟨0⟩ "Apex Observatory" &&
    gnomes.size == 2

/-! ### Amulet of Vigor: untaps permanents entering tapped, ignores untapped entries (ruling 12329) -/

#guard
  let g0 := addToHand (addPermanent lccMain amuletOfVigor ⟨0⟩ ⟨0⟩) llanowarReborn ⟨0⟩
  let lr := handCardNamed g0 ⟨0⟩ "Llanowar Reborn"
  -- Llanowar Reborn enters tapped -> Amulet of Vigor triggers and untaps it!
  let gPlayed := mustApply g0 ⟨0⟩ (.playLand lr.id)
  let hasTrig := !gPlayed.stack.isEmpty
  let gSettled := Idle.settle gPlayed 40
  let lrBf := namedPermanent gSettled "Llanowar Reborn"
  -- Playing an untapped Forest does NOT trigger Amulet of Vigor!
  let g0b := addToHand (addPermanent lccMain amuletOfVigor ⟨0⟩ ⟨0⟩) forest ⟨0⟩
  let fCard := handCardNamed g0b ⟨0⟩ "Forest"
  let gPlayedF := mustApply g0b ⟨0⟩ (.playLand fCard.id)
  hasTrig && !lrBf.status.tapped && gPlayedF.stack.isEmpty

/-! ### Charismatic Conqueror: opponent may tap entering creature or give Vampire token (ruling 12397) -/

#guard
  let gTurn1 := skipTo (skipTo lccMain .end 40) .precombatMain 60
  let g0 :=
    withGreenMana
      (addToHand (addPermanent (emptyHand gTurn1 ⟨1⟩) charismaticConqueror ⟨0⟩ ⟨0⟩) grizzlyBears ⟨1⟩)
      ⟨1⟩ 2
  let bears := handCardNamed g0 ⟨1⟩ "Grizzly Bears"
  let gTrig := passBoth (mustApply (mustApply g0 ⟨1⟩ (.cast bears.id)) ⟨1⟩ .pay)
  let gChoice := passBoth gTrig
  -- Branch A: opponent accepts tapping Grizzly Bears -> no Vampire token
  let gTap := Idle.settle (mustApply gChoice ⟨1⟩ .accept) 40
  let tapOk := (namedPermanent gTap "Grizzly Bears").status.tapped && !hasPermanentLcc gTap ⟨0⟩ "Vampire"
  -- Branch B: opponent declines -> Grizzly Bears stays untapped and P0 gets 1/1 lifelink Vampire token!
  let gDec := Idle.settle (mustApply gChoice ⟨1⟩ .decline) 40
  let vamps := (gDec.permanentsOf ⟨0⟩).filter (fun o => gDec.name o == "Vampire")
  let decOk := !(namedPermanent gDec "Grizzly Bears").status.tapped &&
    vamps.size == 1 && gDec.hasSimpleKeyword vamps[0]! .lifelink
  tapOk && decOk

/-! ### Wayta, Trainer Prodigy: doubles damage-dealt triggers; 2 Waytas = 3 triggers; ignores lifegain (rulings 12428, 12521, 12522) -/

#guard
  let g0 :=
    withRedMana
      (addToHand
        (addPermanent
          (addPermanent lccMain waytaTrainerProdigy ⟨0⟩ ⟨0⟩)
          wrathfulRaptors ⟨0⟩ ⟨0⟩)
        shock ⟨0⟩)
      ⟨0⟩ 1
  let raptors := namedPermanent g0 "Wrathful Raptors"
  let sh := handCardNamed g0 ⟨0⟩ "Shock"
  let gDmg := passBoth (mustApply (proposeTargeted g0 ⟨0⟩ sh.id (.permanent raptors.id)) ⟨0⟩ .pay)
  -- Two Wrathful Raptors triggers need targets (order: pick target for each)
  let gT1 := mustApply gDmg ⟨0⟩ (.target (.player ⟨1⟩))
  let gDone := Idle.settle (mustApply gT1 ⟨0⟩ (.target (.player ⟨1⟩))) 40
  -- 2 damage dealt once -> triggers twice -> 4 damage total to opponent!
  let doubleOk := (gDone.player ⟨1⟩).life == (g0.player ⟨1⟩).life - 4
  -- Ruling 12522: Wayta does NOT double lifegain trigger when lifelink creature deals combat damage
  let gTurn0 := readyBfLcc (addPermanent (addPermanent (addPermanent lccMain
    waytaTrainerProdigy ⟨0⟩ ⟨0⟩) testLifeGainCounterLcc ⟨0⟩ ⟨0⟩) testLifelinkCreatureLcc ⟨0⟩ ⟨0⟩)
  let gDecl := skipToPending gTurn0 .declareAttackers 40
  let knight := namedPermanent gDecl "Sun Knight LCC"
  let gPost := skipTo (mustApply gDecl ⟨0⟩ (.declareAttackers #[knight.id])) .postcombatMain 60
  let pm := namedPermanent gPost "Pridemate LCC"
  doubleOk && pm.status.counterCount .plusOnePlusOne == 1

/-! ### Kopala, Warden of Waves: multi-target spell costs only {2} more; triggered abilities unaffected (rulings 12433, 12456) -/

#guard
  let g0 :=
    withRedMana
      (addToHand
        (addPermanent
          (addPermanent (lccMain.addMana ⟨1⟩ .colorless 2) kopalaWardenOfWaves ⟨0⟩ ⟨0⟩)
          merfolkMistbinder ⟨0⟩ ⟨0⟩)
        testTwoTargetBoltLcc ⟨1⟩)
      ⟨1⟩ 1
  let gP1 := mustApply g0 ⟨0⟩ .pass
  let kopala := namedPermanent gP1 "Kopala, Warden of Waves"
  let mist := namedPermanent gP1 "Merfolk Mistbinder"
  let fork := handCardNamed gP1 ⟨1⟩ "Forked Spark LCC"
  -- Targeting TWO Merfolk costs only {2} more (total {2}{R}, NOT {4}{R})!
  let gProp := mustApply (mustApply gP1 ⟨1⟩ (.cast fork.id)) ⟨1⟩ (.targets #[.permanent kopala.id, .permanent mist.id])
  let multiOk :=
    match gProp.apply ⟨1⟩ .pay with
    | .ok gPaid =>
      let gDone := Idle.settle gPaid 40
      (gDone.object! kopala.id).status.damage == 1 && (gDone.object! mist.id).status.damage == 1
    | .error _ => false
  -- Ruling 12433: Triggered ability targeting a Merfolk has NO tax!
  let gTurn1 := skipTo (skipTo lccMain .end 40) .precombatMain 60
  let gTrig0 :=
    withRedMana
      (addToHand
        (addPermanent ((emptyHand gTurn1 ⟨1⟩).addMana ⟨1⟩ .colorless 1) kopalaWardenOfWaves ⟨0⟩ ⟨0⟩)
        testTriggerTargetDamageLcc ⟨1⟩)
      ⟨1⟩ 1
  let imp := handCardNamed gTrig0 ⟨1⟩ "Spark Imp LCC"
  let gImpEtb := passBoth (mustApply (mustApply gTrig0 ⟨1⟩ (.cast imp.id)) ⟨1⟩ .pay)
  let kop2 := namedPermanent gImpEtb "Kopala, Warden of Waves"
  let gImpDone := Idle.settle (mustApply gImpEtb ⟨1⟩ (.target (.permanent kop2.id))) 40
  multiOk && (gImpDone.object! kop2.id).status.damage == 1

/-! ### Coat of Arms: counts creatures, not shared types (rulings 12357, 12421, 12453) -/

#guard
  let g0 :=
    addPermanent
      (addPermanent
        (addPermanent
          (addPermanent
            (addPermanent lccMain coatOfArms ⟨0⟩ ⟨0⟩)
            testPirate1Lcc ⟨0⟩ ⟨0⟩)
          testPirate2Lcc ⟨0⟩ ⟨0⟩)
        testHumanSoldierLcc ⟨1⟩ ⟨1⟩)
      grizzlyBears ⟨0⟩ ⟨0⟩
  let p1 := namedPermanent g0 "Deckhand One LCC"
  let p2 := namedPermanent g0 "Deckhand Two LCC"
  let hs := namedPermanent g0 "Town Guard LCC"
  let gb := namedPermanent g0 "Grizzly Bears"
  -- Each Human Pirate shares Human+Pirate with the other Pirate and Human with Town Guard -> +2/+2 (3/3), NOT +3/+3!
  -- Town Guard shares Human with both Pirates -> +2/+2 (4/4). Grizzly Bears shares nothing -> +0/+0 (2/2).
  g0.power p1 == 3 && g0.toughness p1 == 3 &&
    g0.power p2 == 3 && g0.toughness p2 == 3 &&
    g0.power hs == 4 && g0.toughness hs == 4 &&
    g0.power gb == 2 && g0.toughness gb == 2

/-! ### New Blood: tap summoning-sick Vampire; non-matching chosen type leaves creature non-Vampire (rulings 12478, 12516) -/

#guard
  let g0 :=
    withBlackMana
      (addToGraveyard
        (addToHand
          (addPermanent
            (addPermanent (lccMain.addMana ⟨0⟩ .colorless 2) testVampireLcc ⟨0⟩ ⟨0⟩)
            grizzlyBears ⟨1⟩ ⟨1⟩)
          newBlood ⟨0⟩)
        ragingGoblin ⟨0⟩)
      ⟨0⟩ 2
  let vampRaw := namedPermanent g0 "Blood Vassal LCC"
  -- Give Blood Vassal LCC summoning sickness explicitly (ruling 12516: tapping without {T} ignores summoning sickness!)
  let g0 := { g0 with objects := g0.objects.map fun o =>
    if o.id == vampRaw.id then { o with status := { o.status with summoningSick := true } } else o }
  let vamp := g0.object! vampRaw.id
  let bears := namedPermanent g0 "Grizzly Bears"
  let nb := handCardNamed g0 ⟨0⟩ "New Blood"
  -- Vampire has summoning sickness, yet can be tapped to pay New Blood's additional cost!
  let gProp := proposeTargeted g0 ⟨0⟩ nb.id (.permanent bears.id)
  let gPaid := mustApply (mustApply gProp ⟨0⟩ .pay) ⟨0⟩ (.choosePermanents #[vamp.id])
  let gChoice := passBoth gPaid
  -- Choose "Goblin" (doesn't appear on Grizzly Bears) -> P0 gains control, Bears stays a Bear (not Vampire)!
  let gDone := Idle.settle (mustApply gChoice ⟨0⟩ (.chooseName "Goblin")) 40
  let bearsAfter := gDone.object! bears.id
  vamp.status.summoningSick &&
    (gDone.object! vamp.id).status.tapped &&
    gDone.controllerOf bearsAfter == some ⟨0⟩ &&
    (gDone.subtypes bearsAfter).contains .bear &&
    !(gDone.subtypes bearsAfter).contains .vampire

/-! ### Siren Stormtamer: counters spell or activated ability targeting you/your creature (rulings 12390, 12454) -/

#guard
  let g0 :=
    readyBfLcc
      (withRedMana
        (withBlueMana
          (addToHand
            (addPermanent
              (addPermanent
                (addPermanent lccMain sirenStormtamer ⟨0⟩ ⟨0⟩)
                grizzlyBears ⟨0⟩ ⟨0⟩)
              testPingerLcc ⟨1⟩ ⟨1⟩)
            lightningBolt ⟨1⟩)
          ⟨0⟩ 2)
        ⟨1⟩ 1)
  -- Case A: P1 casts Lightning Bolt targeting P0's Grizzly Bears -> P0 activates Siren Stormtamer to counter it!
  let gP1 := mustApply g0 ⟨0⟩ .pass
  let bears := namedPermanent gP1 "Grizzly Bears"
  let siren := namedPermanent gP1 "Siren Stormtamer"
  let bolt := handCardNamed gP1 ⟨1⟩ "Lightning Bolt"
  let gSpellOnStack := mustApply (mustApply (proposeTargeted gP1 ⟨1⟩ bolt.id (.permanent bears.id)) ⟨1⟩ .pay) ⟨1⟩ .pass
  let boltStack := gSpellOnStack.stack.back!
  let gCountered := Idle.settle
    (mustApply (mustApply (mustApply gSpellOnStack ⟨0⟩ (.activate siren.id 0))
      ⟨0⟩ (.target (.card boltStack.objectId))) ⟨0⟩ .pay) 40
  let spellCounteredOk := hasPermanentLcc gCountered ⟨0⟩ "Grizzly Bears" && !hasPermanentLcc gCountered ⟨0⟩ "Siren Stormtamer"
  -- Case B: P1 activates Spark Mage LCC targeting P0's Grizzly Bears -> Siren Stormtamer counters the activated ability!
  let pinger := namedPermanent gP1 "Spark Mage LCC"
  let gAbOnStack := mustApply (mustApply (mustApply gP1 ⟨1⟩ (.activate pinger.id 0))
    ⟨1⟩ (.target (.permanent bears.id))) ⟨1⟩ .pass
  let abStack := gAbOnStack.stack.back!
  let gAbCountered := Idle.settle
    (mustApply (mustApply (mustApply gAbOnStack ⟨0⟩ (.activate siren.id 0))
      ⟨0⟩ (.target (.card abStack.objectId))) ⟨0⟩ .pay) 40
  let abCounteredOk := (gAbCountered.object! bears.id).status.damage == 0
  spellCounteredOk && abCounteredOk

/-! ### Admiral Beckett Brass: 3 distinct Pirates trigger theft; 1 double-strike Pirate does NOT (rulings 12291, 12383) -/

#guard
  -- Case A: 3 distinct Pirates deal combat damage to P1 -> end-step trigger steals P1's Grizzly Bears!
  let g0 :=
    readyBfLcc
      (addPermanent
        (addPermanent
          (addPermanent
            (addPermanent
              (addPermanent lccMain admiralBeckettBrass ⟨0⟩ ⟨0⟩)
              testPirate1Lcc ⟨0⟩ ⟨0⟩)
            testPirate2Lcc ⟨0⟩ ⟨0⟩)
          testPirate3Lcc ⟨0⟩ ⟨0⟩)
        grizzlyBears ⟨1⟩ ⟨1⟩)
  let gDecl := skipToPending g0 .declareAttackers 40
  let p1 := namedPermanent gDecl "Deckhand One LCC"
  let p2 := namedPermanent gDecl "Deckhand Two LCC"
  let p3 := namedPermanent gDecl "Deckhand Three LCC"
  let gEnd := skipTo (mustApply gDecl ⟨0⟩ (.declareAttackers #[p1.id, p2.id, p3.id])) .end 80
  let bears := namedPermanent gEnd "Grizzly Bears"
  let gStolen := Idle.settle gEnd 40
  let threeOk := gStolen.controllerOf (gStolen.object! bears.id) == some ⟨0⟩
  -- Case B: 1 Pirate with double strike deals combat damage twice (2 hits, 1 distinct Pirate) -> NO trigger!
  let g0b :=
    readyBfLcc
      (addPermanent
        (addPermanent
          (addPermanent lccMain admiralBeckettBrass ⟨0⟩ ⟨0⟩)
          testPirateDoubleStrikeLcc ⟨0⟩ ⟨0⟩)
        grizzlyBears ⟨1⟩ ⟨1⟩)
  let gDeclB := skipToPending g0b .declareAttackers 40
  let ds := namedPermanent gDeclB "Twin-Blade Pirate LCC"
  let gEndB := skipTo (mustApply gDeclB ⟨0⟩ (.declareAttackers #[ds.id])) .end 80
  let dsNoTrig := gEndB.stack.isEmpty && gEndB.pending == .none
  threeOk && dsNoTrig

/-! ### Timothar, Baron of Bats: nontoken Vampire dies -> Bat token -> combat damage returns exiled Vampire (rulings 12465, 12510) -/

#guard
  let g0 :=
    withRedMana
      (addToHand
        (addPermanent
          (addPermanent (lccMain.addMana ⟨0⟩ .colorless 1) timotharBaronOfBats ⟨0⟩ ⟨0⟩)
          testVampireLcc ⟨0⟩ ⟨0⟩)
        shock ⟨0⟩)
      ⟨0⟩ 1
  let vamp := namedPermanent g0 "Blood Vassal LCC"
  let sh := handCardNamed g0 ⟨0⟩ "Shock"
  let gTrig := passBoth (mustApply (proposeTargeted g0 ⟨0⟩ sh.id (.permanent vamp.id)) ⟨0⟩ .pay)
  let gPrompt := passBoth gTrig
  let gBat := Idle.settle (mustApply gPrompt ⟨0⟩ .accept) 40
  let batCreated := hasPermanentLcc gBat ⟨0⟩ "Bat" &&
    gBat.objects.any (fun o => o.zone == .exile && gBat.name o == "Blood Vassal LCC")
  -- Next turn: Bat deals combat damage to opponent -> Bat sacrificed, Blood Vassal LCC returns tapped!
  let gBatReady := readyBfLcc gBat
  let gDecl := skipToPending gBatReady .declareAttackers 40
  let bat := namedPermanent gDecl "Bat"
  let gPost := skipTo (mustApply gDecl ⟨0⟩ (.declareAttackers #[bat.id])) .postcombatMain 80
  let vampBack := namedPermanent gPost "Blood Vassal LCC"
  batCreated && !hasPermanentLcc gPost ⟨0⟩ "Bat" && vampBack.status.tapped

/-! ### Mimic Vat: imprints opponent's dying creature, swaps imprinted card, creates haste copy exiled at end step (rulings 12295, 12379, 12486) -/

#guard
  let g0 :=
    withRedMana
      (addToHand
        (addToHand
          (addPermanent
            (addPermanent
              (addPermanent (lccMain.addMana ⟨0⟩ .colorless 3) mimicVat ⟨0⟩ ⟨0⟩)
              grizzlyBears ⟨1⟩ ⟨1⟩)
            hillGiant ⟨1⟩ ⟨1⟩)
          shock ⟨0⟩)
        lightningBolt ⟨0⟩)
      ⟨0⟩ 2
  -- Kill opponent's Grizzly Bears -> imprint it onto Mimic Vat
  let bears := namedPermanent g0 "Grizzly Bears"
  let sh := handCardNamed g0 ⟨0⟩ "Shock"
  let gImp1 := passBoth (passBoth (mustApply (proposeTargeted g0 ⟨0⟩ sh.id (.permanent bears.id)) ⟨0⟩ .pay))
  let gAfter1 := Idle.settle (mustApply gImp1 ⟨0⟩ .accept) 40
  let bearsExiled := gAfter1.objects.any (fun o => o.zone == .exile && gAfter1.name o == "Grizzly Bears")
  -- Kill opponent's Hill Giant -> imprint it -> Grizzly Bears returns to P1's graveyard!
  let giant := namedPermanent gAfter1 "Hill Giant"
  let bolt := handCardNamed gAfter1 ⟨0⟩ "Lightning Bolt"
  let gImp2 := passBoth (passBoth (mustApply (proposeTargeted gAfter1 ⟨0⟩ bolt.id (.permanent giant.id)) ⟨0⟩ .pay))
  let gAfter2 := Idle.settle (mustApply gImp2 ⟨0⟩ .accept) 40
  let swappedOk :=
    gAfter2.objects.any (fun o => o.zone == .graveyard ⟨1⟩ && gAfter2.name o == "Grizzly Bears") &&
    gAfter2.objects.any (fun o => o.zone == .exile && gAfter2.name o == "Hill Giant")
  -- Activate Mimic Vat `{3}, {T}` (index 0) -> creates haste token copy of Hill Giant
  let vat := namedPermanent gAfter2 "Mimic Vat"
  let gTok := Idle.settle (mustApply (mustApply gAfter2 ⟨0⟩ (.activate vat.id 0)) ⟨0⟩ .pay) 40
  let tok := namedPermanent gTok "Hill Giant"
  let tokOk := tok.printed.isToken && gTok.hasSimpleKeyword tok .haste
  -- Advance past end step -> token is exiled!
  let gNext := skipTo gTok .upkeep 80
  bearsExiled && swappedOk && tokOk && !hasPermanentLcc gNext ⟨0⟩ "Hill Giant"

/-! ### Ruinous Intrusion: exiles artifact/enchantment and puts MV +1/+1 counters on creature (ruling 12518) -/

#guard
  let g0 :=
    withGreenMana
      (addToHand
        (addPermanent
          (addPermanent (lccMain.addMana ⟨0⟩ .colorless 3) coercivePortal ⟨1⟩ ⟨1⟩)
          grizzlyBears ⟨0⟩ ⟨0⟩)
        ruinousIntrusion ⟨0⟩)
      ⟨0⟩ 1
  let portal := namedPermanent g0 "Coercive Portal"
  let bears := namedPermanent g0 "Grizzly Bears"
  let ri := handCardNamed g0 ⟨0⟩ "Ruinous Intrusion"
  let gDone := Idle.settle
    (mustApply (mustApply (proposeTargeted g0 ⟨0⟩ ri.id (.permanent portal.id))
      ⟨0⟩ (.target (.permanent bears.id))) ⟨0⟩ .pay) 40
  let bearsAfter := gDone.object! bears.id
  !hasPermanentLcc gDone ⟨1⟩ "Coercive Portal" &&
    bearsAfter.status.counterCount .plusOnePlusOne == 4 &&
    gDone.power bearsAfter == 6 && gDone.toughness bearsAfter == 6

/-! ### Deathgorge Scavenger: creature vs noncreature vs artifact creature exile (ruling 12507) -/

#guard
  -- Case A: Artifact creature exiled -> creature ONLY (gain 2 life, NO +1/+1 pump!)
  let g0a :=
    withGreenMana
      (addToGraveyard
        (addToHand (lccMain.addMana ⟨0⟩ .colorless 2) deathgorgeScavenger ⟨0⟩)
        testArtifactCreatureLcc ⟨1⟩)
      ⟨0⟩ 1
  let scavA := handCardNamed g0a ⟨0⟩ "Deathgorge Scavenger"
  let golemGy := namedGraveyardCard g0a ⟨1⟩ "Bronze Golem LCC"
  let gEtbA := passBoth (mustApply (mustApply g0a ⟨0⟩ (.cast scavA.id)) ⟨0⟩ .pay)
  let gPromptA := passBoth (mustApply gEtbA ⟨0⟩ (.target (.card golemGy.id)))
  let gDoneA := Idle.settle (mustApply gPromptA ⟨0⟩ .accept) 40
  let scavBfA := namedPermanent gDoneA "Deathgorge Scavenger"
  let artCreatOk := (gDoneA.player ⟨0⟩).life == (g0a.player ⟨0⟩).life + 2 &&
    gDoneA.power scavBfA == 3 && gDoneA.toughness scavBfA == 2
  -- Case B: Noncreature instant exiled -> +1/+1 pump (4/3), NO life gain!
  let g0b :=
    withGreenMana
      (addToGraveyard
        (addToHand (lccMain.addMana ⟨0⟩ .colorless 2) deathgorgeScavenger ⟨0⟩)
        shock ⟨1⟩)
      ⟨0⟩ 1
  let scavB := handCardNamed g0b ⟨0⟩ "Deathgorge Scavenger"
  let shGy := namedGraveyardCard g0b ⟨1⟩ "Shock"
  let gEtbB := passBoth (mustApply (mustApply g0b ⟨0⟩ (.cast scavB.id)) ⟨0⟩ .pay)
  let gPromptB := passBoth (mustApply gEtbB ⟨0⟩ (.target (.card shGy.id)))
  let gDoneB := Idle.settle (mustApply gPromptB ⟨0⟩ .accept) 40
  let scavBfB := namedPermanent gDoneB "Deathgorge Scavenger"
  let nonCreatOk := (gDoneB.player ⟨0⟩).life == (g0b.player ⟨0⟩).life &&
    gDoneB.power scavBfB == 4 && gDoneB.toughness scavBfB == 3
  artCreatOk && nonCreatOk

/-! ### The Grim Captain's Locker: grants Escape to graveyard creatures until end of turn -/

#guard
  let g0 :=
    withBlackMana
      (addToGraveyard
        (addToGraveyard
          (addToGraveyard
            (addToGraveyard
              (addToGraveyard
                (addPermanent (lccMain.addMana ⟨0⟩ .colorless 3) theGrimCaptainsLocker ⟨0⟩ ⟨0⟩)
                grizzlyBears ⟨0⟩)
              plains ⟨0⟩)
            island ⟨0⟩)
          swamp ⟨0⟩)
        forest ⟨0⟩)
      ⟨0⟩ 1
  let locker := namedPermanent g0 "The Grim Captain's Locker"
  -- Index 0 is `{T}: Surveil 1`, index 1 is `{T}: grant Escape`
  let gGranted := Idle.settle (mustApply g0 ⟨0⟩ (.activate locker.id 1)) 40
  let bearsGy := namedGraveyardCard gGranted ⟨0⟩ "Grizzly Bears"
  let exileIds := (gGranted.objects.filter (fun o => o.zone == .graveyard ⟨0⟩ && o.id != bearsGy.id)).map (·.id)
  let gCast := mustApply (mustApply gGranted ⟨0⟩ (.cast bearsGy.id)) ⟨0⟩ .pay
  let gDone := Idle.settle (mustApply gCast ⟨0⟩ (.choosePermanents exileIds)) 40
  hasPermanentLcc gDone ⟨0⟩ "Grizzly Bears" &&
    (gDone.objects.filter (·.zone == .exile)).size == 4

/-! ### Wrathful Raptors & Temple Altisaur: non-Dinosaur target restriction, lethal damage trigger, prevention cap (rulings 12279, 12376, 12492) -/

#guard
  -- Wrathful Raptors: lethal damage triggers and cannot target a Dinosaur!
  let g0 :=
    withRedMana
      (addToHand
        (addToHand
          (addPermanent
            (addPermanent lccMain wrathfulRaptors ⟨0⟩ ⟨0⟩)
            templeAltisaur ⟨1⟩ ⟨1⟩)
          lightningBolt ⟨0⟩)
        shock ⟨0⟩)
      ⟨0⟩ 2
  let raptors := namedPermanent g0 "Wrathful Raptors"
  let dinoOpp := namedPermanent g0 "Temple Altisaur"
  let bolt := handCardNamed g0 ⟨0⟩ "Lightning Bolt"
  let sh := handCardNamed g0 ⟨0⟩ "Shock"
  -- Deal 3 then 2 damage (5 lethal damage to 5/5 Wrathful Raptors)
  let gHit1 := passBoth (mustApply (proposeTargeted g0 ⟨0⟩ bolt.id (.permanent raptors.id)) ⟨0⟩ .pay)
  -- Cannot target opponent's Dinosaur (Temple Altisaur)!
  let dinoTargetRejected := isErrLcc (gHit1.apply ⟨0⟩ (.target (.permanent dinoOpp.id)))
  let gAfter1 := Idle.settle (mustApply gHit1 ⟨0⟩ (.target (.player ⟨1⟩))) 40
  let gHit2 := passBoth (mustApply (proposeTargeted gAfter1 ⟨0⟩ sh.id (.permanent raptors.id)) ⟨0⟩ .pay)
  let gAfter2 := Idle.settle (mustApply gHit2 ⟨0⟩ (.target (.player ⟨1⟩))) 40
  -- Temple Altisaur: two Temple Altisaurs still prevent all but 1 damage (not 0!)
  let g0t :=
    withRedMana
      (addToHand
        (addPermanent
          (addPermanent
            (addPermanent lccMain templeAltisaur ⟨0⟩ ⟨0⟩)
            templeAltisaur ⟨0⟩ ⟨0⟩)
          wrathfulRaptors ⟨0⟩ ⟨0⟩)
        lightningBolt ⟨0⟩)
      ⟨0⟩ 1
  let rapT := namedPermanent g0t "Wrathful Raptors"
  let boltT := handCardNamed g0t ⟨0⟩ "Lightning Bolt"
  let gPrev := passBoth (mustApply (proposeTargeted g0t ⟨0⟩ boltT.id (.permanent rapT.id)) ⟨0⟩ .pay)
  -- Two Temple Altisaurs trigger replacement choice -> apply both -> still 1 damage dealt!
  let gPrevSettled := Idle.settle gPrev 40
  let rapTAfter := gPrevSettled.object! rapT.id
  dinoTargetRejected &&
    !hasPermanentLcc gAfter2 ⟨0⟩ "Wrathful Raptors" &&
    (gAfter2.player ⟨1⟩).life == (g0.player ⟨1⟩).life - 5 &&
    rapTAfter.status.damage == 1

/-! ### Gemcutter Buccaneer: creates tapped Treasure Equipment with +2/+0 and Equip Pirate {1} -/

#guard
  let g0 :=
    withRedMana
      (addToHand (lccMain.addMana ⟨0⟩ .colorless 4) gemcutterBuccaneer ⟨0⟩)
      ⟨0⟩ 1
  let gb := handCardNamed g0 ⟨0⟩ "Gemcutter Buccaneer"
  let gDone := Idle.settle (mustApply (mustApply g0 ⟨0⟩ (.cast gb.id)) ⟨0⟩ .pay) 40
  let treas := namedPermanent gDone "Treasure"
  let bucc := namedPermanent gDone "Gemcutter Buccaneer"
  let isEq := (gDone.subtypes treas).contains .equipment && treas.status.tapped
  -- Equip Treasure onto Gemcutter Buccaneer (a Pirate) using Equip Pirate {1} (index 1, after Treasure mana ability 0)
  let eqIdx? := (gDone.activatedAbilitiesOf treas).findIdx? fun ab => ab.isEquip && ab.cost.manaCost.genericCount == 1
  match eqIdx? with
  | none => false
  | some eqIdx =>
    let gEq := Idle.settle
      (mustApply (mustApply (mustApply gDone ⟨0⟩ (.activate treas.id eqIdx))
        ⟨0⟩ (.target (.permanent bucc.id))) ⟨0⟩ .pay) 40
    let buccAfter := gEq.object! bucc.id
    isEq && gEq.power buccAfter == 3 && gEq.toughness buccAfter == 3

/-! ### Heirloom Blade: reveals until matching creature type card when equipped creature dies (ruling 12548) -/

#guard
  let gBase := clearLibLcc lccMain ⟨0⟩
  -- Top of library: Grizzly Bears (Bear, skip), then Night Noble LCC (Vampire, take!)
  let gLib := addToLibraryTop (addToLibraryTop gBase testVampire2Lcc ⟨0⟩) grizzlyBears ⟨0⟩
  let g0 :=
    withRedMana
      (addToHand
        (addPermanent
          (addPermanent (gLib.addMana ⟨0⟩ .colorless 1) heirloomBlade ⟨0⟩ ⟨0⟩)
          testVampireLcc ⟨0⟩ ⟨0⟩)
        lightningBolt ⟨0⟩)
      ⟨0⟩ 1
  let blade := namedPermanent g0 "Heirloom Blade"
  let vamp := namedPermanent g0 "Blood Vassal LCC"
  -- Equip Heirloom Blade ({1}, index 0) -> Vampire becomes 5/3!
  let gEq := Idle.settle
    (mustApply (mustApply (mustApply g0 ⟨0⟩ (.activate blade.id 0))
      ⟨0⟩ (.target (.permanent vamp.id))) ⟨0⟩ .pay) 40
  let buffed := gEq.power (gEq.object! vamp.id) == 5 && gEq.toughness (gEq.object! vamp.id) == 3
  -- Kill equipped Vampire with Lightning Bolt (3 damage = lethal to 5/3)
  let bolt := handCardNamed gEq ⟨0⟩ "Lightning Bolt"
  let gTrig := passBoth (passBoth (mustApply (proposeTargeted gEq ⟨0⟩ bolt.id (.permanent vamp.id)) ⟨0⟩ .pay))
  let gDone := Idle.settle (mustApply gTrig ⟨0⟩ .accept) 40
  buffed &&
    (gDone.handObjects ⟨0⟩).any (fun o => gDone.name o == "Night Noble LCC") &&
    !(gDone.handObjects ⟨0⟩).any (fun o => gDone.name o == "Grizzly Bears")

/-! ### Clavileño, First of the Blessed: grants Demon subtype and dies draw + 4/3 flying Vampire Demon token -/

#guard
  let g0 :=
    readyBfLcc
      (withRedMana
        (addToHand
          (addPermanent
            (addPermanent lccMain clavilenoFirstOfTheBlessed ⟨0⟩ ⟨0⟩)
            testVampireLcc ⟨0⟩ ⟨0⟩)
          shock ⟨0⟩)
        ⟨0⟩ 1)
  let gDecl := skipToPending g0 .declareAttackers 40
  let vamp := namedPermanent gDecl "Blood Vassal LCC"
  let gTrig := mustApply gDecl ⟨0⟩ (.declareAttackers #[vamp.id])
  let gBlessed := Idle.settle (mustApply gTrig ⟨0⟩ (.target (.permanent vamp.id))) 40
  let vampB := gBlessed.object! vamp.id
  let isDemonNow := (gBlessed.subtypes vampB).contains .demon && (gBlessed.subtypes vampB).contains .vampire
  let handBefore := (gBlessed.player ⟨0⟩).hand.size
  -- Kill the blessed Vampire with Shock (add {R} now since mana pools empty between steps!)
  let gBlessed := withRedMana gBlessed ⟨0⟩ 1
  let sh := handCardNamed gBlessed ⟨0⟩ "Shock"
  let gDone := Idle.settle (mustApply (proposeTargeted gBlessed ⟨0⟩ sh.id (.permanent vamp.id)) ⟨0⟩ .pay) 40
  let vdToks := (gDone.permanentsOf ⟨0⟩).filter (fun o =>
    o.printed.isToken && (gDone.subtypes o).contains .demon && (gDone.subtypes o).contains .vampire)
  isDemonNow &&
    (gDone.player ⟨0⟩).hand.size == handBefore && -- cast 1 Shock (-1), drew 1 (+1)
    vdToks.size == 1 &&
    vdToks[0]!.status.tapped &&
    gDone.power vdToks[0]! == 4 && gDone.toughness vdToks[0]! == 3 &&
    gDone.hasSimpleKeyword vdToks[0]! .flying

/-! ### Mimic Vat: dead card exiled in response keeps previous imprint; two Mimic Vats keep first (ruling 12327) -/

#guard
  -- Case A: Mimic Vat holds Grizzly Bears, Hill Giant dies, Grave Purge exiles Hill Giant in response.
  -- Accepting Mimic Vat's trigger must leave Grizzly Bears exiled (NOT returned to graveyard)!
  let g0 :=
    withBlackMana
      (withRedMana
        (addToHand
          (addToHand
            (addToHand
              (addPermanent
                (addPermanent
                  (addPermanent lccMain mimicVat ⟨0⟩ ⟨0⟩)
                  grizzlyBears ⟨1⟩ ⟨1⟩)
                hillGiant ⟨1⟩ ⟨1⟩)
              shock ⟨0⟩)
            lightningBolt ⟨0⟩)
          testGyExileLcc ⟨0⟩)
        ⟨0⟩ 2)
      ⟨0⟩ 1
  let bears := namedPermanent g0 "Grizzly Bears"
  let sh := handCardNamed g0 ⟨0⟩ "Shock"
  let gImp1 := passBoth (passBoth (mustApply (proposeTargeted g0 ⟨0⟩ sh.id (.permanent bears.id)) ⟨0⟩ .pay))
  let gAfter1 := Idle.settle (mustApply gImp1 ⟨0⟩ .accept) 40
  let giant := namedPermanent gAfter1 "Hill Giant"
  let bolt := handCardNamed gAfter1 ⟨0⟩ "Lightning Bolt"
  -- Kill Hill Giant -> Mimic Vat trigger is now on the stack (not yet resolved)
  let gVatTrig := passBoth (mustApply (proposeTargeted gAfter1 ⟨0⟩ bolt.id (.permanent giant.id)) ⟨0⟩ .pay)
  let giantGy := namedGraveyardCard gVatTrig ⟨1⟩ "Hill Giant"
  let purge := handCardNamed gVatTrig ⟨0⟩ "Grave Purge LCC"
  -- In response to Mimic Vat's trigger, exile Hill Giant from graveyard with Grave Purge!
  let gPurged := passBoth (mustApply (proposeTargeted gVatTrig ⟨0⟩ purge.id (.card giantGy.id)) ⟨0⟩ .pay)
  -- Now Mimic Vat's trigger resolves; even if P0 accepts, Grizzly Bears MUST stay exiled!
  let gVatRes := passBoth gPurged
  let gCaseADone :=
    match gVatRes.pending with
    | .resolutionChoice ⟨0⟩ _ => Idle.settle (mustApply gVatRes ⟨0⟩ .accept) 40
    | _ => Idle.settle gVatRes 40
  let caseAOk :=
    gCaseADone.objects.any (fun o => o.zone == .exile && gCaseADone.name o == "Grizzly Bears") &&
    !(gCaseADone.objects.any (fun o => o.zone == .graveyard ⟨1⟩ && gCaseADone.name o == "Grizzly Bears"))
  -- Case B: Two Mimic Vats on the battlefield and one Grizzly Bears dies; accepting both leaves the first Vat holding it!
  let g0b :=
    withRedMana
      (addToHand
        (addPermanent
          (addPermanent
            (addPermanent (lccMain.addMana ⟨0⟩ .colorless 3) mimicVat ⟨0⟩ ⟨0⟩)
            mimicVat ⟨0⟩ ⟨0⟩)
          grizzlyBears ⟨1⟩ ⟨1⟩)
        shock ⟨0⟩)
      ⟨0⟩ 1
  let bearsB := namedPermanent g0b "Grizzly Bears"
  let shB := handCardNamed g0b ⟨0⟩ "Shock"
  let gTrigB0 := passBoth (mustApply (proposeTargeted g0b ⟨0⟩ shB.id (.permanent bearsB.id)) ⟨0⟩ .pay)
  -- Two simultaneous Mimic Vat triggers controlled by P0 require ordering first (CR 603.3b)
  let gTrigB :=
    match gTrigB0.pending with
    | .chooseTriggerToStack ⟨0⟩ => mustApply gTrigB0 ⟨0⟩ (.stackTriggers #[0, 1])
    | _ => gTrigB0
  -- First Vat trigger resolves: accept (exiles Grizzly Bears linked to first Vat)
  let gP1 := passBoth gTrigB
  let gAfterVat1 := mustApply gP1 ⟨0⟩ .accept
  -- Second Vat trigger resolves: accept (cannot exile Grizzly Bears since it left the graveyard)
  let gP2 := passBoth gAfterVat1
  let gCaseBDone :=
    match gP2.pending with
    | .resolutionChoice ⟨0⟩ _ => Idle.settle (mustApply gP2 ⟨0⟩ .accept) 40
    | _ => Idle.settle gP2 40
  let vats := (gCaseBDone.permanentsOf ⟨0⟩).filter (fun o => gCaseBDone.name o == "Mimic Vat")
  let bearsExileObjs := gCaseBDone.objects.filter (fun o => o.zone == .exile && gCaseBDone.name o == "Grizzly Bears")
  let linkedVats := vats.filter fun v =>
    bearsExileObjs.any (fun b => b.exiledBy == some v.id)
  let caseBOk := bearsExileObjs.size == 1 && linkedVats.size == 1
  caseAOk && caseBOk

/-! ### Timothar, Baron of Bats: cannot pay {1} if Vampire left graveyard before trigger resolves (ruling 12410) -/

#guard
  let g0 :=
    withBlackMana
      (withRedMana
        (addToHand
          (addToHand
            (addPermanent
              (addPermanent (lccMain.addMana ⟨0⟩ .colorless 1) timotharBaronOfBats ⟨0⟩ ⟨0⟩)
              testVampireLcc ⟨0⟩ ⟨0⟩)
            shock ⟨0⟩)
          testGyExileLcc ⟨0⟩)
        ⟨0⟩ 1)
      ⟨0⟩ 1
  let vamp := namedPermanent g0 "Blood Vassal LCC"
  let sh := handCardNamed g0 ⟨0⟩ "Shock"
  let gTrig := passBoth (mustApply (proposeTargeted g0 ⟨0⟩ sh.id (.permanent vamp.id)) ⟨0⟩ .pay)
  let vampGy := namedGraveyardCard gTrig ⟨0⟩ "Blood Vassal LCC"
  let purge := handCardNamed gTrig ⟨0⟩ "Grave Purge LCC"
  -- Exile Blood Vassal LCC from graveyard in response to Timothar's trigger!
  let gPurged := passBoth (mustApply (proposeTargeted gTrig ⟨0⟩ purge.id (.card vampGy.id)) ⟨0⟩ .pay)
  -- Timothar's trigger resolves with NO {1} payment prompt offered, {1} stays in pool, and no Bat token!
  let gDone := passBoth gPurged
  gDone.pending == .none &&
    gDone.stack.isEmpty &&
    (gDone.player ⟨0⟩).manaPool.total == 1 &&
    !hasPermanentLcc gDone ⟨0⟩ "Bat"

/-! ### Kopala, Warden of Waves: taxes off-battlefield abilities and applies tax BEFORE reductions (CR 601.2f) -/

#guard
  -- Case A: Opponent activates creature card ability from graveyard targeting Kopala -> costs {2}{R}, not {R}!
  let g0 :=
    withRedMana
      (addToGraveyard
        (addPermanent lccMain kopalaWardenOfWaves ⟨0⟩ ⟨0⟩)
        testGyPingCreatureLcc ⟨1⟩)
      ⟨1⟩ 1
  let gP1 := mustApply g0 ⟨0⟩ .pass
  let kopala := namedPermanent gP1 "Kopala, Warden of Waves"
  let ghoul := namedGraveyardCard gP1 ⟨1⟩ "Cinder Ghoul LCC"
  let gPropPoor := mustApply (mustApply gP1 ⟨1⟩ (.activate ghoul.id 0)) ⟨1⟩ (.target (.permanent kopala.id))
  let lockedPoor := gPropPoor.proposedSpell.map (·.cost.manaValue) == some 3
  let gRevPoor := mustApply gPropPoor ⟨1⟩ .pay
  let poorReverted := gRevPoor.stack.isEmpty && gRevPoor.objects.any (fun o => o.id == ghoul.id && o.zone == .graveyard ⟨1⟩)
  let gP1Rich := gP1.addMana ⟨1⟩ .colorless 2
  let gDoneRich := Idle.settle
    (mustApply (mustApply (mustApply gP1Rich ⟨1⟩ (.activate ghoul.id 0))
      ⟨1⟩ (.target (.permanent kopala.id))) ⟨1⟩ .pay) 40
  let gyTaxOk := lockedPoor && poorReverted && (gDoneRich.object! kopala.id).status.damage == 1
  -- Case B: CR 601.2f — Kopala +{2} applied BEFORE Training Grounds -{2} (min 1):
  --   Printed {1}: 1 + 2 - 2 = {1} (NOT {3})
  --   Printed {2}: 2 + 2 - 2 = {2} (NOT {3})
  --   Without Training Grounds, printed {1}: 1 + 2 = {3}
  let gTG :=
    addPermanent
      (addPermanent
        (addPermanent
          (addPermanent (lccMain.addMana ⟨1⟩ .colorless 4) kopalaWardenOfWaves ⟨0⟩ ⟨0⟩)
          testTrainingGroundsLcc ⟨1⟩ ⟨1⟩)
        testCost1PingerLcc ⟨1⟩ ⟨1⟩)
      testCost2PingerLcc ⟨1⟩ ⟨1⟩
  let gTGP1 := mustApply gTG ⟨0⟩ .pass
  let kopTG := namedPermanent gTGP1 "Kopala, Warden of Waves"
  let p1Card := namedPermanent gTGP1 "Spark One LCC"
  let p2Card := namedPermanent gTGP1 "Spark Two LCC"
  let gProp1 := mustApply (mustApply gTGP1 ⟨1⟩ (.activate p1Card.id 0)) ⟨1⟩ (.target (.permanent kopTG.id))
  let gProp2 := mustApply (mustApply gTGP1 ⟨1⟩ (.activate p2Card.id 0)) ⟨1⟩ (.target (.permanent kopTG.id))
  let tgCost1Ok := gProp1.proposedSpell.map (·.cost.manaValue) == some 1
  let tgCost2Ok := gProp2.proposedSpell.map (·.cost.manaValue) == some 2
  let gNoTG :=
    addPermanent
      (addPermanent (lccMain.addMana ⟨1⟩ .colorless 4) kopalaWardenOfWaves ⟨0⟩ ⟨0⟩)
      testCost1PingerLcc ⟨1⟩ ⟨1⟩
  let gNoTGP1 := mustApply gNoTG ⟨0⟩ .pass
  let kopNoTG := namedPermanent gNoTGP1 "Kopala, Warden of Waves"
  let p1NoTG := namedPermanent gNoTGP1 "Spark One LCC"
  let gPropNoTG := mustApply (mustApply gNoTGP1 ⟨1⟩ (.activate p1NoTG.id 0)) ⟨1⟩ (.target (.permanent kopNoTG.id))
  let noTgCostOk := gPropNoTG.proposedSpell.map (·.cost.manaValue) == some 3
  gyTaxOk && tgCost1Ok && tgCost2Ok && noTgCostOk

/-! ### Charismatic Conqueror: already tapped or left battlefield skips choice and creates Vampire (ruling 12397) -/

#guard
  let gTurn1 := skipTo (skipTo lccMain .end 40) .precombatMain 60
  -- Case A: Entering creature is tapped in response -> no tap choice offered, Vampire token created!
  let g0a :=
    withBlueMana
      (withGreenMana
        (addToHand
          (addToHand (addPermanent (emptyHand gTurn1 ⟨1⟩) charismaticConqueror ⟨0⟩ ⟨0⟩) grizzlyBears ⟨1⟩)
          testTapInstantLcc ⟨0⟩)
        ⟨1⟩ 2)
      ⟨0⟩ 1
  let bearsA := handCardNamed g0a ⟨1⟩ "Grizzly Bears"
  let gTrigA := passBoth (mustApply (mustApply g0a ⟨1⟩ (.cast bearsA.id)) ⟨1⟩ .pay)
  let bearsBfA := namedPermanent gTrigA "Grizzly Bears"
  let tapSp := handCardNamed gTrigA ⟨0⟩ "Frost Snap LCC"
  -- P1 passes priority -> P0 taps Grizzly Bears in response -> Charismatic Conqueror trigger resolves directly!
  let gTappedA := passBoth (mustApply (proposeTargeted (mustApply gTrigA ⟨1⟩ .pass) ⟨0⟩ tapSp.id (.permanent bearsBfA.id)) ⟨0⟩ .pay)
  let gDoneA := passBoth gTappedA
  let vampsA := (gDoneA.permanentsOf ⟨0⟩).filter (fun o => gDoneA.name o == "Vampire")
  let caseAOk := gDoneA.pending == .none && gDoneA.stack.isEmpty &&
    vampsA.size == 1 && gDoneA.hasSimpleKeyword vampsA[0]! .lifelink
  -- Case B: Entering creature is destroyed in response -> no tap choice offered, Vampire token created!
  let g0b :=
    withRedMana
      (withGreenMana
        (addToHand
          (addToHand (addPermanent (emptyHand gTurn1 ⟨1⟩) charismaticConqueror ⟨0⟩ ⟨0⟩) grizzlyBears ⟨1⟩)
          shock ⟨0⟩)
        ⟨1⟩ 2)
      ⟨0⟩ 1
  let bearsB := handCardNamed g0b ⟨1⟩ "Grizzly Bears"
  let gTrigB := passBoth (mustApply (mustApply g0b ⟨1⟩ (.cast bearsB.id)) ⟨1⟩ .pay)
  let bearsBfB := namedPermanent gTrigB "Grizzly Bears"
  let shSp := handCardNamed gTrigB ⟨0⟩ "Shock"
  let gKilledB := passBoth (mustApply (proposeTargeted (mustApply gTrigB ⟨1⟩ .pass) ⟨0⟩ shSp.id (.permanent bearsBfB.id)) ⟨0⟩ .pay)
  let gDoneB := passBoth gKilledB
  let vampsB := (gDoneB.permanentsOf ⟨0⟩).filter (fun o => gDoneB.name o == "Vampire")
  let caseBOk := gDoneB.pending == .none && gDoneB.stack.isEmpty &&
    !hasPermanentLcc gDoneB ⟨1⟩ "Grizzly Bears" &&
    vampsB.size == 1 && gDoneB.hasSimpleKeyword vampsB[0]! .lifelink
  caseAOk && caseBOk

/-! ### Runic Armasaur: triggers only on battlefield creature/land non-mana abilities, not hand/graveyard/mana (ruling 12450) -/

#guard
  let g0 :=
    readyBfLcc
      (addToGraveyard
        (addToHand
          (addPermanent
            (addPermanent
              (addPermanent
                (addPermanent (lccMain.addMana ⟨1⟩ .colorless 4) runicArmasaur ⟨0⟩ ⟨0⟩)
                testPingerLcc ⟨1⟩ ⟨1⟩)
              forest ⟨1⟩ ⟨1⟩)
            grizzlyBears ⟨0⟩ ⟨0⟩)
          testCyclingCreatureLcc ⟨1⟩)
        testGyDrawCreatureLcc ⟨1⟩)
  let gP1 := mustApply g0 ⟨0⟩ .pass
  -- 1. Cycling a creature card from hand does NOT trigger Runic Armasaur!
  let cycCard := handCardNamed gP1 ⟨1⟩ "Cycling Beast LCC"
  let gCyc := mustApply (mustApply gP1 ⟨1⟩ (.activate cycCard.id 0)) ⟨1⟩ .pay
  let cycNoTrig := gCyc.stack.size == 1 -- only the cycling ability itself on stack
  let gAfterCyc := Idle.settle gCyc 40
  -- 2. Activating a creature card's ability from the graveyard does NOT trigger Runic Armasaur!
  let gP1b := mustApply gAfterCyc ⟨0⟩ .pass
  let gyCard := namedGraveyardCard gP1b ⟨1⟩ "Grave Scribe LCC"
  let gGyAct := mustApply (mustApply gP1b ⟨1⟩ (.activate gyCard.id 0)) ⟨1⟩ .pay
  let gyNoTrig := gGyAct.stack.size == 1 -- only Grave Scribe's ability on stack
  let gAfterGy := Idle.settle gGyAct 40
  -- 3. Activating a land's mana ability does NOT trigger Runic Armasaur!
  let gP1c := mustApply gAfterGy ⟨0⟩ .pass
  let forP1 := namedPermanent gP1c "Forest"
  let gManaAct := mustApply gP1c ⟨1⟩ (.activateManaAbility forP1.id 0 #[.colored .green] #[])
  let manaNoTrig := gManaAct.stack.isEmpty
  -- 4. Activating a battlefield creature's non-mana ability DOES trigger Runic Armasaur!
  let pinger := namedPermanent gManaAct "Spark Mage LCC"
  let bears := namedPermanent gManaAct "Grizzly Bears"
  let handBefore := (gManaAct.player ⟨0⟩).hand.size
  let gBfAct := mustApply (mustApply gManaAct ⟨1⟩ (.activate pinger.id 0)) ⟨1⟩ (.target (.permanent bears.id))
  let bfTrig := gBfAct.stack.size == 2 -- pinger ability + Runic Armasaur trigger
  let gPrompt := passBoth gBfAct
  let gDone := Idle.settle (mustApply gPrompt ⟨0⟩ .accept) 40
  cycNoTrig && gyNoTrig && manaNoTrig && bfTrig &&
    (gDone.player ⟨0⟩).hand.size == handBefore + 1

/-! ### Wayta + Seafloor Oracle: unrelated damage packet in same combat event does not double Oracle -/

#guard
  -- Attack with two Merfolk while controlling Wayta and Seafloor Oracle.
  -- One Merfolk is blocked by Grizzly Bears (taking 2 damage) while the other hits P1 unblocked.
  -- Seafloor Oracle triggers ONLY ONCE (draws 1 card), not twice!
  let g0 :=
    readyBfLcc
      (addToLibraryTop
        (addToLibraryTop
          (addPermanent
            (addPermanent
              (addPermanent
                (addPermanent
                  (addPermanent lccMain waytaTrainerProdigy ⟨0⟩ ⟨0⟩)
                  seafloorOracle ⟨0⟩ ⟨0⟩)
                merfolkMistbinder ⟨0⟩ ⟨0⟩)
              kiorasFollower ⟨0⟩ ⟨0⟩)
            grizzlyBears ⟨1⟩ ⟨1⟩)
          forest ⟨0⟩)
        island ⟨0⟩)
  let gDecl := skipToPending g0 .declareAttackers 40
  let mist := namedPermanent gDecl "Merfolk Mistbinder"
  let follower := namedPermanent gDecl "Kiora's Follower"
  let handBefore := (gDecl.player ⟨0⟩).hand.size
  let gBlk := skipToPending (mustApply gDecl ⟨0⟩ (.declareAttackers #[mist.id, follower.id])) .declareBlockers 40
  let bears := namedPermanent gBlk "Grizzly Bears"
  -- Block Kiora's Follower (takes 2 damage from Bears) while Merfolk Mistbinder hits P1 unblocked!
  let gPost := skipTo (mustApply gBlk ⟨1⟩ (.declareBlockers #[(bears.id, follower.id)])) .postcombatMain 80
  (gPost.player ⟨0⟩).hand.size == handBefore + 1

/-! ### Wayta {2} discount for targeting two creatures you control: priority action & Agent with only {G} -/

#guard
  let g0 :=
    readyBfLcc
      (withGreenMana
        (addPermanent
          (addPermanent
            (addPermanent (emptyHand lccMain ⟨0⟩) waytaTrainerProdigy ⟨0⟩ ⟨0⟩)
            grizzlyBears ⟨0⟩ ⟨0⟩)
          hillGiant ⟨1⟩ ⟨1⟩)
        ⟨0⟩ 1)
  let hasAction := g0.hasGameStatePriorityAction ⟨0⟩
  let rec stepWayta (g : Game) : Nat → Game
    | 0 => g
    | n + 1 =>
      match g.actor with
      | some ⟨0⟩ =>
        match Agent.choose g ⟨0⟩ with
        | some .pass => g
        | some a =>
          match g.apply ⟨0⟩ a with
          | .ok g' => stepWayta g' n
          | .error _ => g
        | none => g
      | _ => g
  let gAfter := Idle.settle (stepWayta g0 16) 40
  let wayta := namedPermanent gAfter "Wayta, Trainer Prodigy"
  let bears := namedPermanent gAfter "Grizzly Bears"
  let giant := namedPermanent gAfter "Hill Giant"
  hasAction &&
    wayta.status.tapped &&
    wayta.status.damage == 2 &&
    bears.status.damage == 1 &&
    giant.status.damage == 0

/-! ### Apex Observatory: LKI chosenCardType if destroyed in response; optional free alt cost & X = 0 only on free -/

#guard
  -- Build a board with Apex Observatory (chosenCardType = .creature), Disenchant for P1,
  -- and Walking Ballista + Craw Wurm for P0.
  let apexCard :=
    match eyeOfOjerTaq.otherFace with
    | some f => { f with otherFace := some { eyeOfOjerTaq with otherFace := none } }
    | none => eyeOfOjerTaq
  let gBase :=
    addPermanent
      (addToHand
        (addToHand
          (addToHand (emptyHand lccMain ⟨0⟩) walkingBallista ⟨0⟩)
          crawWurm ⟨0⟩)
        disenchant ⟨1⟩)
      apexCard ⟨0⟩ ⟨0⟩
  let obsRaw := namedPermanent gBase "Apex Observatory"
  let gBase :=
    { gBase with
      objects := gBase.objects.map fun (o : GameObject) =>
        if o.id == obsRaw.id then
          { o with status := { o.status with transformed := true, chosenCardType := some .creature } }
        else o }
  let gBase := withWhiteMana (gBase.addMana ⟨1⟩ .colorless 1) ⟨1⟩ 1
  -- Case 1: Activate Apex Observatory, P1 destroys it with Disenchant in response -> LKI still grants free next creature!
  let gAct := mustApply gBase ⟨0⟩ (.activate obsRaw.id 0)
  let gP1 := mustApply gAct ⟨0⟩ .pass
  let dis := handCardNamed gP1 ⟨1⟩ "Disenchant"
  let gResolved := Idle.settle
    (mustApply (proposeTargeted gP1 ⟨1⟩ dis.id (.permanent obsRaw.id)) ⟨1⟩ .pay) 40
  let obsGone := !hasPermanentLcc gResolved ⟨0⟩ "Apex Observatory"
  let wurm1 := handCardNamed gResolved ⟨0⟩ "Craw Wurm"
  let gWurmPrompt := mustApply gResolved ⟨0⟩ (.cast wurm1.id)
  let lkiFreeOffered := gWurmPrompt.pending == .chooseAlternativeCast ⟨0⟩ .costSpec
  let gWurmFree := Idle.settle (mustApply gWurmPrompt ⟨0⟩ (.announceAlternativeCast true)) 40
  let lkiFreeWorked := obsGone && lkiFreeOffered && hasPermanentLcc gWurmFree ⟨0⟩ "Craw Wurm"
  -- Case 2a: Walking Ballista cast using the free alternative -> X forced to 0 (no .chooseX prompt), dies as 0/0!
  let gFree0 := Idle.settle (mustApply gBase ⟨0⟩ (.activate obsRaw.id 0)) 40
  let ballA := handCardNamed gFree0 ⟨0⟩ "Walking Ballista"
  let gBallAPrompt := mustApply gFree0 ⟨0⟩ (.cast ballA.id)
  let ballAFreeFirst := gBallAPrompt.pending == .chooseAlternativeCast ⟨0⟩ .costSpec
  let gBallACast := mustApply gBallAPrompt ⟨0⟩ (.announceAlternativeCast true)
  let ballANoChooseX := gBallACast.pending != .chooseX ⟨0⟩
  let gBallADone := Idle.settle gBallACast 40
  let ballADiedZero := !hasPermanentLcc gBallADone ⟨0⟩ "Walking Ballista"
  -- Case 2b: Walking Ballista declining the free alternative -> chooses X = 3, pays {6}, enters with 3 +1/+1 counters,
  -- AND the next creature spell (Craw Wurm) gets NO free-cast alternative because the effect was consumed!
  let gFree6 := gFree0.addMana ⟨0⟩ .colorless 6
  let ballB := handCardNamed gFree6 ⟨0⟩ "Walking Ballista"
  let gBallBPrompt := mustApply gFree6 ⟨0⟩ (.cast ballB.id)
  let gBallBX := mustApply gBallBPrompt ⟨0⟩ (.announceAlternativeCast false)
  let ballBChooseX := gBallBX.pending == .chooseX ⟨0⟩
  let gBallBPaid := Idle.settle (mustApply (mustApply gBallBX ⟨0⟩ (.chooseX 3)) ⟨0⟩ .pay) 40
  let ballBOnBf := hasPermanentLcc gBallBPaid ⟨0⟩ "Walking Ballista"
  let ballBCounters := if ballBOnBf then (namedPermanent gBallBPaid "Walking Ballista").status.counterCount .plusOnePlusOne else 0
  let wurm2 := handCardNamed gBallBPaid ⟨0⟩ "Craw Wurm"
  let consumedOnNormalPay :=
    match gBallBPaid.apply ⟨0⟩ (.cast wurm2.id) with
    | .ok gTry => gTry.pending != .chooseAlternativeCast ⟨0⟩ .costSpec
    | .error _ => true
  lkiFreeWorked && ballAFreeFirst && ballANoChooseX && ballADiedZero &&
    ballBChooseX && ballBOnBf && ballBCounters == 3 && consumedOnNormalPay

/-! ### Hakbal of the Surging Soul: controller chooses explore order; Topography Tracker repeats stay together (ruling 12416) -/

#guard
  -- Case A: Control Hakbal + Merfolk Mistbinder; library top = Forest, underneath = Shock.
  -- Controller chooses which Merfolk explores first, determining which one receives the +1/+1 counter!
  let clearLib (g : Game) (p : PlayerId) : Game :=
    { g with players := g.players.map fun pl => if pl.id == p then { pl with library := #[] } else pl }
  let gBase :=
    addToLibraryTop
      (addToLibraryTop
        (addPermanent
          (addPermanent (clearLib lccMain ⟨0⟩) hakbalOfTheSurgingSoul ⟨0⟩ ⟨0⟩)
          merfolkMistbinder ⟨0⟩ ⟨0⟩)
        shock ⟨0⟩)
      forest ⟨0⟩
  let gTrig := skipTo gBase .beginningOfCombat 40
  let gChoice := passBoth gTrig
  let hak := namedPermanent gChoice "Hakbal of the Surging Soul"
  let mist := namedPermanent gChoice "Merfolk Mistbinder"
  let promptedOrder := match gChoice.pending with
    | .resolutionChoice ⟨0⟩ (.chooseObjects spec) =>
      spec.candidates.contains hak.id && spec.candidates.contains mist.id
    | _ => false
  -- Subcase 1: Choose Hakbal first -> Hakbal reveals Forest (no counter), Mistbinder reveals Shock (+1/+1 counter)!
  let gSub1Gy := mustApply gChoice ⟨0⟩ (.choosePermanents #[hak.id])
  let gSub1Done := Idle.settle (mustApply gSub1Gy ⟨0⟩ .decline) 40
  let sub1Ok :=
    (gSub1Done.object! hak.id).status.counterCount .plusOnePlusOne == 0 &&
    (gSub1Done.object! mist.id).status.counterCount .plusOnePlusOne == 1
  -- Subcase 2: Choose Mistbinder first -> Mistbinder reveals Forest (no counter), Hakbal reveals Shock (+1/+1 counter)!
  let gSub2Gy := mustApply gChoice ⟨0⟩ (.choosePermanents #[mist.id])
  let gSub2Done := Idle.settle (mustApply gSub2Gy ⟨0⟩ .decline) 40
  let sub2Ok :=
    (gSub2Done.object! mist.id).status.counterCount .plusOnePlusOne == 0 &&
    (gSub2Done.object! hak.id).status.counterCount .plusOnePlusOne == 1
  -- Case B: With Topography Tracker (also a Merfolk), choosing Mistbinder runs BOTH of Mistbinder's
  -- explores consecutively (Forest to hand, then Shock -> +1/+1 counter on Mistbinder) BEFORE prompting for Hakbal/Tracker!
  let gBaseT :=
    addToLibraryTop
      (addToLibraryTop
        (addPermanent
          (addPermanent
            (addPermanent (clearLib lccMain ⟨0⟩) hakbalOfTheSurgingSoul ⟨0⟩ ⟨0⟩)
            merfolkMistbinder ⟨0⟩ ⟨0⟩)
          topographyTracker ⟨0⟩ ⟨0⟩)
        shock ⟨0⟩)
      forest ⟨0⟩
  let gChoiceT := passBoth (skipTo gBaseT .beginningOfCombat 40)
  let mistT := namedPermanent gChoiceT "Merfolk Mistbinder"
  let hakT := namedPermanent gChoiceT "Hakbal of the Surging Soul"
  let gMistGy := mustApply gChoiceT ⟨0⟩ (.choosePermanents #[mistT.id])
  let mistGotCounterBeforeNextPrompt :=
    (gMistGy.object! mistT.id).status.counterCount .plusOnePlusOne == 1 &&
    (gMistGy.object! hakT.id).status.counterCount .plusOnePlusOne == 0
  let gNextChoice := mustApply gMistGy ⟨0⟩ .accept -- put Shock in graveyard -> now prompts for Hakbal vs Tracker!
  let promptedRemaining := match gNextChoice.pending with
    | .resolutionChoice ⟨0⟩ (.chooseObjects spec) =>
      spec.candidates.size == 2 && spec.candidates.contains hakT.id && !spec.candidates.contains mistT.id
    | _ => false
  promptedOrder && sub1Ok && sub2Ok && mistGotCounterBeforeNextPrompt && promptedRemaining

/-! ### Topography Tracker: 11 copies with empty library gives 2,048 +1/+1 counters (no 1,024 silent cap) -/

#guard
  let clearLib (g : Game) (p : PlayerId) : Game :=
    { g with players := g.players.map fun pl => if pl.id == p then { pl with library := #[] } else pl }
  let gTrackers := (List.range 11).foldl (fun g _ => addPermanent g topographyTracker ⟨0⟩ ⟨0⟩)
    (addPermanent (clearLib lccMain ⟨0⟩) grizzlyBears ⟨0⟩ ⟨0⟩)
  let bears := namedPermanent gTrackers "Grizzly Bears"
  let testExploreSpell : CardDef :=
    fromOracle [
      "Survey Step LCC",
      "{G}",
      "Sorcery",
      "Target creature you control explores."
    ]
  let g0 := withGreenMana (addToHand gTrackers testExploreSpell ⟨0⟩) ⟨0⟩ 1
  let sp := handCardNamed g0 ⟨0⟩ "Survey Step LCC"
  let gDone := Idle.settle (mustApply (proposeTargeted g0 ⟨0⟩ sp.id (.permanent bears.id)) ⟨0⟩ .pay) 40
  (gDone.object! bears.id).status.counterCount .plusOnePlusOne == 2048

/-! ### Apex Observatory: multiple static alternative costs (unpayable self-alt doesn't hide free cast; both payable offers choice) -/

#guard
  let apexCard :=
    match eyeOfOjerTaq.otherFace with
    | some f => { f with otherFace := some { eyeOfOjerTaq with otherFace := none } }
    | none => eyeOfOjerTaq
  let mkObsInstant (g : Game) : Game :=
    let g1 := addPermanent g apexCard ⟨0⟩ ⟨0⟩
    let obs := namedPermanent g1 "Apex Observatory"
    let g2 :=
      { g1 with
        objects := g1.objects.map fun (o : GameObject) =>
          if o.id == obs.id then
            { o with status := { o.status with transformed := true, chosenCardType := some .instant } }
          else o }
    Idle.settle (mustApply g2 ⟨0⟩ (.activate obs.id 0)) 40
  let rec driveAgent (g : Game) : Nat → Game
    | 0 => g
    | n + 1 =>
      match g.actor with
      | some ⟨0⟩ =>
        match Agent.choose g ⟨0⟩ with
        | some .pass => g
        | some a =>
          match g.apply ⟨0⟩ a with
          | .ok g' => driveAgent g' n
          | .error _ => g
        | none => g
      | _ => g
  -- Subcase A: Flare of Malice (self-alt: sacrifice a nontoken black creature) with NO creatures & 0 mana ->
  -- unpayable self-alt is filtered out and Apex Observatory's {0} free cast is offered & playable!
  let gNoSac :=
    mkObsInstant
      (addPermanent
        (addToHand (emptyHand lccMain ⟨0⟩) flareOfMalice ⟨0⟩)
        grizzlyBears ⟨1⟩ ⟨1⟩)
  let noSacPrio := gNoSac.hasGameStatePriorityAction ⟨0⟩
  let flareA := handCardNamed gNoSac ⟨0⟩ "Flare of Malice"
  let gNoSacPrompt := mustApply gNoSac ⟨0⟩ (.cast flareA.id)
  let noSacOffered := gNoSacPrompt.pending == .chooseAlternativeCast ⟨0⟩ .costSpec
  let gNoSacFree := Idle.settle (mustApply gNoSacPrompt ⟨0⟩ (.announceAlternativeCast true)) 40
  let noSacWorked := noSacPrio && noSacOffered && !hasPermanentLcc gNoSacFree ⟨1⟩ "Grizzly Bears"
  -- Subcase B: With a nontoken black creature (Vampire Nighthawk) and 0 mana -> BOTH alternatives are payable!
  -- Accepting .costSpec offers .staticAltCost with 2 options; player can pick either self-sacrifice or free {0},
  -- and Agent picks {0} (preserving Vampire Nighthawk).
  let gBoth :=
    mkObsInstant
      (addPermanent
        (addPermanent
          (addToHand (emptyHand lccMain ⟨0⟩) flareOfMalice ⟨0⟩)
          vampireNighthawk ⟨0⟩ ⟨0⟩)
        grizzlyBears ⟨1⟩ ⟨1⟩)
  let flareB := handCardNamed gBoth ⟨0⟩ "Flare of Malice"
  let gBothAlt := mustApply (mustApply gBoth ⟨0⟩ (.cast flareB.id)) ⟨0⟩ (.announceAlternativeCast true)
  let bothPrompted :=
    match gBothAlt.pending with
    | .resolutionChoice ⟨0⟩ (.chooseOption (.staticAltCost opts)) =>
      opts.size == 2 && opts.any (·.isSelfAlt) && opts.any (fun o => !o.isSelfAlt && o.cost == CostSpec.ofMana ManaCost.zero)
    | _ => false
  let wraithId := (namedPermanent gBothAlt "Vampire Nighthawk").id
  -- Pick option 0 (self-sacrifice alt): sacrifices Vampire Nighthawk!
  let gPickSac0 := mustApply gBothAlt ⟨0⟩ (.chooseMode 0)
  let gPickSacDone := Idle.settle (mustApply gPickSac0 ⟨0⟩ (.choosePermanents #[wraithId])) 40
  let pickSacWorked := !hasPermanentLcc gPickSacDone ⟨0⟩ "Vampire Nighthawk" && !hasPermanentLcc gPickSacDone ⟨1⟩ "Grizzly Bears"
  -- Pick option 1 (Apex free {0}): keeps Vampire Nighthawk alive!
  let gPickFreeDone := Idle.settle (mustApply gBothAlt ⟨0⟩ (.chooseMode 1)) 40
  let pickFreeWorked := hasPermanentLcc gPickFreeDone ⟨0⟩ "Vampire Nighthawk" && !hasPermanentLcc gPickFreeDone ⟨1⟩ "Grizzly Bears"
  -- Agent chooses the {0} option and preserves Vampire Nighthawk!
  let gAgentBoth := Idle.settle (driveAgent gBoth 16) 40
  let agentBothWorked := hasPermanentLcc gAgentBoth ⟨0⟩ "Vampire Nighthawk" && !hasPermanentLcc gAgentBoth ⟨1⟩ "Grizzly Bears"
  -- Subcase C: Two player rules (nextSpellPayLifeEqualManaValue + Apex nextSpellFree) both collected & selectable!
  let gTwoRules :=
    (mkObsInstant (addToHand (emptyHand lccMain ⟨0⟩) shock ⟨0⟩)).createEffect
      (.playerRule ⟨0⟩ (.nextSpellPayLifeEqualManaValue .anyObject) .untilEndOfTurn)
  let sh := handCardNamed gTwoRules ⟨0⟩ "Shock"
  let gTwoRulesAlt := mustApply (mustApply gTwoRules ⟨0⟩ (.cast sh.id)) ⟨0⟩ (.announceAlternativeCast true)
  let twoRulesPrompted :=
    match gTwoRulesAlt.pending with
    | .resolutionChoice ⟨0⟩ (.chooseOption (.staticAltCost opts)) => opts.size == 2
    | _ => false
  noSacWorked && bothPrompted && pickSacWorked && pickFreeWorked && agentBothWorked && twoRulesPrompted

/-! ### Apex Observatory: zero-mana Adventure (Bonecrusher Giant // Stomp) and Omen Instant in priority & Agent -/

#guard
  let apexCard :=
    match eyeOfOjerTaq.otherFace with
    | some f => { f with otherFace := some { eyeOfOjerTaq with otherFace := none } }
    | none => eyeOfOjerTaq
  let bonecrusherGiantTest : CardDef :=
    fromOracle [
      "Bonecrusher Giant",
      "{2}{R}",
      "Creature — Giant",
      "4/3",
      "Whenever Bonecrusher Giant becomes the target of a spell, Bonecrusher Giant deals 2 damage to that spell's controller.",
      "//ADV//",
      "Stomp",
      "{1}{R}",
      "Instant — Adventure",
      "Damage can't be prevented this turn. Stomp deals 2 damage to any target. (Then exile this card. You may cast the creature later from exile.)"
    ]
  let omenInstantTest : CardDef :=
    fromOracle [
      "Skywise Dragon LCC",
      "{4}{U}",
      "Creature — Dragon",
      "4/4",
      "Flying",
      "//OMEN//",
      "Aether Glimpse",
      "{2}{U}",
      "Instant — Omen",
      "Draw a card. (Then shuffle this card into its owner's library.)"
    ]
  let mkObsInstant (g : Game) : Game :=
    let g1 := addPermanent g apexCard ⟨0⟩ ⟨0⟩
    let obs := namedPermanent g1 "Apex Observatory"
    let g2 :=
      { g1 with
        objects := g1.objects.map fun (o : GameObject) =>
          if o.id == obs.id then
            { o with status := { o.status with transformed := true, chosenCardType := some .instant } }
          else o }
    Idle.settle (mustApply g2 ⟨0⟩ (.activate obs.id 0)) 40
  let rec driveAgent (g : Game) : Nat → Game
    | 0 => g
    | n + 1 =>
      match g.actor with
      | some ⟨0⟩ =>
        match Agent.choose g ⟨0⟩ with
        | some .pass => g
        | some a =>
          match g.apply ⟨0⟩ a with
          | .ok g' => driveAgent g' n
          | .error _ => g
        | none => g
      | _ => g
  -- Subcase A: Only Bonecrusher Giant in hand, 0 mana, NO opponent creatures -> Stomp hits P1 for 2!
  let gAdvPlayer := mkObsInstant (addToHand (emptyHand lccMain ⟨0⟩) bonecrusherGiantTest ⟨0⟩)
  let advPlayerPrio := gAdvPlayer.hasGameStatePriorityAction ⟨0⟩
  let advPlayerDone := Idle.settle (driveAgent gAdvPlayer 16) 40
  let advPlayerOk :=
    advPlayerPrio &&
    (advPlayerDone.player ⟨1⟩).life == (gAdvPlayer.player ⟨1⟩).life - 2 &&
    (advPlayerDone.zoneObjects .exile).any (fun o => advPlayerDone.name o == "Bonecrusher Giant")
  -- Subcase B: Only Bonecrusher Giant in hand, 0 mana, opponent controls Grizzly Bears -> Stomp kills Bears!
  let gAdvCrea :=
    mkObsInstant
      (addPermanent
        (addToHand (emptyHand lccMain ⟨0⟩) bonecrusherGiantTest ⟨0⟩)
        grizzlyBears ⟨1⟩ ⟨1⟩)
  let advCreaPrio := gAdvCrea.hasGameStatePriorityAction ⟨0⟩
  let advCreaDone := Idle.settle (driveAgent gAdvCrea 16) 40
  let advCreaOk :=
    advCreaPrio &&
    !hasPermanentLcc advCreaDone ⟨1⟩ "Grizzly Bears" &&
    (advCreaDone.zoneObjects .exile).any (fun o => advCreaDone.name o == "Bonecrusher Giant")
  -- Subcase C: Only Omen Instant card in hand, 0 mana -> priority action true & Agent casts Omen for free!
  let gOmen := mkObsInstant (addToHand (addToLibraryTop (emptyHand lccMain ⟨0⟩) forest ⟨0⟩) omenInstantTest ⟨0⟩)
  let omenPrio := gOmen.hasGameStatePriorityAction ⟨0⟩
  let omenDone := Idle.settle (driveAgent gOmen 16) 40
  let omenOk :=
    omenPrio &&
    (omenDone.player ⟨0⟩).hand.any (fun id => (omenDone.findObject? id).any (fun o => omenDone.name o == "Forest"))
  advPlayerOk && advCreaOk && omenOk

end Mtg.Engine.LccRulingTests.Part2
