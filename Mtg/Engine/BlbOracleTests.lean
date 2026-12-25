import Mtg.Engine.Catalog
import Mtg.Engine.Catalog.Bloomburrow
import Mtg.Engine.Catalog.FoundationsCommander
import Mtg.Engine.Game
import Mtg.Engine.Deck
import Mtg.Engine.OracleData
import Mtg.Engine.Tests.Common
import Mtg.Engine.Tests.RulingLookup

/-!
# Bloomburrow (BLB) Oracle rulings table invariants & gameplay checks

Every official Gatherer judge ruling for *Bloomburrow* (BLB) is recorded in
`uniqueOracleRulings` (353 unique comments across 197 ruled cards / 913
card-ruling pairs: 263 new BLB rulings `9235–9497` plus 90 shared with earlier
sets). Full BLB catalog-to-ruling card-name coverage and `modellingError?`
checks run natively in `Mtg/OracleRoundtrip.lean`.

Live `Game` checks in `Part2` exercise official Gatherer BLB rulings across:
- **Offspring** (`9333`, `9334`, `9371`, `9437`, `9440`, `9469`): paid vs. unpaid
  token copy (`1/1` printed values, uncast), countered spell suppression, LKI
  creation when the original leaves before the trigger resolves, and Layer 6
  ability-loss suppression before entering.
- **Expend 4** (`9239`, `9240`, `9325`): cumulative spell-mana tracking across
  spells, once-per-turn firing, entering after 4+ mana already spent, and
  excluding non-spell activated-ability mana.
- **Pawprint `{P}` Seasons** (`9256`, `9382`, `9433`, `9486`): budget up to 5,
  repeated modes, zero-mode casting, printed-order resolution (`Season of
  Gathering`), and resolution-time artifact/enchantment choice.
- **Forage** (`9255`, `9283`, `9393`, `9481`, `9482`, `9496`): optional ETB
  forage (`Bushy Bodyguard` with `Carrot Cake` sacrifice trigger & 3-card
  graveyard exile), reflexive forage trigger (`Curious Forager`), `Feed the
  Cycle` forage-or-`{B}` additional cost, `Camellia, the Seedmiser`, and
  `Osteomancer Adept` graveyard creature cast with finality counter.
- **Gift** (`9330`, `9331`, `9412`): `Jolly Gerbils` drawing on both instant/sorcery
  and permanent gift resolution, `Into the Flood Maw` & `Wildfire Howl` target/effect
  switching when gift is promised.
- **Valiant** (`9307`, `9352`, `9452`, `9455`): first-time-each-turn trigger
  resolving before the targeting spell (`Heartfire Hero`), second targeting ignored,
  opponent targeting not consuming Valiant, and LKI power damage on death.
- **Class / Talent cards** (`9263`, `9264`, `9280`, `9391`, `9472`): `Innkeeper's
  Talent` strict Level 1 → 2 → 3 progression, Level 2 ward `{1}`, and Level 3
  doubling counters on both permanents and players.
- **Eluge, the Shoreless Sea** (`9237`, `9329`, `9370`, `9414`, `9428`): `*/*`
  Island CDA in all zones, persistent Island flood counters after Eluge leaves,
  and `{U}`-first then `{1}` cost reduction on first instant/sorcery each turn.
- **Ygra, Eater of All** (`9260`, `9417`) & **Maha, Its Feathers Night** (`9268`,
  `9377`): Food artifact type layer & death trigger, base toughness 1 layer with
  counters/pumps applied on top.
- **Alania, Divergent Storm** (`9241`, `9242`), **Vren, the Relentless** (`9301`,
  `9459`, `9463`), **Heirloom Epic** (`9470`, `9473`), **Glarb, Calamity's Augur**
  (`9343`), **The Infamous Cruelclaw** (`9346`, `9474`), **Bonecache Overseer**
  (`9267`), **Mockingbird** (`9379`, `9380`, `9468`), **Sunspine Lynx** (`9406`),
  **Beza, the Bounding Spring** (`9480`), and **Rottenmouth Viper** (`9245`).
-/

namespace Mtg.Engine.BlbRulingTests.Part1
open Mtg.Engine

#guard uniqueOracleRulingCount == 13857
#guard uniqueBlbOracleRulingCount == 353
#guard uniqueBlbOracleRulings.all (fun r => (blbRuling r.id).id == r.id)
#guard uniqueBlbOracleRulings.all (fun r => r.sets.any (· == "blb"))
#guard (uniqueBlbOracleRulings.filter (fun r => r.id ≥ 9235)).size == 263

/-! ### Complete verbatim check for all 263 new BLB rulings (9235–9497) -/

#guard (checkRulingComments #[
  (9235, "A creature enchanted with Sugar Coat stops being a creature. Equipment attached "),
  (9236, "A creature you control is equipped if there's an Equipment attached to it. You d"),
  (9237, "A land affected by Eluge's second ability stays an Island until the flood counte"),
  (9238, "A permanent that loses all abilities because of Azure Beastbinder's last ability"),
  (9239, "A permanent with an ability that triggers whenever you \"expend N\" will see mana "),
  (9240, "Abilities that trigger whenever you \"expend N\" only trigger when you reach that "),
  (9241, "Alania's ability and the copy it creates both resolve before the spell that caus"),
  (9242, "Alania's ability can trigger up to three times in a single turn: once when you c"),
  (9243, "Although Persistent Marshstalker's last ability causes it to enter attacking, it"),
  (9244, "Although the token enters attacking, it was never declared as an attacking creat"),
  (9245, "An opponent can always choose not to sacrifice a nonland permanent or discard a "),
  (9246, "Any \"as [this permanent] enters\" or \"[this permanent] enters with\" abilities of "),
  (9247, "Any \"enters\" abilities of the copied creature will trigger when Mockingbird ente"),
  (9248, "Any \"enters\" abilities of the copied permanent will trigger when the token enter"),
  (9249, "Any abilities that trigger during the resolution of Coiling Rebirth will wait to"),
  (9250, "As Persistent Marshstalker returns to the battlefield because of its triggered a"),
  (9251, "Azure Beastbinder's last ability overwrites all previous effects that set the cr"),
  (9252, "Baylen's first ability is a mana ability. It doesn't use the stack and can't be "),
  (9253, "Brambleguard Veteran's ability affects only Raccoons you control at the time it "),
  (9254, "Bria's last ability resolves before the spell that caused it to trigger. It reso"),
  (9255, "Carrot Cake's first ability will trigger whether you sacrifice it to pay the cos"),
  (9256, "Choices made for the first and second modes of Season of Gathering aren't made u"),
  (9257, "Cindering Cutthroat's first ability cares whether an opponent lost life this tur"),
  (9258, "Colossification can be attached to a creature that's already tapped. Its middle "),
  (9259, "Coruscation Mage's last ability resolves before the spell that caused it to trig"),
  (9260, "Creatures that die while you control Ygra are still Food artifacts as they leave"),
  (9261, "Damage remains marked on creatures until the turn ends. If Fecund Greenshell's s"),
  (9262, "Dour Port-Mage's first ability triggers whenever one or more creatures you contr"),
  (9263, "Each Class has five abilities. The three in the major sections of its text box a"),
  (9264, "Each Class starts with only the first of its three class abilities. As the first"),
  (9265, "Each creature with lifelink dealing combat damage causes a separate life-gaining"),
  (9266, "Each creature with lifelink dealing combat damage causes a separate life-gaining"),
  (9267, "Each time a card leaves your graveyard in a turn, it counts as one of three card"),
  (9268, "Effects that modify a creature's power and/or toughness, such as the effect of O"),
  (9269, "Effects that modify the creature's power and/or toughness, such as the effect of"),
  (9270, "Essence Channeler's first ability cares whether you've lost life this turn, not "),
  (9271, "Essence Channeler's last ability doesn't cause you to move counters from Essence"),
  (9272, "Essence Channeler's last ability puts all counters that were on Essence Channele"),
  (9273, "Essence Channeler's second ability triggers just once for each life-gaining even"),
  (9274, "Fecund Greenshell's last ability checks the power and toughness of a creature on"),
  (9275, "Fireglass Mentor's ability cares whether an opponent lost life this turn, not ho"),
  (9276, "Flamecache Gecko's ability cares whether an opponent lost life this turn, not ho"),
  (9277, "Flamecache Gecko's first ability isn't a mana ability. It uses the stack and can"),
  (9278, "Flowerfoot Swordmaster's last ability affects only Mice you control at the time "),
  (9279, "Frilled Sparkshooter's last ability cares whether an opponent lost life this tur"),
  (9280, "Gaining a level is a normal activated ability. It uses the stack and can be resp"),
  (9281, "Gev's second ability cares whether opponents lost life this turn, not how their "),
  (9282, "Gossip's Talent's level 3 class ability triggers once for each creature you cont"),
  (9283, "Heaped Harvest's first ability will trigger if it's sacrificed for any reason, n"),
  (9284, "Helga's last ability is a mana ability. It doesn't use the stack and can't be re"),
  (9285, "Hired Claw's activated ability cares whether an opponent lost life this turn, no"),
  (9286, "Hunter's Talent's level 3 class ability will trigger only once during your end s"),
  (9287, "If Brambleguard Captain's power is negative as its ability resolves, the target "),
  (9288, "If Dour-Port Mage leaves the battlefield at the same time one or more other crea"),
  (9289, "If Driftgloom Coyote leaves the battlefield before its triggered ability resolve"),
  (9290, "If Dryad Arbor (the only card that's both a creature and a land) is in your grav"),
  (9291, "If Essence Channeler has -1/-1 counters on it when it dies, that ability will in"),
  (9292, "If Essence Channeler is dealt lethal damage at the same time that you gain life,"),
  (9293, "If Festival of Embers is destroyed by a spell, Festivals of Embers will be exile"),
  (9294, "If Jackdaw Savior and another creature you control with flying die at the same t"),
  (9295, "If Rottenmouth Viper leaves the battlefield before its triggered ability resolve"),
  (9296, "If Stormsplitter splits… er, leaves the battlefield before its triggered ability"),
  (9297, "If Three Tree Scribe leaves the battlefield without dying at the same time one o"),
  (9298, "If Valley Mightcaller enters at the same time as one or more other Frogs, Rabbit"),
  (9299, "If Valley Questcaller enters at the same time as one or more other Rabbits, Bats"),
  (9300, "If Veteran Guardmouse leaves the battlefield before its ability resolves, you'll"),
  (9301, "If Vren would leave the battlefield at the same time as one or more creatures an"),
  (9302, "If a Season is copied, the effect that creates the copy will usually allow you t"),
  (9303, "If a card in a player's library has {X} in its cost, X is 0 for the purpose of d"),
  (9304, "If a creature you control has a mana ability with {T} in the cost, activating th"),
  (9305, "If a permanent you control is both a Squirrel and a Food, count it only once whe"),
  (9306, "If a spell or ability an opponent controls targets a single creature you control"),
  (9307, "If a spell or ability you control has one or more of its targets changed to a cr"),
  (9308, "If a token is exiled this way, it will cease to exist and won't return to the ba"),
  (9309, "If all of the targets are illegal as Calamitous Tide tries to resolve, it won't "),
  (9310, "If all targets for the chosen modes become illegal before the Season resolves, t"),
  (9311, "If an ability of the equipped creature states that it has flying \"as long as\" a "),
  (9312, "If an effect says to set a player's life total to a number that's higher than th"),
  (9313, "If an instant or sorcery card you cast this way goes to a zone other than exile "),
  (9314, "If another effect modifies how much damage a source would deal, including preven"),
  (9315, "If another effect modifies how much damage your Lizard, Mouse, Otter, or Raccoon"),
  (9316, "If damage dealt by a source you control is being divided or assigned among multi"),
  (9317, "If either creature is an illegal target as Polliwallop resolves, the creature yo"),
  (9318, "If either creature is an illegal target as Rabid Bite tries to resolve, the crea"),
  (9319, "If either target is illegal as the level 1 class ability resolves, no damage wil"),
  (9320, "If either target of the Level 2 class ability is an illegal target as the abilit"),
  (9321, "If enough -1/-1 counters are put on Essence Channeler at the same time to make i"),
  (9322, "If multiple creatures with lifelink you control deal combat damage at the same t"),
  (9323, "If the copied creature is a token, Mockingbird copies the original characteristi"),
  (9324, "If the copied creature is copying something else, then Mockingbird enters as wha"),
  (9325, "If the cost to cast a spell is increased, decreased, or changed because of addit"),
  (9326, "If the creature you control is a legal target but the creature you don't control"),
  (9327, "If the creature you control is an illegal target as Longstalk Brawl tries to res"),
  (9328, "If the equipped creature gains flying after Starforged Sword became attached to "),
  (9329, "If the first instant or sorcery spell you cast in a turn doesn't cost any {U}, i"),
  (9330, "If the gift was promised and the target is illegal as Valley Rally tries to reso"),
  (9331, "If the gift was promised and the target is illegal as Wildfire Howl tries to res"),
  (9332, "If the gift was promised, you choose which creature card to return to the battle"),
  (9333, "If the spell is countered, the offspring ability will not trigger, and no token "),
  (9334, "If the spell resolves but the creature with offspring leaves the battlefield bef"),
  (9335, "If the target creature is an illegal target as Dreamdew Entrancer's last ability"),
  (9336, "If the target creature is an illegal target as Harvestrite Host's ability tries "),
  (9337, "If the target creature is an illegal target as Might of the Meek tries to resolv"),
  (9338, "If the target creature is an illegal target as Savor tries to resolve, it won't "),
  (9339, "If the target creature is an illegal target as Sunshower Druid's ability tries t"),
  (9340, "If the target creature is an illegal target by the time Sonar Strike tries to re"),
  (9341, "If the target creature's power is increased to 4 or greater after Gossip's Talen"),
  (9342, "If the target is illegal as Playful Shove tries to resolve, it won't resolve and"),
  (9343, "If the top card of your library has {X} in its mana cost, you must choose a valu"),
  (9344, "If the top card of your library is a land card, you may choose to put it into yo"),
  (9345, "If you cast a spell \"without paying its mana cost\", you can't choose to cast it "),
  (9346, "If you choose not to cast the exiled card, it remains in exile."),
  (9347, "If you choose to exile a creature with double strike when Gossip's Talent's leve"),
  (9348, "If you control creatures other than Mistbreath Elder as its triggered ability re"),
  (9349, "If you control more than one Bird, the controller of the target spell still only"),
  (9350, "If you controlled at least one token when you declared Seasoned Warrenguard as a"),
  (9351, "If you copy a spell, you control the copy. It will resolve before the original s"),
  (9352, "If you create a copy of a spell on the stack and target a creature you control w"),
  (9353, "If you discard a card while you control Festival of Embers, abilities that funct"),
  (9354, "If you gain an amount of life \"for each\" of something, that life is gained as on"),
  (9355, "If you gain or lose an amount of life \"for each\" of something, that life is gain"),
  (9356, "If you have one or fewer cards in your library, you can't choose to mill two car"),
  (9357, "If you haven't gained life during the turn when your end step begins, Lunar Conv"),
  (9358, "If you haven't gained or lost life during the turn when your end step begins, St"),
  (9359, "If you haven't gained or lost life during the turn when your end step begins, St"),
  (9360, "If you sacrifice a permanent as part of casting a spell or activating an ability"),
  (9361, "If you spend the mana added by Helga's last ability on a creature spell with {X}"),
  (9362, "If your library has two or fewer cards in it when Wick's Patrol's ability resolv"),
  (9363, "In a Two-Headed Giant game, life gained by your teammate won't cause Essence Cha"),
  (9364, "In a Two-Headed Giant game, life gained by your teammate won't cause Wax-Wane Wi"),
  (9365, "In a multiplayer game, each opponent in turn order makes all of their choices, t"),
  (9366, "In a multiplayer game, you consider each opponent. If you have fewer lands than "),
  (9367, "In some unusual cases, you may end up putting the appropriate counters on more t"),
  (9368, "In the case where Gev and one or more other creatures enter at the same time, th"),
  (9369, "In the case where the exiled permanent returns with different creature types tha"),
  (9370, "In the case where the first instant or sorcery spell you cast in a turn does cos"),
  (9371, "In the rare case where the creature doesn't have the offspring ability when it e"),
  (9372, "In the rare case where the original creature is copying something else when the "),
  (9373, "In the unusual case where Stormsplitter becomes a copy of something else while i"),
  (9374, "It doesn't matter what happens to the Bird, Frog, Otter, or Rat that turn after "),
  (9375, "Kindlespark Duo's last ability resolves before the spell that caused it to trigg"),
  (9376, "Lunar Convocation's first ability cares whether you gained life this turn, not h"),
  (9377, "Maha's last ability overwrites all previous effects that set those creatures' ba"),
  (9378, "Many creatures with offspring abilities have other abilities that refer to them "),
  (9379, "Mockingbird copies exactly what was printed on the original creature, except it'"),
  (9380, "Mockingbird's second ability counts all mana spent to cast Mockingbird, not just"),
  (9381, "Muerra's first ability is not a mana ability. It uses the stack and can be respo"),
  (9382, "No matter which combination of modes you choose, you always follow the instructi"),
  (9383, "No player may take any actions while Beza's ability is resolving. For example, y"),
  (9384, "Oakhollow Village's last ability cares about permanents' characteristics at the "),
  (9385, "Once Azure Beastbinder has been blocked, increasing the blocking creature's powe"),
  (9386, "Once Cindering Cutthroat has been blocked by a single creature, activating its l"),
  (9387, "Once Essence Channeler has been blocked by a creature without flying or reach, l"),
  (9388, "Once Nightwhorl Hermit has been blocked, putting enough cards in your graveyard "),
  (9389, "Once Rust-Shield Rampager has been blocked, reducing the power of a blocking cre"),
  (9390, "Once a prowess ability triggers, causing the creature to lose prowess by removin"),
  (9391, "Once a ward ability of a permanent with a counter on it has triggered, causing t"),
  (9392, "Once a ward ability of another Frog has triggered, causing it to lose ward by re"),
  (9393, "Once you announce that you're casting a spell or activating an ability, players "),
  (9394, "Once you've activated Kitsa's last ability, any changes to Kitsa's power won't s"),
  (9395, "Opponents can discard either one nonland card or two cards which may or may not "),
  (9396, "Pawpatch Recruit's last ability resolves before the spell or ability that caused"),
  (9397, "Players can cast spells and activate abilities (such as Kindlespark Duo's own ac"),
  (9398, "Players can't take actions in between the time you put counters on creatures wit"),
  (9399, "Protection prevents damage, so protection will be unable to prevent damage while"),
  (9400, "Ral's first ability resolves before the spell that caused it to trigger. It reso"),
  (9401, "Replacement effects that modify artifacts as they enter will apply after you app"),
  (9402, "Scavenger's Talent's level 2 class ability will trigger when you sacrifice it. I"),
  (9403, "Serra Redeemer's second ability checks the power of a creature only at the momen"),
  (9404, "Similarly, if a permanent you control that is both a Squirrel and a Food enters,"),
  (9405, "Similarly, if you haven't both gained and lost life during the turn when your en"),
  (9406, "Spells and abilities that cause players to gain life still resolve while Sunspin"),
  (9407, "Star Charter's last ability cares whether you gained or lost life this turn, not"),
  (9408, "Starforged Sword can be attached to a creature that didn't have flying to begin "),
  (9409, "Starlit Soothsayer's last ability cares whether you gained or lost life this tur"),
  (9410, "Starseer Mentor's ability cares whether you gained or lost life this turn, not h"),
  (9411, "Sunspine Lynx only stops damage from being prevented by effects that specificall"),
  (9412, "The ability of Jolly Gerbils triggers when the gift is actually given. For perma"),
  (9413, "The ability that defines Burrowguard Mentor's power and toughness functions in a"),
  (9414, "The ability that defines Eluge's power and toughness functions in all zones, not"),
  (9415, "The ability that defines Lumra's power and toughness functions in all zones, not"),
  (9416, "The additional 2 damage is dealt by the same source as the original source of da"),
  (9417, "The affected creatures retain their other types and abilities."),
  (9418, "The beginning of combat step happens every turn, even if there are no creatures "),
  (9419, "The card types that can appear on cards exiled with Keen-Eyed Curator are artifa"),
  (9420, "The card types that can appear on cards you reveal with Portent of Calamity are "),
  (9421, "The choice made for the second mode of Season of Weaving isn't made until the sp"),
  (9422, "The copy created by Kitsa's last ability is created on the stack, so it's not \"c"),
  (9423, "The creature card you return from your graveyard with Scavenger's Talent's level"),
  (9424, "The creature's owner chooses whether to put it on the top or bottom of their lib"),
  (9425, "The delayed triggered ability created by the third mode of Season of the Bold re"),
  (9426, "The effect of Hugs's last ability that allows you to play an additional land is "),
  (9427, "The enchanted permanent still retains its name, mana cost, and mana value. It is"),
  (9428, "The land retains any land types and abilities it already had. An Island has the "),
  (9429, "The level 3 class ability of Stormchaser's Talent resolves before the spell or a"),
  (9430, "The new token created by the second class ability copies the characteristics of "),
  (9431, "The new tokens copy the characteristics of the original token as stated by the e"),
  (9432, "The new tokens don't copy whether the original token is tapped or untapped, whet"),
  (9433, "The pawprint symbol does not represent a cost, mana, counters, or any kind of pe"),
  (9434, "The replacement effect from Agate Assault's first mode will exile the target cre"),
  (9435, "The target creature card must have a lesser mana value than the creature that ca"),
  (9436, "The target of Hearthborn Battler's last ability doesn't have to be the same play"),
  (9437, "The token copies exactly what was printed on the original creature and nothing e"),
  (9438, "The token copy will have Stormsplitter's abilities and will be able to create co"),
  (9439, "The token created by the additional effect of Coiling Rebirth isn't \"cast,\" so a"),
  (9440, "The token created by the offspring ability isn't \"cast\", so abilities that trigg"),
  (9441, "The token doesn't copy whether Stormsplitter is tapped or untapped, whether it h"),
  (9442, "The token from the second mode copies exactly what was printed on the original c"),
  (9443, "The two targets can be the same creature as long as that creature is a token."),
  (9444, "The value of X is calculated only once, as Brambleguard Captain's ability resolv"),
  (9445, "The value of X is calculated only once, as the reflexive ability resolves."),
  (9446, "The value of X is determined as Valley Rotcaller's triggered ability resolves."),
  (9447, "The value of X is determined only as Treeguard Duo's triggered ability resolves,"),
  (9448, "Thought-Stalker Warlock's triggered ability cares whether an opponent lost life "),
  (9449, "Three Tree Scribe's ability triggers whenever a creature you control goes to any"),
  (9450, "To choose a creature type, you must choose an existing creature type, such as Li"),
  (9451, "To double the number of +1/+1 counters on a creature, put a number of +1/+1 coun"),
  (9452, "Use Heartfire Hero's power as it last existed on the battlefield to determine ho"),
  (9453, "Use the power of the exiled creature as it last existed on the battlefield to de"),
  (9454, "Use the power of the sacrificed Snail as it last existed on the battlefield to d"),
  (9455, "Valiant abilities will resolve before the spell or ability that caused them to t"),
  (9456, "Valley Flamecaller's ability doesn't cause it to deal damage; it affects the amo"),
  (9457, "Valley Floodcaller's second ability applies to noncreature cards in any zone, pr"),
  (9458, "Valley Floodcaller's second ability has no effect on abilities that you can acti"),
  (9459, "Vren's last ability counts any creatures your opponents controlled that were exi"),
  (9460, "Wax-Wane Witness's last ability triggers just once for each life-gaining or life"),
  (9461, "When Festival of Embers's last ability resolves, it will be exiled."),
  (9462, "When you're following the instructions from the first mode, first the player who"),
  (9463, "While Vren is on the battlefield, creatures your opponents control are exiled in"),
  (9464, "While resolving Rottenmouth Viper's triggered ability, your opponent chooses a c"),
  (9465, "While resolving Starseer Mentor's last ability, the target opponent chooses a ca"),
  (9466, "While resolving Thornplate Intimidator's last ability, the target opponent choos"),
  (9467, "While you control Festival of Embers, abilities that trigger whenever a creature"),
  (9468, "You can choose not to have Mockingbird enter as a copy of another creature. If y"),
  (9469, "You can pay an offspring cost only once as you cast a spell with offspring. You "),
  (9470, "You can tap any untapped creature you control rather than pay a mana in the acti"),
  (9471, "You can target any creature with Reptilian Recruiter's triggered ability. Whethe"),
  (9472, "You can't activate the first level ability of a Class unless that Class is level"),
  (9473, "You can't tap more creatures than the amount of mana in the cost of Heirloom Epi"),
  (9474, "You cast the exiled card while the ability is resolving and still on the stack. "),
  (9475, "You cast the instant or sorcery while the ability is resolving and still on the "),
  (9476, "You cast the spell while Daring Waverider's ability is resolving and still on th"),
  (9477, "You choose the player, planeswalker, or battle the Rabbit token is attacking. It"),
  (9478, "You choose which spell to cast (if any) as Portent of Calamity resolves. If you "),
  (9479, "You choose {R} or {G} for each Raccoon you control. You aren't limited to only o"),
  (9480, "You compare the number of lands you control with the number of lands each oppone"),
  (9481, "You decide whether to forage or not as Bushy Bodyguard's last ability resolves. "),
  (9482, "You don't choose a target for Curious Forager's ability at the time it triggers."),
  (9483, "You don't choose a target for Wick's Patrol's ability at the time it triggers. R"),
  (9484, "You don't choose a target for Zoraline's last ability at the time it triggers. R"),
  (9485, "You don't choose a target for the last mode when Season of the Bold resolves. In"),
  (9486, "You don't have to choose modes that add up to exactly five pawprints. For exampl"),
  (9487, "You don't have to spend all the mana added by Helga's last ability on the same s"),
  (9488, "You may cast Hazel's Nocturne with no targets just to have each opponent lose 2 "),
  (9489, "You may play the exiled cards even if Hugs is no longer on the battlefield or un"),
  (9490, "You may play the exiled cards even if Muerra is no longer on the battlefield or "),
  (9491, "You may tap any untapped tokens you control to activate Baylen's abilities, incl"),
  (9492, "You may tap any untapped tokens you control, including creature tokens you contr"),
  (9493, "You may target a creature that is already tapped with Dreamdew Entrancer's last "),
  (9494, "You may target a creature that is already tapped with Mind Spiral. If the target"),
  (9495, "You must pay all costs and follow all timing rules for lands played and spells c"),
  (9496, "You must still follow timing restrictions and permissions for creature spells yo"),
  (9497, "You pay all costs and follow all timing rules for cards played with the permissi")
]).isNone

end Mtg.Engine.BlbRulingTests.Part1

namespace Mtg.Engine.BlbRulingTests.Part2
open Mtg.Engine
open Mtg.Engine.Catalog
open Mtg.Engine.FraCardTests
open Mtg.Engine.Tests

private def blbMain : Game :=
  emptyHand (emptyHand (skipTo started .precombatMain 40) ⟨0⟩) ⟨1⟩

private def readyBfBlb (g : Game) : Game :=
  { g with objects := g.objects.map fun o =>
    if o.isOnBattlefield then { o with status := { o.status with summoningSick := false } } else o }

private def isErrBlb {α β : Type} : Except α β → Bool
  | .error _ => true
  | .ok _ => false

private def clearLibBlb (g : Game) (p : PlayerId) : Game :=
  let objs := g.objects.filter (fun o => o.zone != Zone.library p)
  { g with
    objects := objs
    stateIndex := g.stateIndex.rebuildObjects objs
    players := g.players.map fun pl => if pl.id == p then { pl with library := #[] } else pl }

private def hasPermanentBlb (g : Game) (p : PlayerId) (nm : String) : Bool :=
  (g.permanentsOf p).any (fun o => g.name o == nm)

private def enterPermBlb (g : Game) (card : CardDef) (p : PlayerId) : Game :=
  let (g, obj) := g.allocObject card p (.outside p) none
  let (g, newId) := g.putOntoBattlefield obj.id p (summoningSick := false)
  (g.afterPermanentEnters (g.object! newId)).receivePriority p

private def testCounterspellBlb : CardDef :=
  fromOracle [
    "Counterspell BLB Test",
    "{U}{U}",
    "Instant",
    "Counter target spell."
  ]

private def testDestroyBlb : CardDef :=
  fromOracle [
    "Destroy BLB Test",
    "{B}",
    "Instant",
    "Destroy target creature."
  ]

private def testPoisonSorceryBlb : CardDef :=
  fromOracle [
    "Poison BLB Test",
    "{B}",
    "Sorcery",
    "Target opponent gets a poison counter."
  ]

private def testXSpellBlb : CardDef :=
  fromOracle [
    "X Draw BLB Test",
    "{X}{U}",
    "Sorcery",
    "Draw X cards."
  ]

private def testBlueDrawBlb : CardDef :=
  fromOracle [
    "Blue Draw BLB Test",
    "{1}{U}",
    "Instant",
    "Draw a card."
  ]

private def testRedBurnBlb : CardDef :=
  fromOracle [
    "Red Burn BLB Test",
    "{2}{R}",
    "Instant",
    "Red Burn BLB Test deals 2 damage to any target."
  ]

private def testDressDownBlb : CardDef :=
  fromOracle [
    "Dress Down BLB Test",
    "{1}{U}",
    "Enchantment",
    "Creatures lose all abilities."
  ]

private def testCastWatcherBlb : CardDef :=
  fromOracle [
    "Cast Watcher BLB Test",
    "{W}",
    "Enchantment",
    "Whenever you cast a creature spell, you gain 3 life."
  ]

private def testBearArtifactBlb : CardDef :=
  fromOracle [
    "Test Artifact BLB",
    "{2}",
    "Artifact"
  ]

private def testEnchBlb : CardDef :=
  fromOracle [
    "Test Enchantment BLB",
    "{2}{W}",
    "Enchantment"
  ]

private def testDrawBlockBlb : CardDef :=
  fromOracle [
    "Draw Block BLB Test",
    "{W}",
    "Enchantment",
    "Your opponents can't draw cards."
  ]

/-! ### Offspring (9333, 9334, 9371, 9437, 9440, 9469) -/

#guard
  -- 9437, 9440: Casting Flowerfoot Swordmaster ({W}) paying Offspring {2} creates a 1/1 token
  -- copy (while original is 1/2), and the token copy is NOT cast (cast watcher triggers only once!).
  let g0 := addPermanent (addToHand blbMain flowerfootSwordmaster ⟨0⟩) testCastWatcherBlb ⟨0⟩ ⟨0⟩
  let g0 := withWhiteMana (g0.addMana ⟨0⟩ .colorless 2) ⟨0⟩ 1
  let life0 := (g0.player ⟨0⟩).life
  let sw := handCardNamed g0 ⟨0⟩ "Flowerfoot Swordmaster"
  let g1 := mustApply g0 ⟨0⟩ (.cast sw.id)
  -- Offspring prompt is OptionChoiceKind.offspring (mode 0 = yes, mode 1 / decline = no)
  let g2 := mustApply g1 ⟨0⟩ (.chooseMode 0)
  let g3 := Idle.settle (mustApply g2 ⟨0⟩ .pay) 40
  let mice := (g3.permanentsOf ⟨0⟩).filter fun o => g3.name o == "Flowerfoot Swordmaster"
  let origOk := mice.any fun o => !o.printed.isToken && g3.power o == 1 && g3.toughness o == 2
  let tokOk := mice.any fun o => o.printed.isToken && g3.power o == 1 && g3.toughness o == 1
  mice.size == 2 && origOk && tokOk && (g3.player ⟨0⟩).life == life0 + 3

#guard
  -- Unpaid Offspring creates no token copy.
  let g0 := withWhiteMana (addToHand blbMain flowerfootSwordmaster ⟨0⟩) ⟨0⟩ 3
  let sw := handCardNamed g0 ⟨0⟩ "Flowerfoot Swordmaster"
  let g1 := mustApply g0 ⟨0⟩ (.cast sw.id)
  let g2 := mustApply g1 ⟨0⟩ .decline
  let g3 := Idle.settle (mustApply g2 ⟨0⟩ .pay) 40
  let mice := (g3.permanentsOf ⟨0⟩).filter fun o => g3.name o == "Flowerfoot Swordmaster"
  mice.size == 1 && !mice[0]!.printed.isToken

#guard
  -- 9333: If a spell with Offspring paid is countered, Offspring does NOT trigger (0 tokens).
  let g0 := addToHand (addToHand blbMain flowerfootSwordmaster ⟨0⟩) testCounterspellBlb ⟨1⟩
  let g0 := withWhiteMana (g0.addMana ⟨0⟩ .colorless 2) ⟨0⟩ 1
  let g0 := withBlueMana g0 ⟨1⟩ 2
  let sw := handCardNamed g0 ⟨0⟩ "Flowerfoot Swordmaster"
  let cs := handCardNamed g0 ⟨1⟩ "Counterspell BLB Test"
  let g1 := mustApply (mustApply (mustApply g0 ⟨0⟩ (.cast sw.id)) ⟨0⟩ (.chooseMode 0)) ⟨0⟩ .pay
  let stackSw := g1.stack[0]!.objectId
  let g2 := mustApply g1 ⟨0⟩ .pass
  let g3 := mustApply (mustApply (mustApply g2 ⟨1⟩ (.cast cs.id)) ⟨1⟩ (.target (.card stackSw))) ⟨1⟩ .pay
  let g4 := Idle.settle g3 40
  let mice := (g4.permanentsOf ⟨0⟩).filter fun o => g4.name o == "Flowerfoot Swordmaster"
  mice.isEmpty

#guard
  -- 9334: If the creature leaves the battlefield before its Offspring ETB trigger resolves,
  -- LKI still creates the 1/1 token copy!
  let g0 := addToHand (addToHand blbMain flowerfootSwordmaster ⟨0⟩) testDestroyBlb ⟨1⟩
  let g0 := withWhiteMana (g0.addMana ⟨0⟩ .colorless 2) ⟨0⟩ 1
  let g0 := withBlackMana g0 ⟨1⟩ 1
  let sw := handCardNamed g0 ⟨0⟩ "Flowerfoot Swordmaster"
  let dest := handCardNamed g0 ⟨1⟩ "Destroy BLB Test"
  let g1 := mustApply (mustApply (mustApply g0 ⟨0⟩ (.cast sw.id)) ⟨0⟩ (.chooseMode 0)) ⟨0⟩ .pay
  -- Resolve the creature spell (putting Offspring ETB trigger on stack)
  let g2 := passBoth g1
  let swBf := namedPermanent g2 "Flowerfoot Swordmaster"
  -- Pass priority to opponent so opponent destroys Swordmaster while Offspring trigger is on stack
  let g3 := mustApply g2 ⟨0⟩ .pass
  let g4 := mustApply (mustApply (mustApply g3 ⟨1⟩ (.cast dest.id)) ⟨1⟩ (.target (.permanent swBf.id))) ⟨1⟩ .pay
  let g5 := Idle.settle g4 40
  let mice := (g5.permanentsOf ⟨0⟩).filter fun o => g5.name o == "Flowerfoot Swordmaster"
  mice.size == 1 && mice[0]!.printed.isToken && g5.power mice[0]! == 1 && g5.toughness mice[0]! == 1

#guard
  -- 9371: If the creature loses Offspring before entering (Dress Down on board),
  -- Offspring does NOT trigger even though its Offspring cost was paid.
  let g0 := addPermanent (addToHand blbMain flowerfootSwordmaster ⟨0⟩) testDressDownBlb ⟨1⟩ ⟨1⟩
  let g0 := withWhiteMana (g0.addMana ⟨0⟩ .colorless 2) ⟨0⟩ 1
  let sw := handCardNamed g0 ⟨0⟩ "Flowerfoot Swordmaster"
  let g1 := Idle.settle (mustApply (mustApply (mustApply g0 ⟨0⟩ (.cast sw.id)) ⟨0⟩ (.chooseMode 0)) ⟨0⟩ .pay) 40
  let mice := (g1.permanentsOf ⟨0⟩).filter fun o => g1.name o == "Flowerfoot Swordmaster"
  mice.size == 1 && !mice[0]!.printed.isToken

#guard
  -- CR 702.175b: Each Offspring instance is paid separately and triggers only from its own payment.
  -- A creature with both `Offspring {1}` and `Offspring {2}` where `{1}` is paid and `{2}` is unpaid:
  -- if `Offspring {1}` is removed before entry while unpaid `Offspring {2}` remains, 0 tokens are created;
  -- if BOTH are paid and `Offspring {1}` is removed, only `Offspring {2}` triggers (1 token);
  -- if BOTH are paid and neither is removed, both trigger (2 tokens).
  let dualOff : CardDef :=
    { flowerfootSwordmaster with
      name := "Dual Offspring BLB Test"
      keywords := #[
        .offspring (CostSpec.ofMana (ManaCost.ofGeneric 1)),
        .offspring (CostSpec.ofMana (ManaCost.ofGeneric 2))] }
  let stripOff1 : ContinuousEffectSpec :=
    .layered (.creaturesControlledBy ⟨0⟩)
      (.abilities {} (.loseKeywords #[.offspring (CostSpec.ofMana (ManaCost.ofGeneric 1))]))
      .indefinite
  -- (a) Pay {1}, decline {2}, with `Offspring {1}` removed -> 0 tokens (unpaid {2} must NOT trigger!)
  let gA0 := (addToHand blbMain dualOff ⟨0⟩).createEffect stripOff1
  let gA0 := withWhiteMana (gA0.addMana ⟨0⟩ .colorless 4) ⟨0⟩ 1
  let cA := handCardNamed gA0 ⟨0⟩ "Dual Offspring BLB Test"
  let gA1 := mustApply (mustApply (mustApply gA0 ⟨0⟩ (.cast cA.id)) ⟨0⟩ (.chooseMode 0)) ⟨0⟩ .decline
  let gA2 := Idle.settle (mustApply gA1 ⟨0⟩ .pay) 40
  let aToks := ((gA2.permanentsOf ⟨0⟩).filter fun o => gA2.name o == "Dual Offspring BLB Test" && o.printed.isToken).size
  -- (b) Pay BOTH {1} and {2}, with `Offspring {1}` removed -> 1 token (only surviving paid {2} triggers!)
  let gB1 := mustApply (mustApply (mustApply gA0 ⟨0⟩ (.cast cA.id)) ⟨0⟩ (.chooseMode 0)) ⟨0⟩ (.chooseMode 0)
  let gB2 := Idle.settle (mustApply gB1 ⟨0⟩ .pay) 40
  let bToks := ((gB2.permanentsOf ⟨0⟩).filter fun o => gB2.name o == "Dual Offspring BLB Test" && o.printed.isToken).size
  -- (c) Pay BOTH {1} and {2}, no removal -> 2 tokens!
  let gC0 := withWhiteMana ((addToHand blbMain dualOff ⟨0⟩).addMana ⟨0⟩ .colorless 4) ⟨0⟩ 1
  let cC := handCardNamed gC0 ⟨0⟩ "Dual Offspring BLB Test"
  let gC1 := mustApply (mustApply (mustApply gC0 ⟨0⟩ (.cast cC.id)) ⟨0⟩ (.chooseMode 0)) ⟨0⟩ (.chooseMode 0)
  let gC2 := Idle.settle (mustApply gC1 ⟨0⟩ .pay) 40
  let cToks := ((gC2.permanentsOf ⟨0⟩).filter fun o => gC2.name o == "Dual Offspring BLB Test" && o.printed.isToken).size
  -- (d) Pre-announcement removal shifts surviving `Offspring {2}` to prompt index 0:
  --     paying that offered `Offspring {2}` still matches `Offspring {2}` on entry (1 token)!
  let stackStripOff1Card : CardDef :=
    { name := "Stack Strip Offspring 1 Test"
      types := #[.enchantment]
      staticAbilities := #[.continuous none
        { zones := { zones := #[.stack, .battlefield], owner := .any }, pred := .hasType .creature }
        (.loseKeywords #[.offspring (CostSpec.ofMana (ManaCost.ofGeneric 1))])] }
  let gD0 := addPermanent (addToHand blbMain dualOff ⟨0⟩) stackStripOff1Card ⟨0⟩ ⟨0⟩
  let gD0 := withWhiteMana (gD0.addMana ⟨0⟩ .colorless 4) ⟨0⟩ 1
  let cD := handCardNamed gD0 ⟨0⟩ "Dual Offspring BLB Test"
  let gD1 := mustApply (mustApply gD0 ⟨0⟩ (.cast cD.id)) ⟨0⟩ (.chooseMode 0)
  let gD2 := Idle.settle (mustApply gD1 ⟨0⟩ .pay) 40
  let dToks := ((gD2.permanentsOf ⟨0⟩).filter fun o => gD2.name o == "Dual Offspring BLB Test" && o.printed.isToken).size
  -- (e) Static spell-keyword grant `Offspring {2}` (like Zinnia) on a creature with unpaid
  --     printed `Offspring {1}`:
  --     (e1) Grantor stays on battlefield -> CR 400.7b transfers `Offspring {2}` on entry -> 1 token!
  --     (e2) Grantor is destroyed before spell resolves -> `Offspring {2}` is absent on entry while
  --          unpaid printed `Offspring {1}` remains -> 0 tokens (CR 702.175b / Ruling 9371)!
  let singleOff1 : CardDef :=
    { flowerfootSwordmaster with
      name := "Single Offspring 1 BLB Test"
      keywords := #[.offspring (CostSpec.ofMana (ManaCost.ofGeneric 1))] }
  let grantOff2Card : CardDef :=
    { name := "Grant Offspring 2 Spell Test"
      types := #[.creature]
      power := some (.fixed 1)
      toughness := some (.fixed 1)
      staticAbilities := #[.ruleModifying none (.play
        (.grantKeywordToSpells .you (.hasType .creature)
          (.offspring (CostSpec.ofMana (ManaCost.ofGeneric 2))) false none false))] }
  let gE0 := addPermanent (addToHand (addToHand blbMain singleOff1 ⟨0⟩) testDestroyBlb ⟨1⟩) grantOff2Card ⟨0⟩ ⟨0⟩
  let gE0 := withBlackMana (withWhiteMana (gE0.addMana ⟨0⟩ .colorless 4) ⟨0⟩ 1) ⟨1⟩ 1
  let cE := handCardNamed gE0 ⟨0⟩ "Single Offspring 1 BLB Test"
  let destE := handCardNamed gE0 ⟨1⟩ "Destroy BLB Test"
  let grantorE := namedPermanent gE0 "Grant Offspring 2 Spell Test"
  -- Decline printed Offspring {1}, pay granted Offspring {2}
  let gE1 := mustApply (mustApply (mustApply (mustApply gE0 ⟨0⟩ (.cast cE.id)) ⟨0⟩ .decline) ⟨0⟩ (.chooseMode 0)) ⟨0⟩ .pay
  -- (e1) Let spell resolve with grantor intact -> 1 token!
  let gE1Done := Idle.settle gE1 40
  let e1Toks := ((gE1Done.permanentsOf ⟨0⟩).filter fun o => gE1Done.name o == "Single Offspring 1 BLB Test" && o.printed.isToken).size
  -- (e2) Destroy grantor while creature spell is on stack -> only unpaid Offspring {1} remains -> 0 tokens!
  let gE2Pass := mustApply gE1 ⟨0⟩ .pass
  let gE2Kill := mustApply (mustApply (mustApply gE2Pass ⟨1⟩ (.cast destE.id)) ⟨1⟩ (.target (.permanent grantorE.id))) ⟨1⟩ .pay
  let gE2Done := Idle.settle gE2Kill 40
  let e2Toks := ((gE2Done.permanentsOf ⟨0⟩).filter fun o => gE2Done.name o == "Single Offspring 1 BLB Test" && o.printed.isToken).size
  aToks == 0 && bToks == 1 && cToks == 2 && dToks == 1 && e1Toks == 1 && e2Toks == 0

#guard
  -- CR 702.175b / Ruling 9371 exact per-instance `OffspringOrigin` pairing:
  let grantOff2Card : CardDef :=
    { name := "Grant Offspring 2 Spell Test"
      types := #[.creature]
      power := some (.fixed 1)
      toughness := some (.fixed 1)
      staticAbilities := #[.ruleModifying none (.play
        (.grantKeywordToSpells .you (.hasType .creature)
          (.offspring (CostSpec.ofMana (ManaCost.ofGeneric 2))) false none false))] }
  -- (f) Same-cost printed + static grant (Intrepid Rabbit printed `Offspring {2}` + static
  --     grant `Offspring {2}`): decline printed `{2}`, pay granted `{2}`:
  --     (f1) grantor intact -> 1 token;
  --     (f2) grantor destroyed before resolution -> unpaid printed `Offspring {2}` remains -> 0 tokens!
  let gF0 := addPermanent (addToHand (addToHand blbMain intrepidRabbit ⟨0⟩) testDestroyBlb ⟨1⟩) grantOff2Card ⟨0⟩ ⟨0⟩
  let gF0 := withBlackMana (withWhiteMana (gF0.addMana ⟨0⟩ .colorless 5) ⟨0⟩ 1) ⟨1⟩ 1
  let rabF := handCardNamed gF0 ⟨0⟩ "Intrepid Rabbit"
  let destF := handCardNamed gF0 ⟨1⟩ "Destroy BLB Test"
  let grantorF := namedPermanent gF0 "Grant Offspring 2 Spell Test"
  let gF1 := mustApply (mustApply (mustApply (mustApply gF0 ⟨0⟩ (.cast rabF.id)) ⟨0⟩ .decline) ⟨0⟩ (.chooseMode 0)) ⟨0⟩ .pay
  let gF1Done := Idle.settle gF1 40
  let f1Toks := ((gF1Done.permanentsOf ⟨0⟩).filter fun o => gF1Done.name o == "Intrepid Rabbit" && o.printed.isToken).size
  let gF2Pass := mustApply gF1 ⟨0⟩ .pass
  let gF2Kill := mustApply (mustApply (mustApply gF2Pass ⟨1⟩ (.cast destF.id)) ⟨1⟩ (.target (.permanent grantorF.id))) ⟨1⟩ .pay
  let gF2Done := Idle.settle gF2Kill 40
  let f2Toks := ((gF2Done.permanentsOf ⟨0⟩).filter fun o => gF2Done.name o == "Intrepid Rabbit" && o.printed.isToken).size
  -- (g) Distinct non-mana costs (`sacrificeCreature` vs `sacrificeArtifact`):
  --     pay creature-sacrifice instance, decline artifact-sacrifice instance:
  --     (g1) no removal -> 1 token (and bear sacrificed);
  --     (g2) `loseKeywords #[.offspring CostSpec.sacrificeCreature]` removes paid instance while
  --          unpaid `sacrificeArtifact` remains -> 0 tokens!
  let sacDualOff : CardDef :=
    { flowerfootSwordmaster with
      name := "Sac Dual Offspring BLB Test"
      keywords := #[.offspring CostSpec.sacrificeCreature, .offspring CostSpec.sacrificeArtifact] }
  let gG0 := addPermanent (addToHand blbMain sacDualOff ⟨0⟩) grizzlyBears ⟨0⟩ ⟨0⟩
  let gG0 := withWhiteMana gG0 ⟨0⟩ 1
  let cG := handCardNamed gG0 ⟨0⟩ "Sac Dual Offspring BLB Test"
  let gG1 := Idle.settle (mustApply (mustApply (mustApply (mustApply gG0 ⟨0⟩ (.cast cG.id)) ⟨0⟩ (.chooseMode 0)) ⟨0⟩ .decline) ⟨0⟩ .pay) 40
  let g1Toks := ((gG1.permanentsOf ⟨0⟩).filter fun o => gG1.name o == "Sac Dual Offspring BLB Test" && o.printed.isToken).size
  let g1SacOk := !hasPermanentBlb gG1 ⟨0⟩ "Grizzly Bears"
  let stripSacCre : ContinuousEffectSpec :=
    .layered (.creaturesControlledBy ⟨0⟩)
      (.abilities {} (.loseKeywords #[.offspring CostSpec.sacrificeCreature]))
      .indefinite
  let gG2Base := gG0.createEffect stripSacCre
  let gG2 := Idle.settle (mustApply (mustApply (mustApply (mustApply gG2Base ⟨0⟩ (.cast cG.id)) ⟨0⟩ (.chooseMode 0)) ⟨0⟩ .decline) ⟨0⟩ .pay) 40
  let g2Toks := ((gG2.permanentsOf ⟨0⟩).filter fun o => gG2.name o == "Sac Dual Offspring BLB Test" && o.printed.isToken).size
  let g2SacOk := !hasPermanentBlb gG2 ⟨0⟩ "Grizzly Bears"
  -- (h) Newly granted battlefield-only `Offspring {2}` after stripping paid printed `Offspring {2}`:
  --     permanent has `Offspring {2}` on battlefield, yet paid printed instance was removed -> 0 tokens!
  let stripOff2 : ContinuousEffectSpec :=
    .layered (.creaturesControlledBy ⟨0⟩)
      (.abilities {} (.loseKeywords #[.offspring (CostSpec.ofMana (ManaCost.ofGeneric 2))]))
      .indefinite
  let bfGrantOff2Card : CardDef :=
    { name := "BF Grant Offspring 2 Test"
      types := #[.enchantment]
      staticAbilities := #[.continuous none
        { zones := { zones := #[.battlefield], owner := .any }, pred := .hasType .creature }
        (.grantKeywords #[.offspring (CostSpec.ofMana (ManaCost.ofGeneric 2))])] }
  let gH0 := addPermanent ((addToHand blbMain flowerfootSwordmaster ⟨0⟩).createEffect stripOff2) bfGrantOff2Card ⟨0⟩ ⟨0⟩
  let gH0 := withWhiteMana (gH0.addMana ⟨0⟩ .colorless 2) ⟨0⟩ 1
  let swH := handCardNamed gH0 ⟨0⟩ "Flowerfoot Swordmaster"
  let gH1 := Idle.settle (mustApply (mustApply (mustApply gH0 ⟨0⟩ (.cast swH.id)) ⟨0⟩ (.chooseMode 0)) ⟨0⟩ .pay) 40
  let hOrig := namedPermanent gH1 "Flowerfoot Swordmaster"
  let hHasKw := (gH1.currentKeywords hOrig).any KeywordAbility.isOffspring
  let hToks := ((gH1.permanentsOf ⟨0⟩).filter fun o => gH1.name o == "Flowerfoot Swordmaster" && o.printed.isToken).size
  -- (i) One-shot `nextSpellHasKeyword` `Offspring {2}` alongside unpaid printed `Offspring {2}`:
  --     decline printed `{2}`, pay next-spell `{2}` -> 1 token intact, 0 tokens when stripped!
  let nextOff2 : ContinuousEffectSpec :=
    .playerRule ⟨0⟩ (.nextSpellHasKeyword (.hasType .creature) (.offspring (CostSpec.ofMana (ManaCost.ofGeneric 2)))) .untilEndOfTurn
  let gI0 := (addToHand blbMain flowerfootSwordmaster ⟨0⟩).createEffect nextOff2
  let gI0 := withWhiteMana (gI0.addMana ⟨0⟩ .colorless 2) ⟨0⟩ 1
  let swI := handCardNamed gI0 ⟨0⟩ "Flowerfoot Swordmaster"
  let gI1 := Idle.settle (mustApply (mustApply (mustApply (mustApply gI0 ⟨0⟩ (.cast swI.id)) ⟨0⟩ .decline) ⟨0⟩ (.chooseMode 0)) ⟨0⟩ .pay) 40
  let i1Toks := ((gI1.permanentsOf ⟨0⟩).filter fun o => gI1.name o == "Flowerfoot Swordmaster" && o.printed.isToken).size
  let gI2Base := gI0.createEffect stripOff2
  let gI2 := Idle.settle (mustApply (mustApply (mustApply (mustApply gI2Base ⟨0⟩ (.cast swI.id)) ⟨0⟩ .decline) ⟨0⟩ (.chooseMode 0)) ⟨0⟩ .pay) 40
  let i2Toks := ((gI2.permanentsOf ⟨0⟩).filter fun o => gI2.name o == "Flowerfoot Swordmaster" && o.printed.isToken).size
  -- (j) CR 613.7 timestamp ordering: Dress Down (ts 1) + enchantment static grantor `Offspring {2}` (ts 2):
  --     (j1) pay printed `{2}`, decline granted `{2}` -> Dress Down strips printed, unpaid grant survives -> 0 tokens;
  --     (j2) decline printed `{2}`, pay granted `{2}` -> Dress Down strips printed, paid grant survives -> 1 token!
  let grantOff2Ench : CardDef :=
    { grantOff2Card with name := "Grant Offspring 2 Ench Test", types := #[.enchantment], power := none, toughness := none }
  let gJ0 := addPermanent (addPermanent (addToHand blbMain flowerfootSwordmaster ⟨0⟩) testDressDownBlb ⟨1⟩ ⟨1⟩) grantOff2Ench ⟨0⟩ ⟨0⟩
  let gJ0 := withWhiteMana (gJ0.addMana ⟨0⟩ .colorless 2) ⟨0⟩ 1
  let swJ := handCardNamed gJ0 ⟨0⟩ "Flowerfoot Swordmaster"
  let gJ1 := Idle.settle (mustApply (mustApply (mustApply (mustApply gJ0 ⟨0⟩ (.cast swJ.id)) ⟨0⟩ (.chooseMode 0)) ⟨0⟩ .decline) ⟨0⟩ .pay) 40
  let j1Toks := ((gJ1.permanentsOf ⟨0⟩).filter fun o => gJ1.name o == "Flowerfoot Swordmaster" && o.printed.isToken).size
  let gJ2 := Idle.settle (mustApply (mustApply (mustApply (mustApply gJ0 ⟨0⟩ (.cast swJ.id)) ⟨0⟩ .decline) ⟨0⟩ (.chooseMode 0)) ⟨0⟩ .pay) 40
  let j2Toks := ((gJ2.permanentsOf ⟨0⟩).filter fun o => gJ2.name o == "Flowerfoot Swordmaster" && o.printed.isToken).size
  f1Toks == 1 && f2Toks == 0 &&
    g1Toks == 1 && g1SacOk && g2Toks == 0 && g2SacOk &&
    hHasKw && hToks == 0 &&
    i1Toks == 1 && i2Toks == 0 &&
    j1Toks == 0 && j2Toks == 1

/-! ### Expend 4 (9239, 9240, 9325) -/

#guard
  -- 9240: Hoarder's Overflow starts with 0 counters if placed directly, triggers ONCE when
  -- cumulative spell mana reaches 4 (2 + 2), and does NOT trigger again when spending 4 more.
  let g0 := addPermanent blbMain hoardersOverflow ⟨0⟩ ⟨0⟩
  let g0 := addToHand (addToHand (addToHand g0 grizzlyBears ⟨0⟩) grizzlyBears ⟨0⟩) hillGiant ⟨0⟩
  let g0 := withRedMana (withGreenMana g0 ⟨0⟩ 4) ⟨0⟩ 4
  let hoId := (namedPermanent g0 "Hoarder's Overflow").id
  let b1 := handCardNamed g0 ⟨0⟩ "Grizzly Bears"
  let g1 := Idle.settle (mustApply (mustApply g0 ⟨0⟩ (.cast b1.id)) ⟨0⟩ .pay) 30
  let after2 := (g1.object! hoId).status.counterCount .stash == 0
  let b2 := handCardNamed g1 ⟨0⟩ "Grizzly Bears"
  let g2 := Idle.settle (mustApply (mustApply g1 ⟨0⟩ (.cast b2.id)) ⟨0⟩ .pay) 30
  let after4 := (g2.object! hoId).status.counterCount .stash == 1
  let hg := handCardNamed g2 ⟨0⟩ "Hill Giant"
  let g3 := Idle.settle (mustApply (mustApply g2 ⟨0⟩ (.cast hg.id)) ⟨0⟩ .pay) 30
  let after8 := (g3.object! hoId).status.counterCount .stash == 1
  after2 && after4 && after8

#guard
  -- 9239: Entering after 4+ mana was already spent on spells this turn (including its own cast)
  -- means "whenever you expend 4" cannot trigger again that turn.
  let g0 := addToHand (addToHand (addToHand blbMain hillGiant ⟨0⟩) brambleguardVeteran ⟨0⟩) grizzlyBears ⟨0⟩
  let g0 := withGreenMana (withRedMana g0 ⟨0⟩ 4) ⟨0⟩ 5
  let hg := handCardNamed g0 ⟨0⟩ "Hill Giant"
  let g1 := Idle.settle (mustApply (mustApply g0 ⟨0⟩ (.cast hg.id)) ⟨0⟩ .pay) 30
  let bv := handCardNamed g1 ⟨0⟩ "Brambleguard Veteran"
  let g2 := Idle.settle (mustApply (mustApply g1 ⟨0⟩ (.cast bv.id)) ⟨0⟩ .pay) 30
  let bear := handCardNamed g2 ⟨0⟩ "Grizzly Bears"
  let g3 := Idle.settle (mustApply (mustApply g2 ⟨0⟩ (.cast bear.id)) ⟨0⟩ .pay) 30
  let bvPerm := namedPermanent g3 "Brambleguard Veteran"
  g3.power bvPerm == 3 && g3.toughness bvPerm == 4

/-! ### Pawprint `{P}` Seasons (9256, 9382, 9433, 9486) -/

#guard
  -- 9486: Season of the Burrow allows repeating {P} up to 5 times (5 Rabbits) and rejects a 6th,
  -- AND allows declining early (e.g. 0 modes).
  let g0 := withWhiteMana (addToHand blbMain seasonOfTheBurrow ⟨0⟩) ⟨0⟩ 5
  let sb := handCardNamed g0 ⟨0⟩ "Season of the Burrow"
  let gZero := Idle.settle (mustApply (mustApply (mustApply g0 ⟨0⟩ (.cast sb.id)) ⟨0⟩ .decline) ⟨0⟩ .pay) 30
  let zeroOk := ((gZero.permanentsOf ⟨0⟩).filter fun o => gZero.hasSubtype o .rabbit).isEmpty
  let g1 := mustApply g0 ⟨0⟩ (.cast sb.id)
  let g2 := mustApply (mustApply (mustApply (mustApply (mustApply g1 ⟨0⟩ (.chooseMode 0)) ⟨0⟩ (.chooseMode 0)) ⟨0⟩ (.chooseMode 0)) ⟨0⟩ (.chooseMode 0)) ⟨0⟩ (.chooseMode 0)
  -- Budget reached 5/5 so Season proceeds directly to payment (no 6th mode prompt)
  let g3 := Idle.settle (mustApply g2 ⟨0⟩ .pay) 40
  let rabbits := (g3.permanentsOf ⟨0⟩).filter fun o => g3.hasSubtype o .rabbit
  zeroOk && rabbits.size == 5

#guard
  -- 9256 & 9382: Season of Gathering mode 2 ({P}{P}) chooses artifact vs. enchantment at resolution
  -- (destroying artifacts while preserving enchantments), and {P}{P}{P} + {P} executes in printed
  -- order (putting +1/+1 counter BEFORE drawing cards equal to greatest power: 2+1 = 3 cards!).
  let g0 := addPermanent (addPermanent (addPermanent blbMain grizzlyBears ⟨0⟩ ⟨0⟩) testBearArtifactBlb ⟨1⟩ ⟨1⟩) testEnchBlb ⟨1⟩ ⟨1⟩
  let g0 := withGreenMana (addToHand g0 seasonOfGathering ⟨0⟩) ⟨0⟩ 6
  let sg := handCardNamed g0 ⟨0⟩ "Season of Gathering"
  -- Choose mode 2 (idx 2, 3P) first, then mode 0 (idx 0, 1P), then decline (total 4P <= 5P)
  let g1 := mustApply (mustApply (mustApply (mustApply g0 ⟨0⟩ (.cast sg.id)) ⟨0⟩ (.chooseMode 2)) ⟨0⟩ (.chooseMode 0)) ⟨0⟩ .decline
  let handBefore := (g1.player ⟨0⟩).hand.size
  let g2 := Idle.settle (mustApply g1 ⟨0⟩ .pay) 40
  let bear := namedPermanent g2 "Grizzly Bears"
  let orderOk := g2.power bear == 3 && (g2.player ⟨0⟩).hand.size == handBefore + 3
  -- Now test mode 1 ({P}{P}, index 1): choose artifact (mode 0 of resolution choice)
  let gA1 := mustApply (mustApply (mustApply g0 ⟨0⟩ (.cast sg.id)) ⟨0⟩ (.chooseMode 1)) ⟨0⟩ .decline
  let gA2 := passBoth (mustApply gA1 ⟨0⟩ .pay)
  let gA3 := Idle.settle (mustApply gA2 ⟨0⟩ (.chooseMode 0)) 40
  let mode2Ok := !hasPermanentBlb gA3 ⟨1⟩ "Test Artifact BLB" && hasPermanentBlb gA3 ⟨1⟩ "Test Enchantment BLB"
  orderOk && mode2Ok

/-! ### Forage (9255, 9481, 9482, 9496) -/

#guard
  -- 9255 & 9481: Bushy Bodyguard ETB optional forage sacrificing Carrot Cake puts two +1/+1
  -- counters on Bushy Bodyguard (4/3) AND triggers Carrot Cake's Rabbit token!
  let g0 := addPermanent (addToHand blbMain bushyBodyguard ⟨0⟩) carrotCake ⟨0⟩ ⟨0⟩
  let g0 := withGreenMana g0 ⟨0⟩ 2
  let bb := handCardNamed g0 ⟨0⟩ "Bushy Bodyguard"
  let g1 := passBoth (passBoth (mustApply (mustApply (mustApply g0 ⟨0⟩ (.cast bb.id)) ⟨0⟩ .decline) ⟨0⟩ .pay))
  -- Resolution choice: forage by sacrificing Food (only Food available -> chooseObjects directly)
  let g2 := match g1.pending with
    | .resolutionChoice _ (.chooseOption _) => mustApply g1 ⟨0⟩ (.chooseMode 1)
    | .resolutionChoice _ (.chooseObjects spec) => mustApply g1 ⟨0⟩ (.choosePermanents spec.candidates)
    | .resolutionChoice _ (.chooseBool ..) => mustApply g1 ⟨0⟩ .accept
    | _ => g1
  let g3 := Idle.settle g2 40
  let bodyguard := namedPermanent g3 "Bushy Bodyguard"
  let rabbits := (g3.permanentsOf ⟨0⟩).filter fun o => g3.hasSubtype o .rabbit
  !hasPermanentBlb g3 ⟨0⟩ "Carrot Cake" &&
    bodyguard.status.counterCount .plusOnePlusOne == 2 && rabbits.size == 1

#guard
  -- Feed the Cycle ({1}{B}, forage or pay {B}): cast by foraging 3 graveyard cards with only {1}{B}!
  let g0 := addPermanent (addToHand blbMain feedTheCycle ⟨0⟩) grizzlyBears ⟨1⟩ ⟨1⟩
  let g0 := addToGraveyard (addToGraveyard (addToGraveyard g0 plains ⟨0⟩) island ⟨0⟩) swamp ⟨0⟩
  let g0 := withBlackMana g0 ⟨0⟩ 2
  let fc := handCardNamed g0 ⟨0⟩ "Feed the Cycle"
  let bear := namedPermanent g0 "Grizzly Bears"
  let g1 := mustApply g0 ⟨0⟩ (.cast fc.id)
  -- Choose forage (payGeneric := false)
  let g2 := mustApply g1 ⟨0⟩ (.chooseAdditionalCost false)
  let g3 := mustApply g2 ⟨0⟩ (.target (.permanent bear.id))
  let g4 := mustApply g3 ⟨0⟩ .pay
  let g5 := match g4.pending with
    | .resolutionChoice _ (.chooseObjects spec) =>
      Idle.settle (mustApply g4 ⟨0⟩ (.choosePermanents (spec.candidates.extract 0 3))) 40
    | _ => Idle.settle g4 40
  !hasPermanentBlb g5 ⟨1⟩ "Grizzly Bears" && (g5.player ⟨0⟩).graveyard.size == 1

#guard
  -- 9496: Osteomancer Adept grants casting creature spells from graveyard by foraging,
  -- and the cast creature enters with a finality counter (so dying exiles it instead!).
  let g0 := readyBfBlb (addPermanent blbMain osteomancerAdept ⟨0⟩ ⟨0⟩)
  let g0 := addToGraveyard (addToGraveyard (addToGraveyard (addToGraveyard g0 grizzlyBears ⟨0⟩) plains ⟨0⟩) island ⟨0⟩) swamp ⟨0⟩
  let g0 := withBlackMana (withGreenMana g0 ⟨0⟩ 2) ⟨0⟩ 1
  let g0 := addToHand g0 testDestroyBlb ⟨1⟩
  let g0 := withBlackMana g0 ⟨1⟩ 1
  let adept := namedPermanent g0 "Osteomancer Adept"
  let g1 := Idle.settle (mustApply g0 ⟨0⟩ (.activate adept.id 0)) 30
  let gyBear? := (g1.player ⟨0⟩).graveyard.filterMap g1.findObject? |>.find? (fun o => o.printed.name == "Grizzly Bears")
  match gyBear? with
  | none => false
  | some gyBear =>
    let g2 := mustApply (mustApply g1 ⟨0⟩ (.cast gyBear.id)) ⟨0⟩ .pay
    let g3 := match g2.pending with
      | .resolutionChoice _ (.chooseObjects spec) =>
        Idle.settle (mustApply g2 ⟨0⟩ (.choosePermanents (spec.candidates.extract 0 3))) 40
      | _ => Idle.settle g2 40
    let bearBf := namedPermanent g3 "Grizzly Bears"
    let hasFin := bearBf.status.counterCount .finality == 1
    -- Destroy Grizzly Bears -> finality counter exiles it instead of graveyard!
    let dest := handCardNamed g3 ⟨1⟩ "Destroy BLB Test"
    let g4 := mustApply g3 ⟨0⟩ .pass
    let g5 := Idle.settle (mustApply (mustApply (mustApply g4 ⟨1⟩ (.cast dest.id)) ⟨1⟩ (.target (.permanent bearBf.id))) ⟨1⟩ .pay) 40
    let exiledBear := (g5.zoneObjects .exile).any fun o => o.printed.name == "Grizzly Bears"
    hasFin && exiledBear

/-! ### Gift (9330, 9331, 9412) -/

#guard
  -- 9412 & Into the Flood Maw: without gift cannot target opponent's artifact; WITH promised gift
  -- bounces opponent's artifact, gives opponent a tapped 1/1 Fish, AND triggers Jolly Gerbils!
  let g0 := addPermanent (addPermanent (addToHand blbMain intoTheFloodMaw ⟨0⟩) jollyGerbils ⟨0⟩ ⟨0⟩) testBearArtifactBlb ⟨1⟩ ⟨1⟩
  let g0 := withBlueMana g0 ⟨0⟩ 1
  let ifm := handCardNamed g0 ⟨0⟩ "Into the Flood Maw"
  let art := namedPermanent g0 "Test Artifact BLB"
  let hand0 := (g0.player ⟨0⟩).hand.size
  let g1 := mustApply g0 ⟨0⟩ (.cast ifm.id)
  -- Promising gift to opponent ⟨1⟩ lets Into the Flood Maw target the nonland artifact!
  let g2 := mustApply g1 ⟨0⟩ (.announceGift (some ⟨1⟩))
  let g3 := Idle.settle (mustApply (mustApply g2 ⟨0⟩ (.target (.permanent art.id))) ⟨0⟩ .pay) 40
  let oppFish := (g3.permanentsOf ⟨1⟩).filter fun o => g3.hasSubtype o .fish && o.status.tapped
  !hasPermanentBlb g3 ⟨1⟩ "Test Artifact BLB" && oppFish.size == 1 && (g3.player ⟨0⟩).hand.size == hand0

#guard
  -- 9412: Jolly Gerbils triggers on a permanent's gift ETB trigger (Scrapshooter) even when
  -- a static effect prevents the opponent from drawing a card!
  let g0 := addPermanent (addPermanent (addPermanent (addToHand blbMain scrapshooter ⟨0⟩) jollyGerbils ⟨0⟩ ⟨0⟩) testDrawBlockBlb ⟨0⟩ ⟨0⟩) testBearArtifactBlb ⟨1⟩ ⟨1⟩
  let g0 := withGreenMana g0 ⟨0⟩ 3
  let sc := handCardNamed g0 ⟨0⟩ "Scrapshooter"
  let art := namedPermanent g0 "Test Artifact BLB"
  let hand0 := (g0.player ⟨0⟩).hand.size
  let oppHand0 := (g0.player ⟨1⟩).hand.size
  let g1 := mustApply (mustApply (mustApply g0 ⟨0⟩ (.cast sc.id)) ⟨0⟩ (.announceGift (some ⟨1⟩))) ⟨0⟩ .pay
  let g2 := passBoth g1
  -- Stack the two ETB triggers (gift draw + destroy artifact)
  let g3 := match g2.pending with
    | .chooseTriggerToStack _ =>
      let g3a := mustApply g2 ⟨0⟩ (.stackTriggers (Array.range (g2.waitingTriggersOf ⟨0⟩).size))
      match g3a.pending with
      | .chooseTargets _ => Idle.settle (mustApply g3a ⟨0⟩ (.target (.permanent art.id))) 40
      | _ => Idle.settle g3a 40
    | .chooseTargets _ => Idle.settle (mustApply g2 ⟨0⟩ (.target (.permanent art.id))) 40
    | _ => Idle.settle g2 40
  -- Opponent drew 0 (blocked), artifact destroyed, Jolly Gerbils STILL drew 1 card!
  (g3.player ⟨1⟩).hand.size == oppHand0 && !hasPermanentBlb g3 ⟨1⟩ "Test Artifact BLB" &&
    (g3.player ⟨0⟩).hand.size == hand0

#guard
  -- CR 702.174c / 9412: Even if the opponent promised a gift leaves the game (CR 800.4)
  -- before resolution, both instant/sorcery gift resolution (Into the Flood Maw) and
  -- permanent ETB gift-trigger resolution (Scrapshooter) still trigger "whenever you give a gift"
  -- (Jolly Gerbils draws a card) while the gift effect itself no-ops for the departed player!
  let g3pBase := emptyHand (emptyHand (emptyHand (skipTo miniThreePlayer .precombatMain 60) ⟨0⟩) ⟨1⟩) ⟨2⟩
  -- (a) Instant with gift (Into the Flood Maw): promise gift to opp ⟨1⟩, target opp ⟨2⟩'s artifact,
  --     then opp ⟨1⟩ leaves the game before resolution -> artifact bounces, Jolly Gerbils STILL draws!
  let gI0 := addPermanent (addPermanent (addToHand g3pBase intoTheFloodMaw ⟨0⟩) jollyGerbils ⟨0⟩ ⟨0⟩) testBearArtifactBlb ⟨2⟩ ⟨2⟩
  let gI0 := withBlueMana gI0 ⟨0⟩ 1
  let ifm := handCardNamed gI0 ⟨0⟩ "Into the Flood Maw"
  let art2 := namedPermanent gI0 "Test Artifact BLB"
  let handI0 := (gI0.player ⟨0⟩).hand.size
  let gI1 := mustApply (mustApply (mustApply (mustApply gI0 ⟨0⟩ (.cast ifm.id)) ⟨0⟩ (.announceGift (some ⟨1⟩))) ⟨0⟩ (.target (.permanent art2.id))) ⟨0⟩ .pay
  let gI2 := mustApply gI1 ⟨1⟩ .concede
  let gI3 := Idle.settle gI2 40
  let instOk := !hasPermanentBlb gI3 ⟨2⟩ "Test Artifact BLB" && (gI3.player ⟨0⟩).hand.size == handI0
  -- (b) Permanent ETB gift trigger (Scrapshooter): promise gift to opp ⟨1⟩, resolve Scrapshooter so
  --     its ETB triggers go on the stack, then opp ⟨1⟩ leaves the game before the gift trigger resolves ->
  --     Jolly Gerbils STILL triggers and draws a card!
  let gP0 := addPermanent (addPermanent (addToHand g3pBase scrapshooter ⟨0⟩) jollyGerbils ⟨0⟩ ⟨0⟩) testBearArtifactBlb ⟨2⟩ ⟨2⟩
  let gP0 := withGreenMana gP0 ⟨0⟩ 3
  let sc := handCardNamed gP0 ⟨0⟩ "Scrapshooter"
  let artP2 := namedPermanent gP0 "Test Artifact BLB"
  let handP0 := (gP0.player ⟨0⟩).hand.size
  let gP1 := mustApply (mustApply (mustApply gP0 ⟨0⟩ (.cast sc.id)) ⟨0⟩ (.announceGift (some ⟨1⟩))) ⟨0⟩ .pay
  -- Pass priority around all 3 players so Scrapshooter resolves and puts ETB triggers on stack
  let gP2 := mustApply (mustApply (mustApply gP1 ⟨0⟩ .pass) ⟨1⟩ .pass) ⟨2⟩ .pass
  let gP3 := match gP2.pending with
    | .chooseTriggerToStack _ =>
      let g3a := mustApply gP2 ⟨0⟩ (.stackTriggers (Array.range (gP2.waitingTriggersOf ⟨0⟩).size))
      match g3a.pending with
      | .chooseTargets _ => mustApply g3a ⟨0⟩ (.target (.permanent artP2.id))
      | _ => g3a
    | .chooseTargets _ => mustApply gP2 ⟨0⟩ (.target (.permanent artP2.id))
    | _ => gP2
  let gP4 := mustApply gP3 ⟨1⟩ .concede
  let gP5 := Idle.settle gP4 40
  let permOk := !hasPermanentBlb gP5 ⟨2⟩ "Test Artifact BLB" && (gP5.player ⟨0⟩).hand.size == handP0
  instOk && permOk

/-! ### Valiant (9452, 9455) -/

#guard
  -- 9455 & 9452: Targeting Heartfire Hero triggers Valiant ONCE per turn (resolving before the
  -- spell), second targeting does NOT trigger, opponent targeting does NOT consume Valiant,
  -- and dying deals damage equal to Heartfire Hero's LKI power!
  let g0 := addPermanent blbMain heartfireHero ⟨0⟩ ⟨0⟩
  let g0 := addToHand (addToHand (addToHand g0 giantGrowth ⟨0⟩) giantGrowth ⟨0⟩) testDestroyBlb ⟨1⟩
  let g0 := withBlackMana (withGreenMana g0 ⟨0⟩ 2) ⟨1⟩ 1
  let hh := namedPermanent g0 "Heartfire Hero"
  let oppLife0 := (g0.player ⟨1⟩).life
  -- Cast 1st Giant Growth targeting Heartfire Hero -> Valiant gives 1 +1/+1 counter (+3/+3 -> 5/5)
  let gg1 := handCardNamed g0 ⟨0⟩ "Giant Growth"
  let g1 := Idle.settle (mustApply (mustApply (mustApply g0 ⟨0⟩ (.cast gg1.id)) ⟨0⟩ (.target (.permanent hh.id))) ⟨0⟩ .pay) 40
  let after1 := (g1.object! hh.id).status.counterCount .plusOnePlusOne == 1 && g1.power (g1.object! hh.id) == 5
  -- Cast 2nd Giant Growth targeting Heartfire Hero same turn -> NO 2nd Valiant counter! (still 1 counter, power 8)
  let gg2 := handCardNamed g1 ⟨0⟩ "Giant Growth"
  let g2 := Idle.settle (mustApply (mustApply (mustApply g1 ⟨0⟩ (.cast gg2.id)) ⟨0⟩ (.target (.permanent hh.id))) ⟨0⟩ .pay) 40
  let after2 := (g2.object! hh.id).status.counterCount .plusOnePlusOne == 1 && g2.power (g2.object! hh.id) == 8
  -- Opponent destroys Heartfire Hero -> deals LKI power (8) damage to opponent!
  let dest := handCardNamed g2 ⟨1⟩ "Destroy BLB Test"
  let g3 := mustApply g2 ⟨0⟩ .pass
  let g4 := Idle.settle (mustApply (mustApply (mustApply g3 ⟨1⟩ (.cast dest.id)) ⟨1⟩ (.target (.permanent hh.id))) ⟨1⟩ .pay) 40
  after1 && after2 && (g4.player ⟨1⟩).life == oppLife0 - 8

/-! ### Innkeeper's Talent Class Levels 1–3 (9263, 9264, 9391, 9472) -/

#guard
  -- 9264, 9472: Innkeeper's Talent starts at Level 1 (cannot activate Level 3 yet), levels up
  -- 1 -> 2 (grants Ward {1} to permanents with counters), then 2 -> 3 (doubles counters on
  -- BOTH permanents AND players!).
  let g0 := addPermanent (addPermanent blbMain innkeepersTalent ⟨0⟩ ⟨0⟩) grizzlyBears ⟨0⟩ ⟨0⟩
  let g0 := withGreenMana (addToHand g0 testPoisonSorceryBlb ⟨0⟩) ⟨0⟩ 5
  let tal := namedPermanent g0 "Innkeeper's Talent"
  let bear := namedPermanent g0 "Grizzly Bears"
  -- At Level 1, activating Level 3 (idx 1) must fail!
  let cantSkip := isErrBlb (g0.apply ⟨0⟩ (.activate tal.id 1))
  -- Level up 1 -> 2 ({G}, idx 0)
  let g1 := Idle.settle (mustApply (mustApply g0 ⟨0⟩ (.activate tal.id 0)) ⟨0⟩ .pay) 30
  let isLv2 := (g1.object! tal.id).status.classLevel == 2
  -- Level up 2 -> 3 ({3}{G}, idx 1)
  let g2 := Idle.settle (mustApply (mustApply g1 ⟨0⟩ (.activate tal.id 1)) ⟨0⟩ .pay) 30
  let isLv3 := (g2.object! tal.id).status.classLevel == 3
  -- Cast Poison sorcery targeting opponent: Level 3 doubles 1 poison -> 2 poison counters on opponent!
  let g2 := withBlackMana g2 ⟨0⟩ 1
  let ps := handCardNamed g2 ⟨0⟩ "Poison BLB Test"
  let g3 := Idle.settle (mustApply (mustApply (mustApply g2 ⟨0⟩ (.cast ps.id)) ⟨0⟩ (.target (.player ⟨1⟩))) ⟨0⟩ .pay) 30
  let playerDoubled := (g3.player ⟨1⟩).counterCount .poison == 2
  -- Move to beginning of combat: Level 1 puts 1 +1/+1 counter on Bear, doubled to 2 by Level 3,
  -- and Bear gains ward {1} from Level 2!
  let gComb := skipTo g3 .beginningOfCombat 30
  let g4 := match gComb.pending with
    | .chooseTargets _ => Idle.settle (mustApply gComb ⟨0⟩ (.target (.permanent bear.id))) 40
    | _ => Idle.settle gComb 40
  let bear4 := g4.object! bear.id
  let permDoubled := bear4.status.counterCount .plusOnePlusOne == 2
  let hasWard1 := !(g4.wardCostsOn bear4).isEmpty
  cantSkip && isLv2 && isLv3 && playerDoubled && permDoubled && hasWard1

/-! ### Eluge, the Shoreless Sea (9237, 9329, 9370, 9414, 9428) -/

#guard
  -- 9414, 9237, 9428, 9370, 9329: Eluge's */* CDA works in hand; ETB puts flood counter on
  -- Mountain turning it into an Island (persisting after Eluge leaves); and with 2 flooded lands,
  -- first instant/sorcery reduces {U} first then {1} ({1}{U} -> {0} and {2}{R} -> {R})!
  let g0 := addPermanent (addPermanent (addPermanent blbMain island ⟨0⟩ ⟨0⟩) mountain ⟨0⟩ ⟨0⟩) mountain ⟨0⟩ ⟨0⟩
  let g0 := addToHand g0 elugeTheShorelessSea ⟨0⟩
  let elugeHand := handCardNamed g0 ⟨0⟩ "Eluge, the Shoreless Sea"
  let cdaInHand := g0.power elugeHand == 1 && g0.toughness elugeHand == 1
  -- Put Eluge onto battlefield and flood first Mountain (now 2 Islands -> Eluge is 2/2)
  let mtn := namedPermanent g0 "Mountain"
  let g1 := enterPermBlb g0 elugeTheShorelessSea ⟨0⟩
  let g2 := Idle.settle (mustApply g1 ⟨0⟩ (.target (.permanent mtn.id))) 30
  let elugeBf := namedPermanent g2 "Eluge, the Shoreless Sea"
  let mtnFlooded := g2.object! mtn.id
  let islandOk := g2.hasSubtype mtnFlooded .island && g2.hasSubtype mtnFlooded .mountain &&
    g2.power elugeBf == 2 && g2.toughness elugeBf == 2
  -- Add a 2nd flood counter on the other Mountain and test cost reduction on {1}{U} -> {0} and {2}{R} -> {R}
  let mtn2 := ((g2.permanentsOf ⟨0⟩).find? fun o => g2.name o == "Mountain" && o.id != mtn.id).getD mtn
  let g3 := { g2 with objects := g2.objects.map fun (o : GameObject) =>
    if o.id == mtn2.id then { o with status := { o.status with counters := o.status.counters.add .flood 1 } } else o }
  let gBlue := addToHand g3 testBlueDrawBlb ⟨0⟩
  let blueSpell := handCardNamed gBlue ⟨0⟩ "Blue Draw BLB Test"
  let blueCost := gBlue.playManaCost { blueSpell with controller := some ⟨0⟩ } (gBlue.baseCard blueSpell)
  let gRed := addToHand g3 testRedBurnBlb ⟨0⟩
  let redSpell := handCardNamed gRed ⟨0⟩ "Red Burn BLB Test"
  let redCost := gRed.playManaCost { redSpell with controller := some ⟨0⟩ } (gRed.baseCard redSpell)
  -- Remove Eluge from battlefield -> flooded Mountain STILL stays an Island (9237)!
  let gNoEluge := (g2.move elugeBf.id (.graveyard ⟨0⟩) none).1
  let persists := gNoEluge.hasSubtype (gNoEluge.object! mtn.id) .island
  cdaInHand && islandOk && blueCost.manaValue == 0 && redCost == ManaCost.ofColor .red && persists

/-! ### Ygra, Eater of All (9260, 9417) & Maha, Its Feathers Night (9268, 9377) -/

#guard
  -- 9417 & 9260: Ygra makes other creatures Food artifacts in addition to their other types,
  -- and when one dies it is still a Food as it leaves, giving Ygra two +1/+1 counters (8/8).
  let g0 := addPermanent (addPermanent blbMain ygraEaterOfAll ⟨0⟩ ⟨0⟩) grizzlyBears ⟨1⟩ ⟨1⟩
  let g0 := withBlackMana (addToHand g0 testDestroyBlb ⟨0⟩) ⟨0⟩ 1
  let bear := namedPermanent g0 "Grizzly Bears"
  let ygra := namedPermanent g0 "Ygra, Eater of All"
  let isFoodArt := g0.isArtifact bear && g0.hasSubtype bear .food && g0.isCreature bear
  let dest := handCardNamed g0 ⟨0⟩ "Destroy BLB Test"
  let g1 := Idle.settle (mustApply (mustApply (mustApply g0 ⟨0⟩ (.cast dest.id)) ⟨0⟩ (.target (.permanent bear.id))) ⟨0⟩ .pay) 40
  let ygraAfter := g1.object! ygra.id
  isFoodArt && ygraAfter.status.counterCount .plusOnePlusOne == 2 && g1.power ygraAfter == 8

#guard
  -- 9377 & 9268: Maha sets opponents' creatures' base toughness to 1, while +1/+1 counters
  -- and Giant Growth still modify toughness on top!
  let g0 := addPermanent (addPermanent (addPermanent blbMain mahaItsFeathersNight ⟨0⟩ ⟨0⟩) hillGiant ⟨1⟩ ⟨1⟩) hillGiant ⟨0⟩ ⟨0⟩
  let oppGiant := ((g0.permanentsOf ⟨1⟩).find? fun o => g0.name o == "Hill Giant").getD (namedPermanent g0 "Hill Giant")
  let ownGiant := ((g0.permanentsOf ⟨0⟩).find? fun o => g0.name o == "Hill Giant").getD (namedPermanent g0 "Hill Giant")
  let baseOk := g0.toughness oppGiant == 1 && g0.power oppGiant == 3 && g0.toughness ownGiant == 3
  let g1 := { g0 with objects := g0.objects.map fun (o : GameObject) =>
    if o.id == oppGiant.id then { o with status := { o.status with counters := o.status.counters.add .plusOnePlusOne 2 } } else o }
  baseOk && g1.toughness (g1.object! oppGiant.id) == 3

/-! ### Alania, Divergent Storm (9241, 9242) -/

#guard
  -- 9242: Casting Alania herself does NOT consume "first Otter spell other than Alania";
  -- casting a subsequent Otter spell triggers Alania (opponent draws 1 -> copy resolves!).
  let g0 := withBlueMana (withRedMana (addToHand (addToHand blbMain alaniaDivergentStorm ⟨0⟩) coruscationMage ⟨0⟩) ⟨0⟩ 3) ⟨0⟩ 4
  let al := handCardNamed g0 ⟨0⟩ "Alania, Divergent Storm"
  let g1 := Idle.settle (mustApply (mustApply g0 ⟨0⟩ (.cast al.id)) ⟨0⟩ .pay) 40
  let cm := handCardNamed g1 ⟨0⟩ "Coruscation Mage"
  let oppHand0 := (g1.player ⟨1⟩).hand.size
  let g2 := mustApply (mustApply (mustApply g1 ⟨0⟩ (.cast cm.id)) ⟨0⟩ .decline) ⟨0⟩ .pay
  -- Alania triggers targeting opponent ⟨1⟩; resolve trigger and accept optional draw-to-copy!
  let g3 := match g2.pending with
    | .chooseTargets _ => passBoth (mustApply g2 ⟨0⟩ (.target (.player ⟨1⟩)))
    | _ => passBoth g2
  let g4 := match g3.pending with
    | .resolutionChoice _ (.chooseBool ..) => Idle.settle (mustApply g3 ⟨0⟩ .accept) 40
    | _ => Idle.settle g3 40
  let mages := (g4.permanentsOf ⟨0⟩).filter fun o => g4.name o == "Coruscation Mage"
  mages.size == 2 && (g4.player ⟨1⟩).hand.size == oppHand0 + 1

/-! ### Vren, the Relentless (9459, 9463) -/

#guard
  -- 9463 & 9459: While you control Vren, destroying an opponent's creature exiles it instead,
  -- and at your end step Vren creates a 1/1 Rat token for each opponent's creature exiled this turn!
  let g0 := addPermanent (addPermanent blbMain vrenTheRelentless ⟨0⟩ ⟨0⟩) grizzlyBears ⟨1⟩ ⟨1⟩
  let g0 := withBlackMana (addToHand g0 testDestroyBlb ⟨0⟩) ⟨0⟩ 1
  let bear := namedPermanent g0 "Grizzly Bears"
  let dest := handCardNamed g0 ⟨0⟩ "Destroy BLB Test"
  let g1 := Idle.settle (mustApply (mustApply (mustApply g0 ⟨0⟩ (.cast dest.id)) ⟨0⟩ (.target (.permanent bear.id))) ⟨0⟩ .pay) 40
  let exiledOk := (g1.zoneObjects .exile).any (fun o => o.printed.name == "Grizzly Bears") &&
    (g1.player ⟨1⟩).graveyard.isEmpty
  let gEnd := Idle.settle (skipTo g1 .end 40) 40
  let rats := (gEnd.permanentsOf ⟨0⟩).filter fun o => gEnd.hasSubtype o .rat && o.printed.isToken
  exiledOk && rats.size == 1

/-! ### Heirloom Epic (9470) -/

#guard
  -- 9470: Tap 4 summoning-sick creatures you control (with 0 lands / 0 mana) to pay {4} of
  -- Heirloom Epic's "{4}, {T}: Draw a card" activation cost!
  let g0 := addPermanent blbMain heirloomEpic ⟨0⟩ ⟨0⟩
  let g0 := addPermanent (addPermanent (addPermanent (addPermanent g0 grizzlyBears ⟨0⟩ ⟨0⟩) grizzlyBears ⟨0⟩ ⟨0⟩) grizzlyBears ⟨0⟩ ⟨0⟩) grizzlyBears ⟨0⟩ ⟨0⟩
  let epic := namedPermanent g0 "Heirloom Epic"
  let bears := (g0.permanentsOf ⟨0⟩).filter fun o => g0.name o == "Grizzly Bears"
  let hand0 := (g0.player ⟨0⟩).hand.size
  let g1 := mustApply g0 ⟨0⟩ (.activate epic.id 0)
  let g2 := mustApply g1 ⟨0⟩ (.choosePermanents (bears.map (·.id)))
  let g3 := Idle.settle (mustApply g2 ⟨0⟩ .pay) 40
  (g3.player ⟨0⟩).hand.size == hand0 + 1 && (g3.object! epic.id).status.tapped &&
    bears.all (fun b => (g3.object! b.id).status.tapped)

/-! ### Glarb, Calamity's Augur (9343) -/

#guard
  -- 9343: With {X}{U} on top of your library and Glarb on the battlefield, X=2 (MV 3) is
  -- rejected while X=3 (MV 4) succeeds!
  let g0 := clearLibBlb (addPermanent blbMain glarbCalamitysAugur ⟨0⟩ ⟨0⟩) ⟨0⟩
  let g0 := addToLibraryTop (addToLibraryTop (addToLibraryTop (addToLibraryTop g0 plains ⟨0⟩) plains ⟨0⟩) plains ⟨0⟩) testXSpellBlb ⟨0⟩
  let g0 := withBlueMana g0 ⟨0⟩ 4
  let topId := (g0.player ⟨0⟩).library.back!
  let g1 := mustApply g0 ⟨0⟩ (.cast topId)
  let rejX2 := isErrBlb (g1.apply ⟨0⟩ (.chooseX 2))
  let g2 := Idle.settle (mustApply (mustApply g1 ⟨0⟩ (.chooseX 3)) ⟨0⟩ .pay) 40
  rejX2 && (g2.player ⟨0⟩).hand.size == 3

/-! ### The Infamous Cruelclaw (9346, 9474) -/

#guard
  -- 9474 & 9346: Dealing combat damage exiles until a nonland card (Hill Giant); casting it
  -- immediately by discarding a card ignores sorcery timing, while declining leaves it in exile.
  let g0 := clearLibBlb (readyBfBlb (addPermanent blbMain theInfamousCruelclaw ⟨0⟩ ⟨0⟩)) ⟨0⟩
  let g0 := addToLibraryTop (addToLibraryTop g0 hillGiant ⟨0⟩) mountain ⟨0⟩
  let g0 := addToHand g0 plains ⟨0⟩
  let claw := namedPermanent g0 "The Infamous Cruelclaw"
  let gAtk := passBoth (skipTo g0 .beginningOfCombat 80)
  let g1 := mustApply gAtk ⟨0⟩ (.declareAttackers #[claw.id])
  let g2 := passBoth g1
  let g3 := mustApply g2 ⟨1⟩ (.declareBlockers #[])
  let g4 := passBoth g3
  -- Resolve combat damage -> Cruelclaw trigger on stack -> resolve trigger -> may cast Hill Giant
  let g5 := passBoth g4
  let hgExiled := (g5.zoneObjects .exile).any fun o => o.printed.name == "Hill Giant"
  -- Declining leaves Hill Giant in exile (9346)
  let gDecl := Idle.settle (mustApply g5 ⟨0⟩ .decline) 30
  let declOk := (gDecl.zoneObjects .exile).any fun o => o.printed.name == "Hill Giant"
  -- Accepting casts Hill Giant by discarding Plains during combat damage step (9474)!
  let gCast := mustApply g5 ⟨0⟩ .accept
  let gDone := Idle.settle gCast 40
  hgExiled && declOk && hasPermanentBlb gDone ⟨0⟩ "Hill Giant" && (gDone.player ⟨0⟩).hand.isEmpty

/-! ### Bonecache Overseer (9267), Sunspine Lynx (9406), Beza (9480), Mockingbird (9380, 9468) -/

#guard
  -- 9267: Bonecache Overseer can't activate initially, then CAN activate once 3 cards leave
  -- your graveyard this turn (e.g. exiling 3 cards to forage).
  let g0 := readyBfBlb (addPermanent (addPermanent blbMain bonecacheOverseer ⟨0⟩ ⟨0⟩) bushyBodyguard ⟨0⟩ ⟨0⟩)
  let g0 := addToGraveyard (addToGraveyard (addToGraveyard g0 plains ⟨0⟩) island ⟨0⟩) swamp ⟨0⟩
  let ov := namedPermanent g0 "Bonecache Overseer"
  let cantBefore := isErrBlb (g0.apply ⟨0⟩ (.activate ov.id 0))
  -- Move 3 cards out of player 0's graveyard to exile
  let gyIds := (g0.player ⟨0⟩).graveyard
  let g1 := gyIds.foldl (fun acc id => (acc.move id .exile none).1) g0
  let hand0 := (g1.player ⟨0⟩).hand.size
  let g2 := Idle.settle (mustApply g1 ⟨0⟩ (.activate ov.id 0)) 30
  cantBefore && (g2.player ⟨0⟩).hand.size == hand0 + 1

#guard
  -- 9406: Sunspine Lynx stops life gain, while spells with life gain + other effects still resolve.
  let g0 := addPermanent (addPermanent blbMain sunspineLynx ⟨0⟩ ⟨0⟩) grizzlyBears ⟨0⟩ ⟨0⟩
  let g0 := withWhiteMana (addToHand g0 (fromOracle ["Gain Draw Test", "{W}", "Sorcery", "You gain 4 life. Draw a card."]) ⟨0⟩) ⟨0⟩ 1
  let life0 := (g0.player ⟨0⟩).life
  let hand0 := (g0.player ⟨0⟩).hand.size
  let sp := handCardNamed g0 ⟨0⟩ "Gain Draw Test"
  let g1 := Idle.settle (mustApply (mustApply g0 ⟨0⟩ (.cast sp.id)) ⟨0⟩ .pay) 30
  (g1.player ⟨0⟩).life == life0 && (g1.player ⟨0⟩).hand.size == hand0

#guard
  -- 9480: Beza compares lands, life, creatures (including Beza itself!), and hand size against opponent independently.
  let g0 := addPermanent (addPermanent (addPermanent (addToHand blbMain plains ⟨1⟩) plains ⟨1⟩ ⟨1⟩) grizzlyBears ⟨1⟩ ⟨1⟩) grizzlyBears ⟨1⟩ ⟨1⟩
  let g0 := { g0 with players := g0.players.map fun (pl : Player) => if pl.id == ⟨0⟩ then { pl with life := 15 } else pl }
  let hand0 := (g0.player ⟨0⟩).hand.size
  let g1 := Idle.settle (enterPermBlb g0 bezaTheBoundingSpring ⟨0⟩) 40
  let hasTreasure := (g1.permanentsOf ⟨0⟩).any fun o => g1.hasSubtype o .treasure
  let fishCnt := ((g1.permanentsOf ⟨0⟩).filter fun o => g1.hasSubtype o .fish).size
  hasTreasure && (g1.player ⟨0⟩).life == 19 && fishCnt == 2 && (g1.player ⟨0⟩).hand.size == hand0 + 1

#guard
  -- 9380 & 9468: Mockingbird counts ALL mana spent ({X} + {U}) so X=1 (2 mana spent) can copy
  -- Grizzly Bears (MV 2) as a 2/2 Bird Bear with flying (and NOT Hill Giant MV 4); declining
  -- enters as 1/1 Bird Bard; putting it onto battlefield without casting (0 mana spent) cannot
  -- copy Grizzly Bears!
  let g0 := addPermanent (addPermanent (addToHand blbMain mockingbird ⟨0⟩) grizzlyBears ⟨0⟩ ⟨0⟩) hillGiant ⟨0⟩ ⟨0⟩
  let g0 := withBlueMana g0 ⟨0⟩ 2
  let mb := handCardNamed g0 ⟨0⟩ "Mockingbird"
  let bear := namedPermanent g0 "Grizzly Bears"
  let giant := namedPermanent g0 "Hill Giant"
  -- Put onto battlefield without being cast -> 0 mana spent -> no copy prompt for MV 2 / MV 4!
  let gUncast := enterPermBlb g0 mockingbird ⟨0⟩
  let uncastOk := gUncast.pending == .none && hasPermanentBlb gUncast ⟨0⟩ "Mockingbird"
  -- Cast with X=1 ({1}{U} = 2 mana spent) -> prompts to copy Grizzly Bears (NOT Hill Giant!)
  let g1 := passBoth (mustApply (mustApply (mustApply g0 ⟨0⟩ (.cast mb.id)) ⟨0⟩ (.chooseX 1)) ⟨0⟩ .pay)
  match g1.pending with
  | .chooseReplacement _ choices =>
    let noGiant := !choices.any (fun r => r.kind == .entersAsCopy && r.grantor == some giant.id)
    let declRid? := choices.find? (fun r => r.kind == .declineEntersAsCopy)
    let copyRid? := choices.find? (fun r => r.kind == .entersAsCopy && r.grantor == some bear.id)
    match declRid?, copyRid? with
    | some declRid, some copyRid =>
      let gDecl := Idle.settle (mustApply g1 ⟨0⟩ (.chooseReplacement declRid)) 30
      let declMb := namedPermanent gDecl "Mockingbird"
      let declOk := gDecl.power declMb == 1 && gDecl.toughness declMb == 1 && gDecl.hasSubtype declMb .bard
      let gCopy := Idle.settle (mustApply g1 ⟨0⟩ (.chooseReplacement copyRid)) 30
      let bears := (gCopy.permanentsOf ⟨0⟩).filter fun o => gCopy.name o == "Grizzly Bears"
      let copyOk := bears.any fun o => o.id != bear.id && gCopy.hasSubtype o .bird && gCopy.hasFlying o && gCopy.power o == 2
      uncastOk && noGiant && declOk && copyOk
    | _, _ => false
  | _ => false

end Mtg.Engine.BlbRulingTests.Part2
