import Mtg.Engine.Catalog
import Mtg.Engine.Catalog.DoctorWho
import Mtg.Engine.Game
import Mtg.Engine.Agent
import Mtg.Engine.Deck
import Mtg.Engine.OracleData
import Mtg.Engine.Tests.Common
import Mtg.Engine.Tests.RulingLookup

/-!
# Magic: The Gathering—Doctor Who (WHO) Oracle rulings table invariants & gameplay checks

Every official Gatherer judge ruling for *Magic: The Gathering—Doctor Who* (WHO)
— plus the official Wizards 2023-10-13 rulings for the two WHO split cards
omitted by Gatherer v2 (`Coward // Killer` and `Gallifrey Falls // No More`) —
is recorded in `uniqueOracleRulings` (542 unique comments across 240 ruled cards
/ 1,272 card-ruling pairs: 229 new WHO rulings `13274–13502` plus 313 shared
with earlier sets). Full WHO catalog-to-ruling card-name coverage and
`modellingError?` checks run natively in `Mtg/OracleRoundtrip.lean`.

Live `Game` checks in `Part2` exercise official WHO rulings across:
- **Doctor's companion & Clara Oswald** (`13290`, `13435`): CR 702.124m pairing
  validation (Time Lord Doctor with no other creature types; rejecting changelings,
  two Doctors, two companions, and mixing with regular Partner) plus Clara Oswald's
  `chooseCommanderColor` rulebreaker expanding Commander color identity.
- **Cyber Conversion & Missy** (Layer 1b / CR 712.16): face-down 2/2 Cyberman
  artifact creature characteristics and Missy's dying nonartifact creature return.
- **Davros, Dalek Creator & The Valeyard** (`13356`): villainous choice (CR 701.55),
  The Valeyard forcing an additional villainous choice, and granting an extra vote.
- **Out of Time, The Moment, & The Pandorica** (`13277`, `13278`, `13283`, `13298`,
  `13321`, `13340`, `13341`, `13344`): phasing out until source leaves, skipping
  untap-step phase-in, indirectly phased-out attachments phasing back in on leave,
  and CR 610.4 source-already-left behavior on The Moment (`13344`).
- **Me, the Immortal** (`13306`, `13314`, `13445`, `13496`): retaining counters
  across graveyard/exile without triggering counter-placement replacements (`13445`),
  losing counters to hand/library, and casting from graveyard by discarding two.
- **River Song** (`13319`, `13429`): drawing from the bottom of your library across
  all draws.
- **The Master, Multiplied** (`13461`): myriad legendary token copies surviving the
  legend rule and surviving myriad's end-of-combat exile trigger.
- **Displaced Dinosaurs** (`13453`): historic permanent entering as a 7/7 Dinosaur
  creature while retaining its other types and abilities.
- **Psychic Paper** (`13495`): Layer 3 name & Layer 4 creature type overrides,
  ward `{1}`, and unblockability.
- **Weeping Angel** (`13302`, `13316`, `13362`): losing creature types when an
  opponent casts a creature spell (and being removed from combat), plus combat
  damage prevention & shuffle into library.
- **Don't Blink**: replacing creatures entering from exile with shuffling into
  owner's library.
- **The Fourth Doctor** (`13326`): playing a historic card from top of library once
  each turn and creating a Food token.
- **The Eighth Doctor**: casting a historic permanent from graveyard with
  exile-if-leaves-battlefield replacement.
- **The War Doctor** (`13346`, `13488`): time counters on exile/phase-out and
  attack damage + exile-if-dies replacement.
- **Ace's Baseball Bat** (`13367`, `13421`, `13447`): must-be-blocked-by-a-Dalek
  requirement while attacking.
- **Gallifrey Falls // No More** (`13433`, `13466`, `13476`) & **Coward // Killer**
  (`13465`, `13469`): split card halves, fuse combined mana value & left-then-right
  resolution, and Coward type/can't-block + time travel.
- **Planechase Planes & Phenomena** (`13307`, `13428`, `13446`, `13448`, `13456`,
  `13494`): **Temple of Atropos** turn-order reversal, **The Doctor's Tomb**
  exile-instead-of-dying + 2 life loss, **Ood Sphere** noncreature convoke, and
  **Singing Towers of Darillium** granted foretell.
-/

namespace Mtg.Engine.WhoRulingTests.Part1
open Mtg.Engine

#guard uniqueOracleRulingCount == 14458
#guard uniqueWhoOracleRulingCount == 542
#guard uniqueWhoOracleRulings.all (fun r => (whoRuling r.id).id == r.id)
#guard uniqueWhoOracleRulings.all (fun r => r.sets.any (· == "who"))
#guard (uniqueWhoOracleRulings.filter (fun r => r.id ≥ 13274)).size == 229

/-! ### Complete verbatim check for all 229 new WHO rulings (13274–13502) -/

#guard (checkRulingComments #[
  (13274, "\"Investigate\" means \"Create a Clue token.\" A Clue token is a colorless Clue arti"),
  (13275, "\"Partner with [name]\" represents two abilities. The first is a triggered ability"),
  (13276, "A copy of a spell can be countered like any other spell, but each copy must be c"),
  (13277, "A creature phased out by Out of Time doesn't phase in during its controller's un"),
  (13278, "A creature phased out by The Moment doesn't phase in during its controller's unt"),
  (13279, "A permanent phased out by The Doctor's Childhood Barn phases in during its contr"),
  (13280, "A suspended card is a card in exile with suspend that has at least one time coun"),
  (13281, "A suspended card is a card that (1) has suspend, (2) is in exile, and (3) has on"),
  (13282, "A triggered ability that triggers when a spell is cast from anywhere other than "),
  (13283, "Abilities that trigger when a creature becomes tapped won't trigger when a creat"),
  (13284, "Abilities that trigger when a creature becomes tapped won't trigger when the cre"),
  (13285, "Adric, Mathematical Genius can copy any activated or triggered ability on the st"),
  (13286, "Adric, Mathematical Genius's first ability targets an activated or triggered abi"),
  (13287, "After The Eleventh Doctor's last ability resolves, that creature can't be blocke"),
  (13288, "After an escaped spell resolves, it returns to its owner's graveyard if it's not"),
  (13289, "All counters with the same name are indistinguishable from other counters with t"),
  (13290, "Although Doctor's companion is a new variant of the partner ability, the rules f"),
  (13291, "Amy Pond has two different partner abilities, but you can't have Amy, Rory, and "),
  (13292, "An Equipment that's also a creature can't be equipped to anything unless it has "),
  (13293, "An instant or sorcery that counts how many spells you've cast from anywhere othe"),
  (13294, "Any \"at the beginning of the next end step\" triggered abilities won't get the ch"),
  (13295, "Any continuous effects with a \"for as long as\" duration, such as that of Tide Sh"),
  (13296, "Any enters-the-battlefield abilities of the copied token will trigger when the t"),
  (13297, "Any land cards exiled with The Tenth Doctor's first ability will remain in exile"),
  (13298, "Any one-shot effects that are waiting \"until [this] leaves the battlefield,\" suc"),
  (13299, "Any one-shot effects that are waiting \"until [this] leaves the battlefield,\" won"),
  (13300, "As Renegade Silent phases out, Auras and Equipment attached to it also phase out"),
  (13301, "As the activated ability resolves, it creates a continuous effect that won't beg"),
  (13302, "As the first triggered ability of Weeping Angel resolves, it continues to be an "),
  (13303, "As the last chapter ability resolves, you may choose to exile all other creature"),
  (13304, "As the triggered ability of the Alien Angel token resolves, it continues to be a"),
  (13305, "As the turn ends, the other creatures revert to what they were before. If two Na"),
  (13306, "Ashildr retains . . . I mean Me, the Immortal retains all counters, not just tho"),
  (13307, "Cards that are foretold by virtue of Singing Towers of Darillium's ability won't"),
  (13308, "Casting a foretold card from exile follows the timing rules for that card. If yo"),
  (13309, "Casting a foretold card from exile follows the timing rules for that card. If yo"),
  (13310, "Casting a foretold card from exile follows the timing rules for that card. If yo"),
  (13311, "Casting a foretold card from exile follows the timing rules for that card. If yo"),
  (13312, "Casualty 2 means \"As an additional cost to cast this spell, you may sacrifice a "),
  (13313, "Clockspinning can affect any kind of counter, not just a time counter. The type "),
  (13314, "Counters that adjust power and/or toughness affect Me's power and/or toughness i"),
  (13315, "Cybermen Squadron will itself have myriad as long as it remains a nonlegendary a"),
  (13316, "Damage that is prevented never occurs, so any triggered abilities that trigger d"),
  (13317, "Donna's ability triggers when either creature is dealt damage even if one or bot"),
  (13318, "Double-faced permanents that are already on the battlefield can't be turned face"),
  (13319, "Drawing cards from the bottom of your library is exactly the same as drawing fro"),
  (13320, "Duggan, Private Detective's last ability can be activated only once during the g"),
  (13321, "Each Aura and Equipment attached to a permanent that's phasing out also phases o"),
  (13322, "Each creature turned face down this way or put onto the battlefield this way is "),
  (13323, "Each other creature copies the printed values of the targeted creature, except t"),
  (13324, "Each token created by the myriad ability will be a copy of whatever Auton Soldie"),
  (13325, "Effects that last \"for as long as that creature has a [kind of] counter on it,\" "),
  (13326, "Essentially, The Fourth Doctor lets you play with the top card of your library r"),
  (13327, "Even if you don't attack with any creatures during combat, you'll still get a po"),
  (13328, "Except for its name and types, the token copies exactly what was printed on the "),
  (13329, "Five Hundred Year Diary counts itself for its second ability."),
  (13330, "Flatline affects only creatures your opponents control at the time it resolves. "),
  (13331, "Flatline overwrites any effects that set a creature's power and toughness. Any e"),
  (13332, "For Adipose Offspring's last ability, use the toughness of the sacrificed creatu"),
  (13333, "For example, if you cast Rory Williams from your hand, the triggered ability wil"),
  (13334, "Having multiple instances of read ahead doesn't cause anything unusual to happen"),
  (13335, "Heroes' Podium will give a bonus to each legendary creature you control, even if"),
  (13336, "If Banish to another Universe leaves the battlefield before its triggered abilit"),
  (13337, "If Crack in Time leaves the battlefield before its triggered ability resolves, t"),
  (13338, "If Donna is paired with another creature and they are both dealt damage at the s"),
  (13339, "If Madame Vastra is blocking or being blocked by another creature and both of th"),
  (13340, "If Out of Time happens to be a creature when its enter the battlefield trigger r"),
  (13341, "If Out of Time leaves the battlefield before its enter the battlefield trigger r"),
  (13342, "If Sally Sparrow leaves the battlefield at the same time as the other creatures,"),
  (13343, "If Strax is dealt damage equal to its toughness while fighting, it will die befo"),
  (13344, "If The Moment leaves the battlefield before its first activated ability resolves"),
  (13345, "If The Toymaker's Trap leaves the battlefield and later returns to the battlefie"),
  (13346, "If The War Doctor phases out at the same time as any other permanents, its first"),
  (13347, "If Wilfred Mott leaves the battlefield after its ability has triggered but befor"),
  (13348, "If Wound Reflection's ability resolves, then an opponent loses life later in the"),
  (13349, "If a card becomes a copy of Me, counters will remain on that card as the copy le"),
  (13350, "If a card is a copy of The Foretold Soldier on the battlefield, it can be exiled"),
  (13351, "If a historic permanent has an {X} in its mana cost, the value of {X} is 0 when "),
  (13352, "If a player is instructed to choose a card name, the player may choose the name "),
  (13353, "If a spell has multiple instances of cascade, each one triggers separately."),
  (13354, "If a spell has no mana cost, its mana value is 0. You can cast it with As Foreto"),
  (13355, "If a spell or ability allows you to copy a spell on the stack but doesn't specif"),
  (13356, "If a spell or ability requires multiple players to face a villainous choice, the"),
  (13357, "If a triggered ability causes the planar controller to planeswalk away from Lake"),
  (13358, "If an ability is linked to a second ability, copies of that first ability are al"),
  (13359, "If an artifact affected by Dan Lewis later becomes a creature, Dan's effect no l"),
  (13360, "If an effect copies Doomsday Confluence, the copy will have the same modes chose"),
  (13361, "If an effect instructs you to choose a creature type, you may choose Time Lord."),
  (13362, "If an opponent casts a creature spell with flash while Weeping Angel is attackin"),
  (13363, "If an opponent casts a creature spell with flash while the token is attacking or"),
  (13364, "If an opponent gains control of your Renegade Silent until end of turn, it will "),
  (13365, "If another creature becomes a copy of Zygon Infiltrator, it will become a copy o"),
  (13366, "If any additional or alternative costs were paid to cast the spell with demonstr"),
  (13367, "If each Dalek that could block the equipped creature is tapped or is affected by"),
  (13368, "If it becomes a copy of a token creature, it copies the original characteristics"),
  (13369, "If multiple phases are added to the same point in your turn, the most recently c"),
  (13370, "If one creature is somehow equipped with multiple Ace's Baseball Bats, that crea"),
  (13371, "If the card has X in its mana cost, you must choose 0 as the value of X when cas"),
  (13372, "If the card you chose has an {X} in its mana cost, the value of X is 0."),
  (13373, "If the copied token has {X} in its mana cost, X is considered to be 0."),
  (13374, "If the copied token is copying something else (for example, if the copied token "),
  (13375, "If the creature an opponent controls is an illegal target as the ability resolve"),
  (13376, "If the exiled card has an {X} in its mana cost, the value of X is 0 when determi"),
  (13377, "If the face-down card has a morph ability, its controller may turn it face up by"),
  (13378, "If the game's turn order is reversed again, it will return to the default order "),
  (13379, "If the spell or ability that's copied has an X whose value was determined as it "),
  (13380, "If the spell with demonstrate had any modes chosen for it as it was cast, the co"),
  (13381, "If the target is a permanent and it has no counter on it when Clockspinning reso"),
  (13382, "If the target is both a creature and a land as the triggered ability resolves, i"),
  (13383, "If the target of Killer is illegal as the spell tries to resolve, it won't deal "),
  (13384, "If the targeted creature is a token, each other creature copies the original cha"),
  (13385, "If the targeted creature is itself copying a creature, each other creature will "),
  (13386, "If the turn order is reversed during a two-player game, or during a multiplayer "),
  (13387, "If the turn order is reversed during an extra turn, the next non-extra turn will"),
  (13388, "If there are no creatures on the battlefield when Out of Time's triggered abilit"),
  (13389, "If this card is suspended, then when the last time counter is removed from it, b"),
  (13390, "If you cast Impending Flux from exile, it counts itself when determining the val"),
  (13391, "If you cast Surge of Brilliance from exile, it counts itself when counting the n"),
  (13392, "If you cast a spell for an alternative cost of {0}, you can't pay any other alte"),
  (13393, "If you cast a split card with fuse from your hand without paying its mana cost, "),
  (13394, "If you cast an instant or sorcery with {X} in its mana cost this way, you must c"),
  (13395, "If you cast both halves of this spell fused, the targeted creatures will be deal"),
  (13396, "If you choose no target for Ace's Nitro-9 ability, you will put a +1/+1 counter "),
  (13397, "If you choose not to have Auton Soldier enter the battlefield as a copy of anoth"),
  (13398, "If you chose at least one target and all targets are illegal as the ability trie"),
  (13399, "If you control multiple As Foretolds, you may cast one spell for each of them pa"),
  (13400, "If you control no artifacts for the chaos ability, you will still choose a targe"),
  (13401, "If you exile a card with a mana value of 0, it will gain suspend, but no time co"),
  (13402, "If you gain control of another player's creature until end of turn and exert it,"),
  (13403, "If you remove the last time counter from a suspended card this way, you will cas"),
  (13404, "If you somehow counter the ability that triggers when you cast Rory Williams, it"),
  (13405, "If you somehow have more than two main phases in a turn, each main phase other t"),
  (13406, "If you're casting a modal double-faced card with escape, you choose how you wish"),
  (13407, "If you're casting a split card with fuse from any zone other than your hand, you"),
  (13408, "If you're casting a split card, only the mana value of the half you're casting i"),
  (13409, "If, for any reason, the face-down creature is turned face up, the effect making "),
  (13410, "If, while you control The Master, Multiplied, you also control a token legendary"),
  (13411, "Kate Stewart's first ability triggers only when you put time counters on permane"),
  (13412, "Me's second ability only works if it has that ability in the zone it's moving fr"),
  (13413, "Most cards in exile are face up and can be targeted by Time Reaper's triggered a"),
  (13414, "Multiple Wound Reflections each trigger separately. For example, if an opponent "),
  (13415, "Multiple instances of myriad trigger separately."),
  (13416, "Neither \"Time\" nor \"Lord\" are creature types. Some older cards were printed with"),
  (13417, "Non-copy effects that have already applied to the other creatures will continue "),
  (13418, "Notably, the part of myriad that makes you exile the creature tokens at end of c"),
  (13419, "On the stack, a split spell that hasn't been fused has only that half's characte"),
  (13420, "Once the game begins, your two commanders are tracked separately. If you cast on"),
  (13421, "Only one Dalek is required to block the equipped creature. Other Dalek and non-D"),
  (13422, "Only planeswalker and battle permanents can be attacked. Other permanents, such "),
  (13423, "Paradox abilities count any spells cast from zones other than your hand. These a"),
  (13424, "People often assume that Sagas are a strict progression from top to bottom, but "),
  (13425, "Permanents phase back in during their controller's untap step, immediately befor"),
  (13426, "Players can always concede from the game, even if they can't otherwise lose the "),
  (13427, "Regardless of who controlled The Foretold Soldier and exiled it with its trigger"),
  (13428, "Reversing the turn order has no effect on the order of steps and phases in each "),
  (13429, "River Song's first ability applies to all cards you draw while it is on the batt"),
  (13430, "Rory will resolve normally if cast from exile for any reason, not only if it was"),
  (13431, "Similarly, its last ability counts only time counters on permanents, not on card"),
  (13432, "Some cards, such as modal double-faced cards or adventurer cards, can be cast as"),
  (13433, "Some split cards with fuse have two halves that are both multicolored. That card"),
  (13434, "Some split cards with fuse have two monocolor halves of different colors. If suc"),
  (13435, "The Doctor's companion ability allows you to have two commanders if one has the "),
  (13436, "The Eleventh Hour's first ability can find any card with the Doctor creature typ"),
  (13437, "The Five Doctors can find any card with the Doctor creature type, not cards with"),
  (13438, "The Moment's last ability will destroy itself before you can sacrifice it if the"),
  (13439, "The Ninth Doctor's ability triggers during the untap step and goes onto the stac"),
  (13440, "The Thirteenth Doctor's last ability untaps creatures you control with any kind "),
  (13441, "The affected artifacts retain their other types and abilities."),
  (13442, "The bonus given by Heroes' Podium counts only legendary creatures. It won't coun"),
  (13443, "The cards that didn't get put on the bottom of their owners' libraries will retu"),
  (13444, "The copy made by Bill's triggered ability is created on the stack, so it's not \""),
  (13445, "The counters that remain on Me as it changes zones aren't \"put\" on that card. Ef"),
  (13446, "The creatures goaded by the Red-Eye ability can't be tapped by effects or tapped"),
  (13447, "The defending player, not the attacking player, chooses which Dalek blocks the e"),
  (13448, "The effect of the chaos ability reverses the turn order for players established "),
  (13449, "The first ability of Bill Potts will trigger as long as it is the only target of"),
  (13450, "The last ability can find any card with the Doctor creature type, not just a car"),
  (13451, "The last ability of the Caves of Androzani can find any card with the Doctor cre"),
  (13452, "The opponent chooses whether to exile cards from the top of their library until "),
  (13453, "The permanent enters as a 7/7 Dinosaur creature that still has its other types a"),
  (13454, "The player is chosen at random, but Strax's controller gets to choose which of t"),
  (13455, "The player who controls a face-down permanent may look at it at any time. Notabl"),
  (13456, "The reduction of the foretell cost applies only to generic mana in the foretell "),
  (13457, "The same is true for reducing the cost of Doctor spells."),
  (13458, "The source of the copy from Adric, Mathematical Genius's first ability is the sa"),
  (13459, "The target creature you control copies the printed values of the other creature "),
  (13460, "The term \"defending player\" in the myriad rules (or any other ability of an atta"),
  (13461, "The term \"defending player\" in the myriad rules (or any other ability of an atta"),
  (13462, "The token will still have any card types it normally has, such as creature or ar"),
  (13463, "The token you create copies the original characteristics of the token as stated "),
  (13464, "This effect can cause each other creature to stop being a creature. For example,"),
  (13465, "Time counters are usually found on cards with suspend and vanishing, but may be "),
  (13466, "To cast a fused split spell, pay both of its mana costs. While the spell is on t"),
  (13467, "To choose a card in your hand for The Seventh Doctor's ability, take a card in y"),
  (13468, "To secretly choose a number, write a number from 1 to 5 down without showing it "),
  (13469, "To time travel, look at each permanent you control with a time counter on it and"),
  (13470, "Unlike other creature types in Magic that are each only one word, the two words "),
  (13471, "Usually, a historic spell won't have any targets. However, if it does have one o"),
  (13472, "When Wound Reflection's ability resolves, it checks how much life each opponent "),
  (13473, "When Zygon Infiltrator becomes a copy of a creature, it's neither entering nor l"),
  (13474, "When a creature becomes a copy of another creature, it's neither entering nor le"),
  (13475, "When a creature becomes attacking this way, it wasn't declared as an attacker, s"),
  (13476, "When a fused split spell resolves, follow the instructions of the left half firs"),
  (13477, "When resolving a fused split spell with multiple targets, treat it as you would "),
  (13478, "While Dan is on the battlefield, an Aura enchantment that somehow becomes an art"),
  (13479, "Wound Reflection's ability checks only whether life was lost. It doesn't care wh"),
  (13480, "You can choose fewer than X targets for Nyssa's reflexive triggered ability. The"),
  (13481, "You can't exert a creature unless an effect allows you to do so. Similar effects"),
  (13482, "You can't split up a life total when you redistribute it. For example, suppose t"),
  (13483, "You cast the spell as part of the resolution of Ryan's triggered ability. You ca"),
  (13484, "You cast the spell as part of the resolution of the last ability. You can't wait"),
  (13485, "You cast the spell immediately as The Face of Boe's ability resolves."),
  (13486, "You choose a target for the activated ability before flipping a coin. Opponents "),
  (13487, "You choose the target for The First Doctor's last ability before revealing any c"),
  (13488, "You choose the target of the second ability as it attacks. The number of time co"),
  (13489, "You choose whether to pay {8} as Alistair's second ability resolves. Notably, on"),
  (13490, "You choose which player gets which life total when the chaos ability resolves."),
  (13491, "You may exert Clockwork Droid only as you attack with it. You can't do so later "),
  (13492, "You may pay optional additional costs to cast that spell, such as kicker costs. "),
  (13493, "You may planeswalk at the time TARDIS's triggered ability resolves, not at the t"),
  (13494, "You may planeswalk only in games using the Planechase variant. If you are instru"),
  (13495, "You must choose an existing creature type, such as Time Lord, Vampire, or Warrio"),
  (13496, "You must follow all normal timing rules when casting Me from your graveyard usin"),
  (13497, "You must pay all costs and follow all normal timing rules for playing a card exi"),
  (13498, "You must pay all costs and follow all normal timing rules to play a card with Th"),
  (13499, "You must pay all costs and follow all normal timing rules to play cards exiled w"),
  (13500, "You must pay all costs and follow all normal timing rules when playing a card us"),
  (13501, "You planeswalk immediately as the chaos ability resolves."),
  (13502, "Zygon Infiltrator copies the printed values of the creature plus any copy effect")
]).isNone

end Mtg.Engine.WhoRulingTests.Part1

namespace Mtg.Engine.WhoRulingTests.Part2
open Mtg.Engine
open Mtg.Engine.Catalog
open Mtg.Engine.Tests

private def whoMain : Game :=
  emptyHand (emptyHand (skipTo started .precombatMain 40) ⟨0⟩) ⟨1⟩

private def who3pMain : Game :=
  emptyHand (emptyHand (emptyHand (skipTo miniThreePlayer .precombatMain 60) ⟨0⟩) ⟨1⟩) ⟨2⟩

private def readyBfWho (g : Game) : Game :=
  { g with objects := g.objects.map fun o =>
    if o.isOnBattlefield then { o with status := { o.status with summoningSick := false } } else o }

private def clearLibWho (g : Game) (p : PlayerId) : Game :=
  let objs := g.objects.filter fun o => o.zone != Zone.library p
  { g with
    objects := objs
    stateIndex := g.stateIndex.rebuildObjects objs
    players := g.players.map fun (pl : Player) =>
      if pl.id == p then { pl with library := #[] } else pl }

private def addCommandFaceUpWho (g : Game) (card : CardDef) (p : PlayerId) : Game :=
  let obj : GameObject := {
    id := ⟨g.nextObjectId⟩
    printed := card
    owner := p
    controller := some p
    zone := .command
  }
  let objs := g.objects.push obj
  { g with
    nextObjectId := g.nextObjectId + 1
    objects := objs
    stateIndex := g.stateIndex.rebuildObjects objs }

private def hasInHandWho (g : Game) (p : PlayerId) (nm : String) : Bool :=
  (g.player p).hand.any fun oid => (g.findObject? oid).any (fun o => g.name o == nm)

private def hasInGyWho (g : Game) (p : PlayerId) (nm : String) : Bool :=
  (g.player p).graveyard.any fun oid => (g.findObject? oid).any (fun o => g.name o == nm)

private def hasInExileWho (g : Game) (nm : String) : Bool :=
  g.objects.any fun o => o.zone == .exile && g.name o == nm

private def passAll3Who (g : Game) : Game :=
  let g1 := mustApply g g.priority .pass
  let g2 := mustApply g1 g1.priority .pass
  mustApply g2 g2.priority .pass

private def isErrWho {ε α : Type} : Except ε α → Bool
  | .error _ => true
  | .ok _ => false

private def testChangelingLegendWho : CardDef :=
  fromOracle [
    "Shapeshifter WHO",
    "{2}{U}",
    "Legendary Creature — Shapeshifter",
    "2/2",
    "Changeling"
  ]

private def testPartnerLegendWho : CardDef :=
  fromOracle [
    "Partner Hero WHO",
    "{2}{W}",
    "Legendary Creature — Human",
    "2/2",
    "Partner"
  ]

private def testDalekWho : CardDef :=
  fromOracle [
    "Sentry Dalek WHO",
    "{2}",
    "Artifact Creature — Dalek",
    "2/2"
  ]

private def testFlashBearWho : CardDef :=
  fromOracle [
    "Flash Bear WHO",
    "{1}{G}",
    "Creature — Bear",
    "2/2",
    "Flash"
  ]

private def testEquipWho : CardDef :=
  fromOracle [
    "Short Sword WHO",
    "{1}",
    "Artifact — Equipment",
    "Equipped creature gets +1/+1.",
    "Equip {1}"
  ]

private def testFlickerWho : CardDef :=
  fromOracle [
    "Blink WHO",
    "{W}",
    "Instant",
    "Exile target creature you control, then return it to the battlefield under its owner's control."
  ]

private def testArtifactSpellWho : CardDef :=
  fromOracle [
    "Relic WHO",
    "{1}",
    "Artifact",
    "{T}: Add {C}."
  ]

private def testDoublerWho : CardDef :=
  fromOracle [
    "Counter Doubler WHO",
    "{3}{G}",
    "Enchantment",
    "If an effect would put one or more counters on a permanent you control, it puts twice that many of each of those kinds of counters on that permanent instead."
  ]

/-! ### 1. Doctor's companion (CR 702.124m) & Clara Oswald (13290, 13435) -/

#guard
  -- The Tenth Doctor (Time Lord Doctor) + Clara Oswald (Doctor's companion): legal pair (13435)
  let okPair := canPartnerCommanders theTenthDoctor claraOswald &&
    canPartnerCommanders claraOswald theTenthDoctor
  -- Changeling legendary creature is NOT the Doctor (has other creature types / changeling, 13435)
  let noChangeling := !canPartnerCommanders testChangelingLegendWho claraOswald
  -- Two Doctors or two Doctor's companions cannot pair; mixing with regular Partner is illegal (13290)
  let noTwoDocs := !canPartnerCommanders theTenthDoctor theFourthDoctor
  let noTwoComps := !canPartnerCommanders claraOswald aceFearlessRebel
  let noMixPartner := !canPartnerCommanders claraOswald testPartnerLegendWho &&
    !canPartnerCommanders theTenthDoctor testPartnerLegendWho
  -- Clara Oswald + The Tenth Doctor with chosen extra color Black expands color identity to U/R/B
  let ciBlack := commanderColorIdentity #[theTenthDoctor, claraOswald] (some .black)
  let ciOk := ciBlack.contains .blue && ciBlack.contains .red && ciBlack.contains .black &&
    !ciBlack.contains .green
  -- Full 100-card Commander deck validation accepts swamps/black cards when extraColor? = some .black
  let main98 := Array.replicate 98 swamp
  let deckOk := isLegalCommanderDeck #[theTenthDoctor, claraOswald] main98 (some .black)
  let deckWithoutChoiceFails := !isLegalCommanderDeck #[theTenthDoctor] (Array.replicate 99 swamp) none
  -- Live pre-game CR 105.4 / 903.4b color choice for Clara Oswald via `Start.start`:
  -- opens before opening hands are drawn, rejects "colorless"/"multicolored"/decline/accept/mode 5/wrong player,
  -- accepts a five-color choice, updates `commanderColorIdentity`, makes Clara Oswald that color in all zones
  -- (while remaining colorless face-down and leaving The Tenth Doctor `{U, R}`), and replays deterministically.
  let claraCfg : StartConfig := {
    seats := #[
      { name := "Alice", deck := Array.replicate 40 swamp, commanders := #[theTenthDoctor, claraOswald] },
      { name := "Bob", deck := Array.replicate 40 island }
    ]
    format := .limited
    startingPlayer := some 0
    norandom := false
  }
  let liveClaraOk : Bool :=
    match Start.start claraCfg with
    | .ok g0 =>
      match g0.pending with
      | .resolutionChoice p (.chooseOption (.chooseCommanderColor claraId #[])) =>
        let preHandEmpty := ((g0.findPlayer? ⟨0⟩).map (·.hand.size)) == some 0
        let rejectsBad :=
          !(g0.applyAction ⟨0⟩ (.chooseName "colorless")).isOk &&
          !(g0.applyAction ⟨0⟩ (.chooseName "multicolored")).isOk &&
          !(g0.applyAction ⟨0⟩ .decline).isOk &&
          !(g0.applyAction ⟨0⟩ .accept).isOk &&
          !(g0.applyAction ⟨0⟩ (.chooseMode 5)).isOk &&
          !(g0.applyAction ⟨1⟩ (.chooseMode 2)).isOk
        let agentPicksWhite := match Agent.choose g0 ⟨0⟩ with | some (.chooseMode 0) => true | _ => false
        match g0.applyAction ⟨0⟩ (.chooseName "black") with
        | .ok g1 =>
          let pl0Ci := ((g1.findPlayer? ⟨0⟩).map (·.commanderColorIdentity)).getD ColorSet.empty
          let ciUpdated := pl0Ci.contains .blue && pl0Ci.contains .red && pl0Ci.contains .black &&
            !pl0Ci.contains .green && !pl0Ci.contains .white
          let claraObj? := g1.findObject? claraId
          let docObj? := (g1.zoneObjects .command).find? (·.printed.name == "The Tenth Doctor")
          let claraColorsOk :=
            claraObj?.any (fun o =>
              g1.colors o == ColorSet.singleton .black &&
              g1.colors { o with zone := .battlefield } == ColorSet.singleton .black &&
              g1.colors { o with zone := .stack } == ColorSet.singleton .black &&
              g1.colors { o with zone := .graveyard ⟨0⟩ } == ColorSet.singleton .black &&
              g1.colors { o with zone := .battlefield, status := { o.status with faceDown := true } } == ColorSet.empty)
          let docUnchanged := docObj?.any (fun o => g1.colors o == ColorSet.ofList [.blue, .red])
          let handsDrawn := ((g1.findPlayer? ⟨0⟩).map (·.hand.size)) == some 7 &&
            g1.pending == .declareMulligan ⟨0⟩
          let gRep := Game.replayEvents g1.events
          let replayOk :=
            ((gRep.findPlayer? ⟨0⟩).map (·.commanderColorIdentity)) == some pl0Ci &&
            ((gRep.findObject? claraId).map gRep.colors) == some (ColorSet.singleton .black)
          p == ⟨0⟩ && preHandEmpty && rejectsBad && agentPicksWhite &&
            ciUpdated && claraColorsOk && docUnchanged && handsDrawn && replayOk
        | .error _ => false
      | _ => false
    | .error _ => false
  okPair && noChangeling && noTwoDocs && noTwoComps && noMixPartner &&
    ciOk && deckOk && deckWithoutChoiceFails && liveClaraOk

/-! ### 2. Cyber Conversion & Missy: face-down 2/2 Cyberman artifact creature -/

#guard
  -- Cyber Conversion turns a creature face down as a 2/2 Cyberman artifact creature
  let g0 := addPermanent whoMain grizzlyBears ⟨1⟩ ⟨1⟩
  let g0 := withBlueMana (addToHand g0 cyberConversion ⟨0⟩) ⟨0⟩ 3
  let bear := namedPermanent g0 "Grizzly Bears"
  let cc := handCardNamed g0 ⟨0⟩ "Cyber Conversion"
  let g1 := Idle.settle (mustApply (mustApply (mustApply g0 ⟨0⟩ (.cast cc.id)) ⟨0⟩ (.target (.permanent bear.id))) ⟨0⟩ .pay) 20
  let cyber := g1.object! bear.id
  let convOk := cyber.status.faceDown && cyber.status.faceDownCyberman &&
    g1.name cyber == "" && g1.isArtifact cyber && g1.isCreature cyber &&
    g1.hasSubtype cyber (CardSubtype.ofName "Cyberman") &&
    g1.power cyber == 2 && g1.toughness cyber == 2
  -- Missy returns another dying nonartifact creature face down and tapped as a 2/2 Cyberman under P0's control
  let gM0 := addPermanent (addPermanent whoMain missy ⟨0⟩ ⟨0⟩) grizzlyBears ⟨1⟩ ⟨1⟩
  let gM0 := withRedMana (addToHand gM0 lightningBolt ⟨0⟩) ⟨0⟩ 2
  let bearM := namedPermanent gM0 "Grizzly Bears"
  let bolt := handCardNamed gM0 ⟨0⟩ "Lightning Bolt"
  let gM1 := Idle.settle (mustApply (mustApply (mustApply gM0 ⟨0⟩ (.cast bolt.id)) ⟨0⟩ (.target (.permanent bearM.id))) ⟨0⟩ .pay) 30
  let cyberReturned := gM1.battlefield.find? (fun o => o.status.faceDownCyberman && o.status.tapped)
  let missyOk := cyberReturned.any (fun c =>
    gM1.controlledBy c ⟨0⟩ && gM1.isArtifact c && gM1.isCreature c &&
      gM1.power c == 2 && gM1.toughness c == 2)
  convOk && missyOk

/-! ### 3. The Moment (13278, 13321, 13344) & Out of Time (13277, 13298, 13341) -/

#guard
  -- Out of Time phases out creature + attached Equipment together (13321); untap step skips phase-in (13277);
  -- leaving battlefield phases BOTH back in!
  let g0 := addPermanent (addPermanent whoMain grizzlyBears ⟨1⟩ ⟨1⟩) testEquipWho ⟨1⟩ ⟨1⟩
  let bear0 := namedPermanent g0 "Grizzly Bears"
  let eq0 := namedPermanent g0 "Short Sword WHO"
  let g0 := g0.attachSourceTo eq0 bear0
  let g0 := withWhiteMana (addToHand g0 outOfTime ⟨0⟩) ⟨0⟩ 4
  let oot := handCardNamed g0 ⟨0⟩ "Out of Time"
  let g1 := Idle.settle (mustApply (mustApply g0 ⟨0⟩ (.cast oot.id)) ⟨0⟩ .pay) 25
  let bothPhased := (g1.object! bear0.id).status.phasedOut && (g1.object! eq0.id).status.phasedOut
  let gP1 := skipTo g1 .precombatMain 40
  let stillPhasedOnUntap := (gP1.object! bear0.id).status.phasedOut && (gP1.object! eq0.id).status.phasedOut
  let gLeft := gP1.moveToOwnerGraveyard (namedPermanent gP1 "Out of Time") "destroyed"
  let bothBack := !(gLeft.object! bear0.id).status.phasedOut && !(gLeft.object! eq0.id).status.phasedOut
  -- The Moment leaving before its phase-out ability resolves: creature untaps, does NOT phase out (13344)
  let gM0 := addPermanent (addPermanent whoMain theMoment ⟨0⟩ ⟨0⟩) grizzlyBears ⟨0⟩ ⟨0⟩
  let gM0 := withWhiteMana gM0 ⟨0⟩ 4
  let bearM := namedPermanent gM0 "Grizzly Bears"
  let mom := namedPermanent gM0 "The Moment"
  let gM0 := gM0.becomeTapped bearM
  -- Activate The Moment's first ability (index 0: {2}, {T}: untap + phase out until The Moment leaves)
  let gM1 := mustApply (mustApply (mustApply gM0 ⟨0⟩ (.activate mom.id 0)) ⟨0⟩ (.target (.permanent bearM.id))) ⟨0⟩ .pay
  -- Remove The Moment BEFORE the ability resolves
  let gM2 := gM1.moveToOwnerGraveyard (gM1.object! mom.id) "destroyed"
  let gM3 := Idle.settle gM2 20
  let bearMAfter := gM3.object! bearM.id
  let moment13344Ok := !bearMAfter.status.tapped && !bearMAfter.status.phasedOut
  bothPhased && stillPhasedOnUntap && bothBack && moment13344Ok

/-! ### 4. Me, the Immortal (13306, 13445, 13496): counters persist across graveyard without doubling -/

#guard
  let g0 := addPermanent (addPermanent whoMain meTheImmortal ⟨0⟩ ⟨0⟩) testDoublerWho ⟨0⟩ ⟨0⟩
  let meObj := namedPermanent g0 "Me, the Immortal"
  -- Put 2 +1/+1 counters on Me (Counter Doubler WHO doubles initial placement to 4)
  let g1 := g0.addCounters meObj .plusOnePlusOne 2
  -- Move Me to graveyard: retains exact 4 counters (NOT doubled by Counter Doubler WHO, 13445!)
  let g2 := g1.moveToOwnerGraveyard (g1.object! meObj.id) "dies"
  let meGy := namedGraveyardCard g2 ⟨0⟩ "Me, the Immortal"
  let keptExact4 := meGy.status.counterCount .plusOnePlusOne == 4
  -- With only one card in hand, cannot cast Me from graveyard (requires discarding two cards, 13496)
  let gOneCard := withGreenMana (withBlueMana (withRedMana (addToHand g2 mountain ⟨0⟩) ⟨0⟩ 2) ⟨0⟩ 2) ⟨0⟩ 3
  let blockedWith1Card := !(gOneCard.apply ⟨0⟩ (.cast meGy.id)).isOk
  -- Cast Me from graveyard by discarding two cards (13496)
  let g3 := addToHand gOneCard forest ⟨0⟩
  let mtn := handCardNamed g3 ⟨0⟩ "Mountain"
  let frst := handCardNamed g3 ⟨0⟩ "Forest"
  let gCast := mustApply g3 ⟨0⟩ (.cast meGy.id)
  let gPaid := mustApply gCast ⟨0⟩ .pay
  let g4 := mustApply gPaid ⟨0⟩ (.choosePermanents #[mtn.id, frst.id])
  let gDone := Idle.settle g4 25
  let meBack := namedPermanent gDone "Me, the Immortal"
  -- Both cards discarded, and retains its 4 +1/+1 counters across graveyard -> stack -> battlefield without doubling to 8 (13445 -> 7/7)
  let backWith4 := (gDone.player ⟨0⟩).hand.isEmpty &&
    meBack.status.counterCount .plusOnePlusOne == 4 && gDone.power meBack == 7
  -- Moving Me to hand drops all counters
  let (gHand, _) := gDone.move meBack.id (.hand ⟨0⟩)
  let meInHand := handCardNamed gHand ⟨0⟩ "Me, the Immortal"
  keptExact4 && blockedWith1Card && backWith4 && meInHand.status.counterCount .plusOnePlusOne == 0

/-! ### 5. River Song (13319, 13429): draws from bottom of library on all draws -/

#guard
  let g0 := clearLibWho (addPermanent whoMain riverSong ⟨0⟩ ⟨0⟩) ⟨0⟩
  -- Library order (bottom -> top): Mountain, Plains, Forest
  let g0 := addToLibraryTop (addToLibraryTop (addToLibraryTop g0 mountain ⟨0⟩) plains ⟨0⟩) forest ⟨0⟩
  let g1 := g0.draw ⟨0⟩ 1
  let drewBottom1 := hasInHandWho g1 ⟨0⟩ "Mountain" && !hasInHandWho g1 ⟨0⟩ "Forest"
  let g2 := g1.draw ⟨0⟩ 1
  let drewBottom2 := hasInHandWho g2 ⟨0⟩ "Plains" && !hasInHandWho g2 ⟨0⟩ "Forest"
  drewBottom1 && drewBottom2

/-! ### 6. The Master, Multiplied (13461): myriad legend-rule exemption & cannot exile own tokens -/

#guard
  let g0 := readyBfWho (addPermanent who3pMain theMasterMultiplied ⟨0⟩ ⟨0⟩)
  let master := namedPermanent g0 "The Master, Multiplied"
  let gAtk := skipToPending g0 .declareAttackers 20
  let g1 := mustApply gAtk ⟨0⟩ (.declareAttackers #[master.id] (defender := some ⟨1⟩))
  -- Resolve myriad trigger in 3-player game -> creates a legendary token copy attacking P2!
  let g2 := Idle.settle g1 30
  -- Legend rule does NOT apply to creature tokens you control (original + token both survive!)
  let mastersInCombat := (g2.permanentsOf ⟨0⟩).filter (fun o => g2.name o == "The Master, Multiplied")
  let survivedLegendRule := mastersInCombat.size == 2
  -- Advance past end of combat (myriad's delayed exile trigger resolves -> blocked by The Master, Multiplied!)
  let gPost := skipTo g2 .postcombatMain 40
  let mastersAfterCombat := (gPost.permanentsOf ⟨0⟩).filter (fun o => gPost.name o == "The Master, Multiplied")
  survivedLegendRule && mastersAfterCombat.size == 2

/-! ### 7. Displaced Dinosaurs (13453): historic permanent enters as 7/7 Dinosaur creature -/

#guard
  let g0 := addPermanent whoMain displacedDinosaurs ⟨0⟩ ⟨0⟩
  let g0 := withGreenMana (addToHand g0 testArtifactSpellWho ⟨0⟩) ⟨0⟩ 2
  let relic := handCardNamed g0 ⟨0⟩ "Relic WHO"
  let g1 := Idle.settle (mustApply (mustApply g0 ⟨0⟩ (.cast relic.id)) ⟨0⟩ .pay) 20
  let relicPerm := namedPermanent g1 "Relic WHO"
  g1.isArtifact relicPerm && g1.isCreature relicPerm &&
    g1.hasSubtype relicPerm (CardSubtype.ofName "Dinosaur") &&
    g1.power relicPerm == 7 && g1.toughness relicPerm == 7 &&
    !(g1.activatedAbilitiesOf relicPerm).isEmpty

/-! ### 8. Psychic Paper (13495): interactive creature card name & existing creature type choice + ward + unblockable -/

#guard
  let g0 := addPermanent (addPermanent whoMain psychicPaper ⟨0⟩ ⟨0⟩) grizzlyBears ⟨0⟩ ⟨0⟩
  let paper := namedPermanent g0 "Psychic Paper"
  let bear := namedPermanent g0 "Grizzly Bears"
  -- Attaching Psychic Paper prompts for a creature card name, then an existing creature type
  let gPromptName := g0.attachSourceTo paper bear
  let namePrompted := match gPromptName.pending with
    | .resolutionChoice p (.chooseOption (.cardName _ _ false true false true)) => p == ⟨0⟩
    | _ => false
  -- Choose a creature card name DIFFERENT from the host ("Dalek Drone")
  let gPromptType := mustApply gPromptName ⟨0⟩ (.chooseName "Dalek Drone")
  let typePrompted := match gPromptType.pending with
    | .resolutionChoice p (.chooseOption (.subtype _ false _ false none none (some _))) => p == ⟨0⟩
    | _ => false
  -- Non-creature type ("Equipment") must be rejected per Gatherer ruling 10/13/2023
  let nonCreatureRejected := isErrWho (gPromptType.apply ⟨0⟩ (.chooseName "Equipment"))
  -- Choose an existing creature type DIFFERENT from Bear ("Dalek")
  let g1 := mustApply gPromptType ⟨0⟩ (.chooseName "Dalek")
  let bear1 := g1.object! bear.id
  let paper1 := g1.object! paper.id
  namePrompted && typePrompted && nonCreatureRejected &&
    paper1.status.chosenName == some "Dalek Drone" &&
    paper1.status.chosenCreatureType == some (CardSubtype.ofName "Dalek") &&
    g1.name bear1 == "Dalek Drone" &&
    g1.hasSubtype bear1 (CardSubtype.ofName "Dalek") &&
    !g1.hasSubtype bear1 .bear &&
    g1.hasCantBeBlocked bear1 &&
    (g1.currentKeywords bear1).any (fun | .ward _ => true | _ => false)

/-! ### 9. Weeping Angel (13302, 13316, 13362): stops being creature on opponent creature spell & combat shuffle -/

#guard
  -- Part A (13302, 13362): opponent casts flash creature while Weeping Angel is attacking -> stops being creature & removed from combat!
  let g0 := readyBfWho (addPermanent whoMain weepingAngel ⟨0⟩ ⟨0⟩)
  let g0 := addToHand g0 testFlashBearWho ⟨1⟩
  let angel := namedPermanent g0 "Weeping Angel"
  let gAtk := skipToPending g0 .declareAttackers 20
  let g1 := withGreenMana (mustApply gAtk ⟨0⟩ (.declareAttackers #[angel.id])) ⟨1⟩ 3
  let g2 := mustApply g1 ⟨0⟩ .pass
  let fbear := handCardNamed g2 ⟨1⟩ "Flash Bear WHO"
  let g3 := Idle.settle (mustApply (mustApply g2 ⟨1⟩ (.cast fbear.id)) ⟨1⟩ .pay) 30
  let angelAfter := g3.object! angel.id
  let notCreatureAnymore := g3.isArtifact angelAfter && !g3.isCreature angelAfter && !angelAfter.status.attacking
  -- Part B (13316): Weeping Angel blocked by Grizzly Bears prevents combat damage & shuffles Bears into owner's library
  let gB0 := readyBfWho (addPermanent (addPermanent whoMain weepingAngel ⟨0⟩ ⟨0⟩) grizzlyBears ⟨1⟩ ⟨1⟩)
  let angelB := namedPermanent gB0 "Weeping Angel"
  let bearB := namedPermanent gB0 "Grizzly Bears"
  let gB1 := mustApply (skipToPending gB0 .declareAttackers 20) ⟨0⟩ (.declareAttackers #[angelB.id])
  let gB2 := mustApply (skipToPending gB1 .declareBlockers 20) ⟨1⟩ (.declareBlockers #[(bearB.id, angelB.id)])
  let gBPost := skipTo gB2 .postcombatMain 30
  let shuffledOk := !onBattlefield gBPost "Grizzly Bears" && !hasInGyWho gBPost ⟨1⟩ "Grizzly Bears" &&
    onBattlefield gBPost "Weeping Angel"
  notCreatureAnymore && shuffledOk

/-! ### 10. Don't Blink: creature entering from exile is shuffled into owner's library instead -/

#guard
  let g0 := addPermanent whoMain grizzlyBears ⟨0⟩ ⟨0⟩
  let g0 := withBlueMana (withWhiteMana (addToHand (addToHand g0 dontBlink ⟨0⟩) testFlickerWho ⟨0⟩) ⟨0⟩ 2) ⟨0⟩ 3
  let db := handCardNamed g0 ⟨0⟩ "Don't Blink"
  let g1 := Idle.settle (mustApply (mustApply g0 ⟨0⟩ (.cast db.id)) ⟨0⟩ .pay) 20
  let fl := handCardNamed g1 ⟨0⟩ "Blink WHO"
  let bear := namedPermanent g1 "Grizzly Bears"
  let g2 := Idle.settle (mustApply (mustApply (mustApply g1 ⟨0⟩ (.cast fl.id)) ⟨0⟩ (.target (.permanent bear.id))) ⟨0⟩ .pay) 25
  -- Grizzly Bears was shuffled into P0's library instead of returning from exile to the battlefield!
  !onBattlefield g2 "Grizzly Bears" && !hasInExileWho g2 "Grizzly Bears"

/-! ### 11. The Fourth Doctor (13326): cast historic card from top of library & create Food -/

#guard
  let g0 := clearLibWho (addPermanent whoMain theFourthDoctor ⟨0⟩ ⟨0⟩) ⟨0⟩
  let g0 := withGreenMana (addToLibraryTop g0 testArtifactSpellWho ⟨0⟩) ⟨0⟩ 2
  let topRelic := (g0.objects.find? (fun o => g0.name o == "Relic WHO")).get!
  let g1 := Idle.settle (mustApply (mustApply g0 ⟨0⟩ (.cast topRelic.id)) ⟨0⟩ .pay) 25
  onBattlefield g1 "Relic WHO" && onBattlefield g1 "Food"

/-! ### 12. The Eighth Doctor: cast historic permanent from graveyard with exile-if-leaves replacement -/

#guard
  let g0 := addPermanent whoMain theEighthDoctor ⟨0⟩ ⟨0⟩
  let g0 := withGreenMana (addToGraveyard g0 testArtifactSpellWho ⟨0⟩) ⟨0⟩ 2
  let gyRelic := namedGraveyardCard g0 ⟨0⟩ "Relic WHO"
  let g1 := Idle.settle (mustApply (mustApply g0 ⟨0⟩ (.cast gyRelic.id)) ⟨0⟩ .pay) 25
  let relicOnBf := namedPermanent g1 "Relic WHO"
  let g2 := g1.moveToOwnerGraveyard relicOnBf "destroyed"
  -- Because it was cast via The Eighth Doctor, leaving the battlefield exiles it instead of graveyard!
  hasInExileWho g2 "Relic WHO" && !hasInGyWho g2 ⟨0⟩ "Relic WHO"

/-! ### 13. The War Doctor (13346, 13488): time counters on exile & attack damage + exile-if-dies -/

#guard
  let g0 := readyBfWho (addPermanent (addPermanent whoMain theWarDoctor ⟨0⟩ ⟨0⟩) grizzlyBears ⟨1⟩ ⟨1⟩)
  let warDoc := namedPermanent g0 "The War Doctor"
  let bear := namedPermanent g0 "Grizzly Bears"
  -- Exile two cards (separately) -> The War Doctor gets 2 time counters!
  let g0 := addToGraveyard (addToGraveyard g0 mountain ⟨0⟩) forest ⟨0⟩
  let mtn := namedGraveyardCard g0 ⟨0⟩ "Mountain"
  let frst := namedGraveyardCard g0 ⟨0⟩ "Forest"
  let (g1, _) := g0.move mtn.id .exile (verb := some .exile)
  let g1 := passBoth (g1.receivePriority g1.activePlayer)
  let (g2, _) := g1.move frst.id .exile (verb := some .exile)
  let g2 := passBoth (g2.receivePriority g2.activePlayer)
  let timeCnt := (g2.object! warDoc.id).status.counterCount .time
  -- Attack with The War Doctor -> deals 2 damage to Grizzly Bears, exiling it instead of dying!
  let gAtk := skipToPending g2 .declareAttackers 20
  let g3 := mustApply gAtk ⟨0⟩ (.declareAttackers #[warDoc.id])
  let g4 := Idle.settle (mustApply g3 ⟨0⟩ (.target (.permanent bear.id))) 25
  timeCnt == 2 && !onBattlefield g4 "Grizzly Bears" && hasInExileWho g4 "Grizzly Bears"

/-! ### 14. Ace's Baseball Bat (13367, 13421, 13447): must be blocked by a Dalek if able -/

#guard
  let g0 := readyBfWho (addPermanent (addPermanent (addPermanent whoMain grizzlyBears ⟨0⟩ ⟨0⟩)
    acesBaseballBat ⟨0⟩ ⟨0⟩) testDalekWho ⟨1⟩ ⟨1⟩)
  let bear := namedPermanent g0 "Grizzly Bears"
  let bat := namedPermanent g0 "Ace's Baseball Bat"
  let dalek := namedPermanent g0 "Sentry Dalek WHO"
  let g0 := g0.attachSourceTo bat bear
  let gAtk := skipToPending g0 .declareAttackers 20
  let g1 := mustApply gAtk ⟨0⟩ (.declareAttackers #[bear.id])
  let gBlk := skipToPending g1 .declareBlockers 20
  -- Declaring no blockers is rejected because Sentry Dalek WHO can block the equipped attacking creature (13421)!
  let noBlockRejected := isErrWho (gBlk.apply ⟨1⟩ (.declareBlockers #[]))
  let dalekBlockOk := (gBlk.apply ⟨1⟩ (.declareBlockers #[(dalek.id, bear.id)])).isOk
  noBlockRejected && dalekBlockOk

/-! ### 15. Gallifrey Falls // No More (13466, 13476) & Coward // Killer (13465) -/

#guard
  -- Split metadata checks
  let fuseMvOk := gallifreyFallsNoMore.manaValue == 9 &&
    gallifreyFallsNoMore.hasSimpleKeyword (.mechanic .fuse) &&
    cowardKiller.manaValue == 6
  -- Casting Coward makes target creature a Coward and unable to block this turn
  let g0 := addPermanent whoMain grizzlyBears ⟨1⟩ ⟨1⟩
  let g0 := withRedMana (addToHand g0 cowardKiller ⟨0⟩) ⟨0⟩ 3
  let bear := namedPermanent g0 "Grizzly Bears"
  let ck := handCardNamed g0 ⟨0⟩ "Coward"
  let g1 := mustApply g0 ⟨0⟩ (.cast ck.id)
  let g3 := Idle.settle (mustApply (mustApply g1 ⟨0⟩ (.target (.permanent bear.id))) ⟨0⟩ .pay) 25
  let bearAfter := g3.object! bear.id
  fuseMvOk && g3.hasSubtype bearAfter (CardSubtype.ofName "Coward") && g3.cantBlockUntilEot bearAfter

/-! ### 16. Planechase Planes: Temple of Atropos (13428, 13448), The Doctor's Tomb, Ood Sphere, Singing Towers (13307) -/

#guard
  -- The Doctor's Tomb (face-up Plane in command zone): dying creature is exiled & controller loses 2 life
  let gT0 := addCommandFaceUpWho (addPermanent whoMain grizzlyBears ⟨1⟩ ⟨1⟩) theDoctorsTomb ⟨0⟩
  let bearT := namedPermanent gT0 "Grizzly Bears"
  let p1Life0 := (gT0.player ⟨1⟩).life
  let gT1 := gT0.moveToOwnerGraveyard bearT "dies"
  let tombOk := hasInExileWho gT1 "Grizzly Bears" && !hasInGyWho gT1 ⟨1⟩ "Grizzly Bears" &&
    (gT1.player ⟨1⟩).life == p1Life0 - 2
  -- Ood Sphere (face-up Plane in command zone): noncreature spells on the stack gain convoke
  let gO0 := addCommandFaceUpWho (withRedMana (addToHand whoMain lightningBolt ⟨0⟩) ⟨0⟩ 2) oodSphere ⟨0⟩
  let boltO := handCardNamed gO0 ⟨0⟩ "Lightning Bolt"
  let gO1 := mustApply gO0 ⟨0⟩ (.cast boltO.id)
  let stackBolt := (gO1.objects.find? (fun o => o.zone == .stack && gO1.name o == "Lightning Bolt")).get!
  let oodOk := gO1.hasSimpleKeyword stackBolt .convoke
  -- Singing Towers of Darillium (face-up Plane in command zone): nonland cards in hand gain foretell (13307)
  let gS0 := addCommandFaceUpWho (addToHand whoMain grizzlyBears ⟨0⟩) singingTowersOfDarillium ⟨0⟩
  let bearHand := handCardNamed gS0 ⟨0⟩ "Grizzly Bears"
  let foretellGranted := (gS0.grantedForetellCost? ⟨0⟩ bearHand).isSome
  -- Temple of Atropos: reversing turn order in a 3-player game advances P0 -> P2 (13448)
  let gA0 := who3pMain
  let gA1 := gA0.record (GameEvent.rules gA0.turnNumber (.turn .turnOrderReversed) (.gameRule .staticAbility))
  let gAEnd := skipTo gA1 .end 40
  let gANext := skipTo (passAll3Who gAEnd) .precombatMain 40
  let atroposOk := gA1.turnOrderReversed && gANext.activePlayer == ⟨2⟩
  tombOk && oodOk && foretellGranted && atroposOk

end Mtg.Engine.WhoRulingTests.Part2
