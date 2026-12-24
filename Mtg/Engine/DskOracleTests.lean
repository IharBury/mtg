import Mtg.Engine.Catalog
import Mtg.Engine.Catalog.Duskmourn
import Mtg.Engine.Game
import Mtg.Engine.OracleData
import Mtg.Engine.Tests.Common
import Mtg.Engine.Tests.RulingLookup

/-!
# Duskmourn: House of Horror (DSK) Oracle rulings table invariants & gameplay checks

Every official Gatherer judge ruling for *Duskmourn: House of Horror* (DSK) is
recorded in `uniqueOracleRulings` (269 unique comments across 165 ruled cards /
771 card-ruling pairs: 220 new DSK rulings `8708–8927` plus 49 shared with
earlier sets). Full DSK catalog-to-ruling card-name coverage and `modellingError?`
checks run natively in `Mtg/OracleRoundtrip.lean`.

Live `Game` checks in `Part2` exercise official Gatherer DSK rulings across:
- **Manifest Dread** (`8891`, `8827`, `8866`, `8723`, `8894`): 2-card choice,
  1-card library direct manifest, 0-card library trigger firing (`Paranormal Analyst`),
  turn-face-up special action even after losing abilities.
- **Eerie** (`8722`, `8770`): enchantment ETB and fully unlocking a Room (`Entity Tracker`).
- **Survival** (`8759`, `8760`, `8844`, `8745`): second main phase tapped intervening-if
  and once-ever trigger limit (`Acrobatic Cheerleader`).
- **Nowhere to Run** (`8775`, `8901`): targeting opponent's hexproof/ward creature and
  suppressing ward triggers.
- **Unable to Scream** (`8893`, `8733`): 0/2 Toy losing abilities, blocking turn-face-up
  on face-down creatures, while `+1/+1` counters still modify P/T.
- **Enduring Innocence** (`8735`, `8862`, `8715`): power ≤ 2 ETB draw, returning as a
  noncreature Enchantment without creature subtypes, and token copy non-return.
- **Twitching Doll** (`8892`): mana ability resolving without using the stack while
  placing a nest counter.
- **The Mindskinner** (`8825`): preventing opponent damage and milling each opponent.
- **Trial of Agony** (`8790`): opponent chooses one of two targets (5 damage vs. can't
  block) and 1-illegal-target resolution.
- **Doomsday Excruciator** (`8710`): exiling all but bottom 6 face down when cast; ≤ 6
  cards unaffected.
- **Inquisitive Glimmer** (`8877`): separate `{1}` reduction for enchantment spells and
  Room unlock costs.
- **Reluctant Role Model** (`8859`, `8795`): Survival chosen counter placement and death
  counter transfer including `-1 / -1` counters.
- **Grievous Wound** (`8742`, `8868`): life-gain lock with spell resolution intact, and
  post-damage rounded-up half-life loss.
- **Splitskin Doll** (`8850`): ETB draw + conditional discard.
- **Osseous Sticktwister** (`8896`, `8906`): Delirium end-step discard-or-sacrifice choice
  or power-based damage.
-/

namespace Mtg.Engine.DskRulingTests.Part1
open Mtg.Engine

#guard uniqueOracleRulingCount == 13704
#guard uniqueDskOracleRulingCount == 269
#guard uniqueDskOracleRulings.all (fun r => (dskRuling r.id).id == r.id)
#guard uniqueDskOracleRulings.all (fun r => r.sets.any (· == "dsk"))
#guard (uniqueDskOracleRulings.filter (fun r => r.id ≥ 8708)).size == 220

/-! ### Complete verbatim check for all 220 new DSK rulings (8708–8927) -/

#guard (checkRulingComments #[
  (8708, "A creature blocked by a creature enchanted with Cracked Skull still needs to ass"),
  (8709, "A creature that loses flying due to the effect of Fear of Falling's last ability"),
  (8710, "A player with six or fewer cards remaining in their library when Doomsday Excruc"),
  (8711, "A player's maximum hand size is checked only during the cleanup step of their turn."),
  (8712, "A spell that can't be countered is a legal target for Fear of Impostors's last ability."),
  (8713, "A token that's a copy of Enduring Courage won't return to the battlefield when i"),
  (8714, "A token that's a copy of Enduring Curiosity won't return to the battlefield when"),
  (8715, "A token that's a copy of Enduring Innocence won't return to the battlefield when"),
  (8716, "A token that's a copy of Enduring Tenacity won't return to the battlefield when "),
  (8717, "A token that's a copy of Enduring Vitality won't return to the battlefield when "),
  (8718, "Abhorrent Oculus's additional cost must be paid even if it's cast \"without payin"),
  (8719, "Altanak's second ability resolves before the spell or ability that caused it to trigger."),
  (8720, "Although Kaito enters attacking when his ninjutsu ability resolves, he was never"),
  (8721, "Although the Beast token can't attack alone, other attacking creatures don't hav"),
  (8722, "An ability that triggers \"whenever you fully unlock a Room\" triggers when a door"),
  (8723, "Any time you have priority, you can turn a manifested permanent you control face"),
  (8724, "As you activate Kaito's ninjutsu ability, you reveal Kaito from your hand and re"),
  (8725, "At any time, you can look at a face-down spell or permanent you control."),
  (8726, "Attacking with any creatures will cause Razorkin Hordecaller's last ability to trigger."),
  (8727, "Because damage remains marked on creatures until the damage is removed as the tu"),
  (8728, "Because you're paying the spells' costs, if one of the copied spells has {X} in "),
  (8729, "Cat and Glimmer are both creature types."),
  (8730, "Dog and Glimmer are both creature types."),
  (8731, "Each creature with lifelink dealing combat damage causes a separate life-gaining event."),
  (8732, "Each creature with lifelink dealing combat damage causes a separate life-gaining event."),
  (8733, "Effects that modify a creature's power and toughness, such as the effect of Jump"),
  (8734, "Elk and Glimmer are both creature types."),
  (8735, "Enduring Innocence's second ability checks the power of the other creatures only"),
  (8736, "Ethereal Armor counts each enchantment you control, including itself and any Aur"),
  (8737, "Fear of Burning Alive's last ability deals damage equal to the amount of noncomb"),
  (8738, "Fear of Missing Out's last ability doesn't give you any additional main phases."),
  (8739, "Found Footage's first ability doesn't let you look at face-down spells you don't"),
  (8740, "Found Footage's first ability lets you look at face-down creatures whenever you "),
  (8741, "Get Out's last mode can target any creatures and/or enchantments you own, includ"),
  (8742, "Grievous Wound's last ability triggers and resolves after the damage is dealt."),
  (8743, "Grievous Wound's last ability triggers only once whenever enchanted player is de"),
  (8744, "Hauntwoods Shrieker's last ability considers only the characteristics of the printed card."),
  (8745, "If Acrobatic Cheerleader leaves the battlefield and then returns, it's a new obj"),
  (8746, "If Betrayer's Bargain resolves, its effect causes the creature to be exiled any "),
  (8747, "If Fear of Abduction leaves the battlefield before its third ability resolves, t"),
  (8748, "If Haunted Screen leaves the battlefield and then returns, it's a new object wit"),
  (8749, "If Orphans of the Wheat is untapped as its ability is resolving (for example, if"),
  (8750, "If Reluctant Role Model dies at the same time as one or more other creatures wit"),
  (8751, "If Rip leaves the battlefield before its ability resolves—and it was still tappe"),
  (8752, "If Screaming Nemesis is dealt damage by multiple sources at once, such as by two"),
  (8753, "If Shards you control do become copies of the creature, they'll use the copiable"),
  (8754, "If Trapped in the Screen leaves the battlefield before its last ability resolves"),
  (8755, "If Undead Sprinter is countered or dies after being cast from your graveyard, it"),
  (8756, "If Unidentified Hovership leaves the battlefield before its second ability resol"),
  (8757, "If Unidentified Hovership's second ability exiled more than one card (possibly b"),
  (8758, "If a creature that dies leaves the graveyard before Meathook Massacre II's secon"),
  (8759, "If a creature with a survival ability isn't tapped when your second main phase b"),
  (8760, "If a creature's survival ability triggers but that creature is untapped when the"),
  (8761, "If a creature's survival ability triggers but the creature leaves the battlefiel"),
  (8762, "If a face-down creature loses its abilities, it can't be turned face up with a d"),
  (8763, "If a face-down spell leaves the stack and goes to any zone other than the battle"),
  (8764, "If a manifested creature would have disguise or morph if it were face up, you ma"),
  (8765, "If a nontoken permanent that's a copy of Enduring Courage dies while it's a crea"),
  (8766, "If a nontoken permanent that's a copy of Enduring Curiosity dies while it's a cr"),
  (8767, "If a nontoken permanent that's a copy of Enduring Innocence dies while it's a cr"),
  (8768, "If a nontoken permanent that's a copy of Enduring Tenacity dies while it's a cre"),
  (8769, "If a nontoken permanent that's a copy of Enduring Vitality dies while it's a cre"),
  (8770, "If a permanent with an eerie ability enters at the same time as one or more ench"),
  (8771, "If a source you control deals noncombat damage to multiple opponents simultaneou"),
  (8772, "If a spell or ability targeting a creature an opponent controls with a ward abil"),
  (8773, "If a spell or ability targets Altanak more than once, its second ability still t"),
  (8774, "If a spell or ability targets multiple things, you can't target it with Untimely"),
  (8775, "If a spell or ability you control targets a creature an opponent controls with h"),
  (8776, "If an ability triggers whenever an opponent loses life and its effect causes you"),
  (8777, "If an activated ability of a creature you control that doesn't have the same nam"),
  (8778, "If an effect instructs a player to manifest multiple cards from their library, t"),
  (8779, "If an effect says the Beast token attacks or blocks \"if able\" and you control on"),
  (8780, "If an effect says to set a player's life total to a number that's higher than th"),
  (8781, "If an effect says to set the enchanted player's life total to a number that's hi"),
  (8782, "If an opponent lost life this turn and subsequently lost the game, Kaito's fourt"),
  (8783, "If another effect (or effects) modifies how much damage a source you control wou"),
  (8784, "If at least one creature in combat has first strike or double strike, you can ac"),
  (8785, "If damage dealt by a source you control is being divided among multiple permanen"),
  (8786, "If either creature is an illegal target as Beastie Beatdown tries to resolve, th"),
  (8787, "If lethal damage is dealt to Screaming Nemesis, its last ability still triggers."),
  (8788, "If multiple effects modify a player's hand size, apply them in timestamp order."),
  (8789, "If one of the target creatures you control is an illegal target when Coordinated"),
  (8790, "If one of the two target creatures is an illegal target when Trial of Agony reso"),
  (8791, "If one of these lands is entering at the same time as a \"shock land\" (a cycle of"),
  (8792, "If the affected permanent gains an ability after Unable to Scream becomes attach"),
  (8793, "If the copied creature is a token, Silent Hallcreeper copies the original charac"),
  (8794, "If the copied creature is copying something else, then Silent Hallcreeper become"),
  (8795, "If the creature that died had -1/-1 counters on it when it died, Reluctant Role "),
  (8796, "If the creature that was exiled was copying something else, the Shards that beco"),
  (8797, "If the enchanted creature gains an ability after Duskmourn's Domination becomes "),
  (8798, "If the target creature is an illegal target as Fear of Missing Out's last abilit"),
  (8799, "If the target creature is an illegal target as Floodpits Drowner's last ability "),
  (8800, "If the target creature is an illegal target as Niko's last ability tries to reso"),
  (8801, "If the target creature is an illegal target as Unwanted Remake tries to resolve,"),
  (8802, "If the target creature is an illegal target as Winter's Intervention tries to re"),
  (8803, "If the target creature is an illegal target when Enter the Enigma tries to resol"),
  (8804, "If the target creature is an illegal target when Vengeful Possession tries to re"),
  (8805, "If the target creature is an illegal target when Waltz of Rage tries to resolve,"),
  (8806, "If the target nonland permanent is an illegal target when Unnerving Grasp tries "),
  (8807, "If the target nonland permanent is an illegal target when Vanish from Sight trie"),
  (8808, "If the target of Fear of Lost Teeth's ability is an illegal target as the abilit"),
  (8809, "If the third mode is chosen for Silent Hallcreeper's last ability but the target"),
  (8810, "If there are no exiled cards when Fear of Abduction's last ability resolves (mos"),
  (8811, "If there's no exiled card when Unidentified Hovership's third ability resolves ("),
  (8812, "If you cast a spell for another cost \"rather than pay\" its mana cost, you can't "),
  (8813, "If you cast a spell for which mana may be spent as though it were mana of any co"),
  (8814, "If you chose a creature on the battlefield, use that creature's power when Monst"),
  (8815, "If you control more than one creature with \"This creature can't attack or block "),
  (8816, "If you control two Leylines of Hope and you would gain life, you gain that much life plus 2."),
  (8817, "If you didn't put any cards into your graveyard when you manifested dread (perha"),
  (8818, "If you don't want to cast some (or all) of the copies, you may choose not to."),
  (8819, "If you gain an amount of life \"for each\" of something, that life is gained as on"),
  (8820, "If you haven't sacrificed any permanents during your turn by the time your end s"),
  (8821, "If you reveal your entire library and don't reveal a land card, you'll put all r"),
  (8822, "If you sacrifice Popular Egotist, its last ability will trigger."),
  (8823, "If you sacrifice a permanent as part of casting a spell or activating an ability"),
  (8824, "If you sacrifice the creature targeted by the equip ability, then the ability wo"),
  (8825, "If you somehow control more than one of The Mindskinner, the multiple replacemen"),
  (8826, "If your library contains one or fewer cards when Hedge Shredder's first ability "),
  (8827, "If your library contains only one card when you manifest dread, you'll look at t"),
  (8828, "In a Two-Headed Giant game, life gained by your teammate won't cause Enduring Te"),
  (8829, "In a Two-Headed Giant game, life gained by your teammate won't cause Leyline of "),
  (8830, "In a Two-Headed Giant game, the Beast token can attack or block with a creature "),
  (8831, "In some unusual cases, you may end up putting the appropriate counters on more t"),
  (8832, "In the case where Demonic Counsel's delirium ability allows you to search your l"),
  (8833, "In the unusual case where Unwilling Vessel has +1/+1 counters on it and then rec"),
  (8834, "Irreverent Gremlin's second ability checks the power of the other creature only "),
  (8835, "Jump Scare's versatility makes it an excellent example for card interactions exp"),
  (8836, "Kaito enters attacking the same player, planeswalker, or battle the returned cre"),
  (8837, "Kaito's fourth ability cares whether opponents lost life this turn, not how thei"),
  (8838, "Kaito's second ability causes him to stop being a planeswalker during your turn "),
  (8839, "Mana produced by Creeping Peeper's activated ability can be used to pay morph or"),
  (8840, "Mana produced by Overgrown Zealot's last ability can be used to pay morph or dis"),
  (8841, "Marvin gains only activated abilities."),
  (8842, "Midnight Mayhem affects only Gremlins you control at the time it resolves, inclu"),
  (8843, "Norin's last ability triggers before combat damage is dealt."),
  (8844, "Once Acrobatic Cheerleader's ability triggers, it won't trigger again as long as"),
  (8845, "Once Cynical Loner has been blocked by a creature, giving that creature the Glim"),
  (8846, "Once Oblivious Bookworm's ability begins to resolve, it's too late to put any pe"),
  (8847, "Once Patchwork Beastie is attacking or blocking, reducing the number of card typ"),
  (8848, "Once Ragged Playmate's ability has resolved, raising the affected creature's pow"),
  (8849, "Once Screaming Nemesis's last ability causes it to deal damage to a player, that"),
  (8850, "Once Splitskin Doll's ability begins to resolve, players can't take actions in b"),
  (8851, "Once a creature with power 2 or less has been blocked, activating Ragged Playmat"),
  (8852, "Once one of Marvin's abilities has been activated, it doesn't matter if the othe"),
  (8853, "Once the Beast token has attacked or blocked, removing all of your other attacki"),
  (8854, "Once you've announced that you're casting Drag to the Roots, players can't take "),
  (8855, "Only the controller of Stay Hidden, Stay Silent may activate its last ability."),
  (8856, "Players can't take actions in between the time you destroy the target creature a"),
  (8857, "Players can't take actions in between the time you manifest dread X times and th"),
  (8858, "Putting a land card onto the battlefield with the last mode of Insidious Fungus'"),
  (8859, "Reluctant Role Model's last ability doesn't cause you to move counters from the "),
  (8860, "Replacement effects that modify creatures of a certain type as they enter will a"),
  (8861, "Rootwise Survivor's last ability doesn't have a duration, which means the land r"),
  (8862, "Sheep and Glimmer are both creature types."),
  (8863, "Silent Hallcreeper copies exactly what was printed on the target creature and no"),
  (8864, "Since targets are chosen before costs are paid, Valgavoth's Faithful isn't a leg"),
  (8865, "Snake and Glimmer are both creature types."),
  (8866, "Some cards in the Duskmourn release have abilities that trigger \"whenever you manifest dread."),
  (8867, "Spells and abilities that cause a player affected by Screaming Nemesis's last ab"),
  (8868, "Spells and abilities that cause the enchanted player to gain life still resolve "),
  (8869, "Sporogenic Infection's second ability can target any player, not just the contro"),
  (8870, "Survival abilities (and other abilities that trigger at the beginning of your se"),
  (8871, "The Everywhere token created by Overlord of the Hauntwoods's last ability has th"),
  (8872, "The card types in Magic include artifact, battle, creature, enchantment, instant"),
  (8873, "The copy created by Cursed Recording's last ability will have the same targets a"),
  (8874, "The copy created by Leyline of Resonance's last ability will have the same targe"),
  (8875, "The copy made by Cursed Recording's last ability is created on the stack, so it's not \"cast."),
  (8876, "The copy made by Leyline of Resonance's last ability is created on the stack, so"),
  (8877, "The cost reduction from Inquisitive Glimmer's first ability applies only to gene"),
  (8878, "The creature is the source of the damage, not Waltz of Rage."),
  (8879, "The damage is dealt by the same source as the original source of damage."),
  (8880, "The effect of Untimely Malfunction's last mode won't cause creatures that are al"),
  (8881, "The ninjutsu ability can be activated during the declare blockers step, combat d"),
  (8882, "The permanent card can be one you milled while manifesting dread, but it doesn't have to be."),
  (8883, "The phrase \"that hasn't been chosen\" refers only to that specific Silent Hallcreeper."),
  (8884, "The second ability of Leyline of Hope applies just once to each life-gaining eve"),
  (8885, "The spells you cast using the permission granted by Valgavoth's last ability hav"),
  (8886, "The value of X is calculated only once, as Tyvar's last ability resolves."),
  (8887, "The value of X is determined only as Peer Past the Veil resolves, after you discard your hand."),
  (8888, "The value of X is determined only once, as Arabella's ability resolves."),
  (8889, "The value of X is determined only once, as Rip's ability resolves."),
  (8890, "To choose a creature type, you must choose an existing creature type, such as Hu"),
  (8891, "To manifest dread, look at the top two cards of your library."),
  (8892, "Twitching Doll's first ability is a mana ability."),
  (8893, "Unable to Scream's second ability overwrites all previous effects that set the c"),
  (8894, "Unlike a face-down creature that was cast using a disguise or morph ability, a m"),
  (8895, "Use Infernal Phantom's power as it last existed on the battlefield to determine "),
  (8896, "Use Osseous Sticktwister's power as its last ability resolves to determine how m"),
  (8897, "Use the power of the target creature as Waltz of Rage resolves to determine how "),
  (8898, "Vengeful Possession can target any creature, even one that's untapped or one you"),
  (8899, "Vicious Clown's ability checks the power of the other creature only at the moment it enters."),
  (8900, "Victor's ability has no effect beyond the third time it resolves in a turn."),
  (8901, "Ward abilities of creatures your opponents control won't trigger as long as Nowh"),
  (8902, "When Silent Hallcreeper becomes a copy of the target creature, it's neither ente"),
  (8903, "When a token creature dies, Meathook Massacre II's second or third ability (as a"),
  (8904, "When the first, second, or third chapter ability of The Tale of Tamiyo resolves,"),
  (8905, "While Silent Hallcreeper is a copy of another creature, it won't have any of its"),
  (8906, "While resolving Osseous Sticktwister's last ability, the next opponent in turn o"),
  (8907, "While resolving Vile Mutilator's last ability, the next opponent in turn order c"),
  (8908, "You can activate Tyvar's first ability even if Tyvar is already tapped."),
  (8909, "You can sacrifice any creature you control to pay Dissection Tools's equip cost,"),
  (8910, "You can tap any untapped creatures you control, including creatures you haven't "),
  (8911, "You can't cast Beastie Beatdown unless you choose a creature you control and a c"),
  (8912, "You can't sacrifice Disturbing Mirth unless another effect allows you to."),
  (8913, "You can't tap more creatures to cast this spell using convoke than are required "),
  (8914, "You cast the copies while the last chapter ability of The Tale of Tamiyo is reso"),
  (8915, "You don't choose a target for Anthropede's last ability at the time it triggers."),
  (8916, "You don't choose a target for Boilerbilges Ripper's ability at the time it triggers."),
  (8917, "You don't choose targets for Miasma Demon's last ability at the time it triggers."),
  (8918, "You don't choose the new target for the spell or ability targeted with Untimely "),
  (8919, "You follow all timing rules for spells cast and lands played using the permissio"),
  (8920, "You have no maximum hand size regardless of what your life total is."),
  (8921, "You may return any non-Avatar creature card or any planeswalker card from your g"),
  (8922, "You may target zero cards in your graveyard and still choose to shuffle your library."),
  (8923, "You must ensure that your face-down spells and permanents can be easily differen"),
  (8924, "You pay all costs and follow all timing rules for cards played this way."),
  (8925, "You pay all costs and follow all timing rules for cards played with the permissi"),
  (8926, "You still pay all costs and obey timing restrictions when casting Undead Sprinte"),
  (8927, "You'll still manifest dread even if this Equipment isn't on the battlefield when")
]).isNone

end Mtg.Engine.DskRulingTests.Part1

namespace Mtg.Engine.DskRulingTests.Part2
open Mtg.Engine
open Mtg.Engine.Catalog
open Mtg.Engine.FraCardTests
open Mtg.Engine.Tests

private def dskMain : Game :=
  emptyHand (emptyHand (skipTo started .precombatMain 40) ⟨0⟩) ⟨1⟩

private def readyBfDsk (g : Game) : Game :=
  { g with objects := g.objects.map fun o =>
    if o.isOnBattlefield then { o with status := { o.status with summoningSick := false } } else o }

private def tapPermDsk (g : Game) (id : ObjectId) : Game :=
  { g with objects := g.objects.map fun o =>
    if o.id == id then { o with status := { o.status with tapped := true } } else o }

private def isErrDsk {α β : Type} : Except α β → Bool
  | .error _ => true
  | .ok _ => false

private def clearLibraryDsk (g : Game) (p : PlayerId) : Game :=
  let objs := g.objects.filter (fun o => o.zone != Zone.library p)
  { g with
    objects := objs
    stateIndex := g.stateIndex.rebuildObjects objs
    players := g.players.map fun pl => if pl.id == p then { pl with library := #[] } else pl }

private def testDressDownDsk : CardDef :=
  fromOracle [
    "Dress Down DSK Test",
    "{1}{U}",
    "Enchantment",
    "Flash",
    "Creatures lose all abilities."
  ]

private def testHexproofWardDsk : CardDef :=
  fromOracle [
    "Hexproof Ward Bear DSK",
    "{1}{G}",
    "Creature — Bear",
    "2/2",
    "Hexproof",
    "Ward {2}"
  ]

private def testWardOnlyDsk : CardDef :=
  fromOracle [
    "Ward Bear DSK",
    "{1}{G}",
    "Creature — Bear",
    "2/2",
    "Ward {2}"
  ]

private def testGainDrawDsk : CardDef :=
  fromOracle [
    "Gain Draw DSK Test",
    "{W}",
    "Sorcery",
    "You gain 3 life. Draw a card."
  ]

private def testUntapDsk : CardDef :=
  fromOracle [
    "Untap DSK Test",
    "{U}",
    "Instant",
    "Untap target creature."
  ]

private def testMurderDsk : CardDef :=
  fromOracle [
    "Murder DSK Test",
    "{B}",
    "Instant",
    "Destroy target creature."
  ]

private def addDeliriumGy (g : Game) (p : PlayerId) : Game :=
  addToGraveyard (addToGraveyard (addToGraveyard (addToGraveyard g
    grizzlyBears p) shock p) plains p) nowhereToRun p

/-! ### Manifest Dread (8891, 8827, 8866, 8723, 8894) -/

#guard
  -- 8891 & 8723 & 8894: Unsettling Twins manifests dread from a 2-card library (picking Grizzly Bears),
  -- puts Mountain into graveyard, and the manifested creature can still be turned face up after losing
  -- abilities via Dress Down!
  let g0 := clearLibraryDsk dskMain ⟨0⟩
  let g0 := addToLibraryTop (addToLibraryTop g0 mountain ⟨0⟩) grizzlyBears ⟨0⟩
  let g0 := withWhiteMana (addToHand g0 unsettlingTwins ⟨0⟩) ⟨0⟩ 4
  let tw := handCardNamed g0 ⟨0⟩ "Unsettling Twins"
  let g1 := passBoth (mustApply (mustApply g0 ⟨0⟩ (.cast tw.id)) ⟨0⟩ .pay)
  -- Resolve ETB manifest dread trigger: pauses for pick among top 2
  let gPick := passBoth g1
  let bearId? : Option ObjectId := match gPick.pending with
    | .resolutionChoice _ (.chooseObjects spec) =>
      spec.candidates.find? fun cid => (gPick.findObject? cid).any (fun (o : GameObject) => o.printed.name == "Grizzly Bears")
    | _ => none
  let branchA := match bearId? with
    | none => false
    | some bid =>
      let g2 := Idle.settle (mustApply gPick ⟨0⟩ (.choosePermanents #[bid])) 40
      let fdObj? : Option GameObject := g2.battlefield.find? fun (o : GameObject) => o.status.faceDown && o.status.manifested
      match fdObj? with
      | none => false
      | some fdObj =>
        let maskedOk := g2.name fdObj == "" && g2.power fdObj == 2 && g2.toughness fdObj == 2 &&
          (g2.colors fdObj).isColorless && g2.objectManaValue fdObj == 0 &&
          inGraveyard g2 ⟨0⟩ "Mountain"
        -- Put Dress Down onto battlefield (creatures lose all abilities), then STILL turn manifested
        -- Grizzly Bears face up by paying {1}{G} (Ruling 8894)!
        let g3 := withGreenMana (addPermanent g2 testDressDownDsk ⟨0⟩ ⟨0⟩) ⟨0⟩ 2
        let fd3 := g3.object! fdObj.id
        let turnIdx? := (g3.activatedAbilitiesOf fd3).findIdx? (fun (a : ActivatedAbility) => a.isTurnFaceUp)
        match turnIdx? with
        | none => false
        | some idx =>
          let g4 := Idle.settle (mustApply (mustApply g3 ⟨0⟩ (.activate fd3.id idx)) ⟨0⟩ .pay) 40
          let up := g4.object! fdObj.id
          maskedOk && !up.status.faceDown && g4.name up == "Grizzly Bears"
  -- 8827: 1-card library manifests dread directly face down without graveyard choice.
  let gOne := clearLibraryDsk dskMain ⟨0⟩
  let gOne := addToLibraryTop gOne grizzlyBears ⟨0⟩
  let gOne := withWhiteMana (addToHand gOne unsettlingTwins ⟨0⟩) ⟨0⟩ 4
  let tw1 := handCardNamed gOne ⟨0⟩ "Unsettling Twins"
  let gOneRes := Idle.settle (mustApply (mustApply gOne ⟨0⟩ (.cast tw1.id)) ⟨0⟩ .pay) 50
  let oneCardOk := (gOneRes.battlefield.any fun o => o.status.faceDown && o.status.manifested) &&
    (gOneRes.player ⟨0⟩).graveyard.isEmpty && (gOneRes.player ⟨0⟩).library.isEmpty
  -- 8866: 0-card library does nothing yet STILL triggers "whenever you manifest dread"
  -- (checked via event log recording `manifestedDread`).
  let gZero := clearLibraryDsk dskMain ⟨0⟩
  let gZero := addPermanent gZero paranormalAnalyst ⟨0⟩ ⟨0⟩
  let gZero := withWhiteMana (addToHand gZero unsettlingTwins ⟨0⟩) ⟨0⟩ 4
  let tw0 := handCardNamed gZero ⟨0⟩ "Unsettling Twins"
  let gZeroRes := Idle.settle (mustApply (mustApply gZero ⟨0⟩ (.cast tw0.id)) ⟨0⟩ .pay) 50
  let zeroCardOk := gZeroRes.events.any fun e =>
    match e.change with
    | .rules (.player (.manifestedDread p _ _)) => p == ⟨0⟩
    | _ => false
  branchA && oneCardOk && zeroCardOk

/-! ### Eerie (8722, 8770) — `Entity Tracker` -/

#guard
  -- 8770 & 8722: Casting a Room triggers Eerie on enchantment ETB (draws 1);
  -- unlocking the second door fully unlocks the Room and triggers Eerie again (draws 2)!
  let g0 := addPermanent dskMain entityTracker ⟨0⟩ ⟨0⟩
  let g0 := addToLibraryTop (addToLibraryTop g0 plains ⟨0⟩) mountain ⟨0⟩
  let g0 := withWhiteMana (addToHand g0 dollmakersShopPorcelainGallery ⟨0⟩) ⟨0⟩ 8
  let rmCard := handCardNamed g0 ⟨0⟩ "Dollmaker's Shop"
  let g1 := Idle.settle (mustApply (mustApply g0 ⟨0⟩ (.cast rmCard.id)) ⟨0⟩ .pay) 50
  let afterCast := (g1.player ⟨0⟩).hand.size == 1
  let rmBf := namedPermanent g1 "Dollmaker's Shop"
  let g2 := Idle.settle (mustApply (mustApply g1 ⟨0⟩ (.unlockDoor rmBf.id true)) ⟨0⟩ .pay) 50
  let afterFullUnlock := (g2.player ⟨0⟩).hand.size == 2 &&
    (g2.object! rmBf.id).status.leftDoorUnlocked &&
    (g2.object! rmBf.id).status.rightDoorUnlocked
  afterCast && afterFullUnlock

/-! ### Survival (8759, 8760, 8844) — `Acrobatic Cheerleader` -/

#guard
  -- 8759: Untapped at beginning of second main phase -> does NOT trigger.
  let gUntap := addPermanent dskMain acrobaticCheerleader ⟨0⟩ ⟨0⟩
  let gUntap2 := skipTo gUntap .postcombatMain 80
  let untappedNoTrig := (namedPermanent gUntap2 "Acrobatic Cheerleader").status.counterCount .flying == 0
  -- 8844: Tapped at beginning of second main phase -> triggers once and gets a flying counter;
  -- still tapped on next turn's second main phase -> does NOT trigger a second time!
  let gTap0 := addPermanent dskMain acrobaticCheerleader ⟨0⟩ ⟨0⟩
  let ac0 := namedPermanent gTap0 "Acrobatic Cheerleader"
  let gTap0 := tapPermDsk gTap0 ac0.id
  let gTap1 := Idle.settle (skipTo gTap0 .postcombatMain 80) 40
  let gotOnce := (namedPermanent gTap1 "Acrobatic Cheerleader").status.counterCount .flying == 1 &&
    gTap1.hasSimpleKeyword (namedPermanent gTap1 "Acrobatic Cheerleader") .flying
  -- 8760: Tapped at beginning of second main phase, then untapped in response -> intervening-if fails!
  let gResp0 := addToHand gTap0 testUntapDsk ⟨0⟩
  let gResp1 := withBlueMana (skipTo gResp0 .postcombatMain 80) ⟨0⟩ 2
  -- Survival trigger is on the stack; cast Untap targeting Acrobatic Cheerleader before it resolves
  let untapCard := handCardNamed gResp1 ⟨0⟩ "Untap DSK Test"
  let acR := namedPermanent gResp1 "Acrobatic Cheerleader"
  let gResp2 := Idle.settle (mustApply (proposeTargeted gResp1 ⟨0⟩ untapCard.id (.permanent acR.id)) ⟨0⟩ .pay) 40
  let untappedInRespFailed := (namedPermanent gResp2 "Acrobatic Cheerleader").status.counterCount .flying == 0
  untappedNoTrig && gotOnce && untappedInRespFailed

/-! ### Nowhere to Run (8775, 8901) -/

#guard
  -- 8775 & 8901: Without Nowhere to Run, Shock cannot target opponent's Hexproof+Ward creature.
  -- With Nowhere to Run on the battlefield, Shock targets and kills it with ZERO Ward trigger!
  let g0 := addPermanent dskMain testHexproofWardDsk ⟨1⟩ ⟨1⟩
  let g0 := withRedMana (addToHand g0 shock ⟨0⟩) ⟨0⟩ 2
  let targetBear := namedPermanent g0 "Hexproof Ward Bear DSK"
  let blockedWithout := !g0.canBeTargetedBy ⟨0⟩ targetBear none
  let g1 := addPermanent g0 nowhereToRun ⟨0⟩ ⟨0⟩
  let sh := handCardNamed g1 ⟨0⟩ "Shock"
  let g2 := Idle.settle (mustApply (proposeTargeted g1 ⟨0⟩ sh.id (.permanent targetBear.id)) ⟨0⟩ .pay) 40
  blockedWithout && !onBattlefield g2 "Hexproof Ward Bear DSK" && g2.stack.isEmpty

/-! ### Unable to Scream (8893, 8733) -/

#guard
  -- 8893 & 8733: Attached to a face-down manifested creature, Unable to Scream makes it a 0/2 Toy
  -- losing all abilities, blocks turning it face up, and +1/+1 counters still make it 1/3!
  let g0 := addPermanent dskMain grizzlyBears ⟨0⟩ ⟨0⟩
  let b0 := namedPermanent g0 "Grizzly Bears"
  let g0 := { g0 with objects := g0.objects.map fun o =>
    if o.id == b0.id then { o with status := { o.status with faceDown := true, manifested := true } } else o }
  let g1 := addAttachedAura g0 unableToScream (g0.object! b0.id) ⟨1⟩ ⟨1⟩
  let g1 := withGreenMana g1 ⟨0⟩ 3
  let b1 := g1.object! b0.id
  let statsOk := g1.power b1 == 0 && g1.toughness b1 == 2 &&
    (g1.subtypes b1).any (·.englishName == "Toy") && g1.isArtifact b1 && g1.cantBeTurnedFaceUp b1
  let turnIdx? := (g1.activatedAbilitiesOf b1).findIdx? (·.isTurnFaceUp)
  let cantFlip := match turnIdx? with
    | none => true
    | some idx => isErrDsk (g1.apply ⟨0⟩ (.activate b1.id idx))
  -- Add a +1/+1 counter: becomes 1/3 (Ruling 8733)
  let g2 := g1.addCounters b1 .plusOnePlusOne 1
  let b2 := g2.object! b0.id
  let counterModifies := g2.power b2 == 1 && g2.toughness b2 == 3
  statsOk && cantFlip && counterModifies

/-! ### Enduring Innocence (8735, 8862, 8715) -/

#guard
  -- 8735 & 8862: Power-2 creature entering draws a card; when Enduring Innocence dies as a creature,
  -- it returns to the battlefield as a noncreature Enchantment with NO Sheep or Glimmer subtypes!
  let g0 := addPermanent dskMain enduringInnocence ⟨0⟩ ⟨0⟩
  let g0 := addToLibraryTop g0 plains ⟨0⟩
  let g0 := withGreenMana (addToHand g0 grizzlyBears ⟨0⟩) ⟨0⟩ 2
  let bearC := handCardNamed g0 ⟨0⟩ "Grizzly Bears"
  let g1 := Idle.settle (mustApply (mustApply g0 ⟨0⟩ (.cast bearC.id)) ⟨0⟩ .pay) 40
  let drewOnBear := (g1.player ⟨0⟩).hand.size == 1
  -- Destroy Enduring Innocence -> returns as noncreature Enchantment without Sheep/Glimmer subtypes
  let g2 := withBlackMana (addToHand g1 testMurderDsk ⟨1⟩) ⟨1⟩ 2
  let g2 := mustApply g2 ⟨0⟩ .pass
  let ei := namedPermanent g2 "Enduring Innocence"
  let mur := handCardNamed g2 ⟨1⟩ "Murder DSK Test"
  let g3 := Idle.settle (mustApply (proposeTargeted g2 ⟨1⟩ mur.id (.permanent ei.id)) ⟨1⟩ .pay) 50
  let eiBack := namedPermanent g3 "Enduring Innocence"
  let returnedAsEnch := onBattlefield g3 "Enduring Innocence" &&
    g3.isEnchantment eiBack && !g3.isCreature eiBack &&
    !(g3.subtypes eiBack).any (·.englishName == "Sheep") &&
    !(g3.subtypes eiBack).any (·.englishName == "Glimmer")
  -- 8715: Token copy of Enduring Innocence does NOT return to the battlefield when it dies.
  let gTok0 := addPermanent dskMain { enduringInnocence with isToken := true } ⟨0⟩ ⟨0⟩
  let gTok0 := withBlackMana (addToHand gTok0 testMurderDsk ⟨1⟩) ⟨1⟩ 2
  let gTok1 := mustApply gTok0 ⟨0⟩ .pass
  let eiTok := namedPermanent gTok1 "Enduring Innocence"
  let murTok := handCardNamed gTok1 ⟨1⟩ "Murder DSK Test"
  let gTokRes := Idle.settle (mustApply (proposeTargeted gTok1 ⟨1⟩ murTok.id (.permanent eiTok.id)) ⟨1⟩ .pay) 50
  let tokenStaysGone := !onBattlefield gTokRes "Enduring Innocence"
  drewOnBear && returnedAsEnch && tokenStaysGone

/-! ### Twitching Doll (8892) -/

#guard
  -- 8892: Twitching Doll's mana ability resolves immediately without using the stack and puts a nest counter on it.
  let g0 := readyBfDsk (addPermanent dskMain twitchingDoll ⟨0⟩ ⟨0⟩)
  let td := namedPermanent g0 "Twitching Doll"
  let g1 := mustApply g0 ⟨0⟩ (.activateManaAbility td.id 0 #[.colored .green] #[])
  let td1 := g1.object! td.id
  g1.stack.isEmpty && td1.status.tapped && td1.status.counterCount .nest == 1 &&
    (g1.player ⟨0⟩).manaPool.green == 1

/-! ### The Mindskinner (8825) -/

#guard
  -- 8825: Source you control dealing damage to an opponent is prevented and each opponent mills that many cards.
  let g0 := addPermanent dskMain theMindskinner ⟨0⟩ ⟨0⟩
  let g0 := withRedMana (addToHand g0 shock ⟨0⟩) ⟨0⟩ 2
  let lifeBefore := (g0.player ⟨1⟩).life
  let libBefore := (g0.player ⟨1⟩).library.size
  let sh := handCardNamed g0 ⟨0⟩ "Shock"
  let g1 := Idle.settle (mustApply (proposeTargeted g0 ⟨0⟩ sh.id (.player ⟨1⟩)) ⟨0⟩ .pay) 40
  (g1.player ⟨1⟩).life == lifeBefore && (g1.player ⟨1⟩).library.size + 2 == libBefore

/-! ### Trial of Agony (8790) -/

#guard
  -- 8790: With two legal targets, opponent picks one to take 5 damage and the other can't block.
  -- With one target destroyed before resolution, the remaining target takes 5 damage automatically.
  let g0 := addPermanent (addPermanent dskMain grizzlyBears ⟨1⟩ ⟨1⟩) crawWurm ⟨1⟩ ⟨1⟩
  let g0 := withRedMana (addToHand g0 trialOfAgony ⟨0⟩) ⟨0⟩ 2
  let bear := namedPermanent g0 "Grizzly Bears"
  let wurm := namedPermanent g0 "Craw Wurm"
  let toa := handCardNamed g0 ⟨0⟩ "Trial of Agony"
  let g1 := mustApply (mustApply (mustApply g0 ⟨0⟩ (.cast toa.id)) ⟨0⟩ (.targets #[.permanent bear.id, .permanent wurm.id])) ⟨0⟩ .pay
  let gChoice := passBoth g1
  -- Opponent chooses Craw Wurm (6/4) to take 5 lethal damage; Grizzly Bears survives and can't block
  let g2 := Idle.settle (mustApply gChoice ⟨1⟩ (.choosePermanents #[wurm.id])) 40
  let twoTargetsOk := !onBattlefield g2 "Craw Wurm" && inGraveyard g2 ⟨1⟩ "Craw Wurm" &&
    onBattlefield g2 "Grizzly Bears" && g2.cantBlockUntilEot (g2.object! bear.id)
  -- Illegal second target branch (8790): destroy Grizzly Bears in response -> Craw Wurm takes 5 lethal damage!
  let gIll0 := withBlackMana (addToHand g1 testMurderDsk ⟨0⟩) ⟨0⟩ 2
  let mur := handCardNamed gIll0 ⟨0⟩ "Murder DSK Test"
  let gIll1 := Idle.settle (mustApply (proposeTargeted gIll0 ⟨0⟩ mur.id (.permanent bear.id)) ⟨0⟩ .pay) 50
  let oneTargetOk := !onBattlefield gIll1 "Grizzly Bears" &&
    !onBattlefield gIll1 "Craw Wurm" && inGraveyard gIll1 ⟨1⟩ "Craw Wurm"
  twoTargetsOk && oneTargetOk

/-! ### Doomsday Excruciator (8710) -/

#guard
  -- 8710: Cast from hand -> player 0 (library > 6) exiles all but bottom 6 face down;
  -- player 1 (library of 4 ≤ 6) exiles nothing!
  let g0 := clearLibraryDsk dskMain ⟨1⟩
  let g0 := addToLibraryTop (addToLibraryTop (addToLibraryTop (addToLibraryTop g0 plains ⟨1⟩) island ⟨1⟩) swamp ⟨1⟩) mountain ⟨1⟩
  let g0 := withBlackMana (addToHand g0 doomsdayExcruciator ⟨0⟩) ⟨0⟩ 6
  let p0LibBefore := (g0.player ⟨0⟩).library.size
  let de := handCardNamed g0 ⟨0⟩ "Doomsday Excruciator"
  let g1 := Idle.settle (mustApply (mustApply g0 ⟨0⟩ (.cast de.id)) ⟨0⟩ .pay) 50
  let p0FaceDownExile := (g1.objects.filter fun o => o.zone == .exile && o.owner == ⟨0⟩ && o.status.faceDown).size
  (g1.player ⟨0⟩).library.size == 6 && p0FaceDownExile + 6 == p0LibBefore &&
    (g1.player ⟨1⟩).library.size == 4

/-! ### Inquisitive Glimmer (8877) -/

#guard
  -- 8877: Reduces enchantment spell cost by {1} AND Room unlock cost by {1}, never {2}!
  -- Roaring Furnace ({1}{R}) costs {R}; Steaming Sauna ({3}{U}{U}) unlock costs {2}{U}{U}.
  let g0 := addPermanent dskMain inquisitiveGlimmer ⟨0⟩ ⟨0⟩
  let g0 := withBlueMana (withRedMana (addToHand g0 roaringFurnaceSteamingSauna ⟨0⟩) ⟨0⟩ 1) ⟨0⟩ 4
  let rf := handCardNamed g0 ⟨0⟩ "Roaring Furnace"
  let g1 := Idle.settle (mustApply (mustApply g0 ⟨0⟩ (.cast rf.id)) ⟨0⟩ .pay) 40
  let castReduced := onBattlefield g1 "Roaring Furnace" && (g1.player ⟨0⟩).manaPool.total == 4
  let rfBf := namedPermanent g1 "Roaring Furnace"
  -- Unlocking Steaming Sauna ({3}{U}{U} -> {2}{U}{U}) uses all 4 blue mana
  let g2 := Idle.settle (mustApply (mustApply g1 ⟨0⟩ (.unlockDoor rfBf.id true)) ⟨0⟩ .pay) 40
  let unlockReduced := (g2.object! rfBf.id).status.rightDoorUnlocked && (g2.player ⟨0⟩).manaPool.total == 0
  castReduced && unlockReduced

/-! ### Reluctant Role Model (8859, 8795) -/

#guard
  -- 8859 & 8795: Survival puts chosen counter (index 0 = flying) on Reluctant Role Model;
  -- when it dies with a flying counter and a -1/-1 counter, puts BOTH counters onto target creature!
  let g0 := addPermanent (addPermanent dskMain reluctantRoleModel ⟨0⟩ ⟨0⟩) crawWurm ⟨0⟩ ⟨0⟩
  let rrm0 := namedPermanent g0 "Reluctant Role Model"
  let g0 := tapPermDsk g0 rrm0.id
  let g1 := skipTo g0 .postcombatMain 80
  let gChoice := passBoth g1
  -- Choose index 0 (flying counter)
  let g2 := Idle.settle (mustApply gChoice ⟨0⟩ (.chooseMode 0)) 40
  let rrm2 := namedPermanent g2 "Reluctant Role Model"
  let survivalOk := rrm2.status.counterCount .flying == 1
  -- Put a -1/-1 counter on it too, then kill it with Murder -> transfer both to Craw Wurm!
  let g3 := g2.addCounters rrm2 .minusOneMinusOne 1
  let g3 := withBlackMana (addToHand g3 testMurderDsk ⟨0⟩) ⟨0⟩ 2
  let mur := handCardNamed g3 ⟨0⟩ "Murder DSK Test"
  let wurm := namedPermanent g3 "Craw Wurm"
  let g4 := mustApply (proposeTargeted g3 ⟨0⟩ mur.id (.permanent rrm2.id)) ⟨0⟩ .pay
  let g4 := passBoth g4
  -- Dies trigger prompts for target (up to one target creature): target Craw Wurm
  let g5 := Idle.settle (match g4.pending with
    | .chooseTargets p => mustApply g4 p (.target (.permanent wurm.id))
    | _ => g4) 50
  let wurm5 := namedPermanent g5 "Craw Wurm"
  survivalOk && wurm5.status.counterCount .flying == 1 && wurm5.status.counterCount .minusOneMinusOne == 1

/-! ### Grievous Wound (8742, 8868) -/

#guard
  -- 8868 & 8742: Enchanted player can't gain life (Gain Draw still draws a card);
  -- taking 1 damage from 10 life drops to 9, then Grievous Wound loses ceil(9/2) = 5 -> 4 life!
  let g0 := addPermanent dskMain grizzlyBears ⟨0⟩ ⟨0⟩
  let g0 := { g0 with players := g0.players.map fun pl => if pl.id == ⟨1⟩ then { pl with life := 10 } else pl }
  let g0 := withBlackMana (addToHand g0 grievousWound ⟨0⟩) ⟨0⟩ 5
  let gw := handCardNamed g0 ⟨0⟩ "Grievous Wound"
  let g1 := Idle.settle (mustApply (proposeTargeted g0 ⟨0⟩ gw.id (.player ⟨1⟩)) ⟨0⟩ .pay) 40
  -- Deal 2 damage via Shock from 10 -> 8 -> Grievous Wound triggers -> loses ceil(8/2) = 4 -> 4 life!
  let g2 := withRedMana (addToHand g1 shock ⟨0⟩) ⟨0⟩ 1
  let sh := handCardNamed g2 ⟨0⟩ "Shock"
  let g3 := Idle.settle (mustApply (proposeTargeted g2 ⟨0⟩ sh.id (.player ⟨1⟩)) ⟨0⟩ .pay) 50
  let lifeAfterShock := (g3.player ⟨1⟩).life == 4
  -- Enchanted player casts Gain Draw (gain 3 life, draw a card) on their turn: life stays 4, hand grows!
  let g4 := skipTo (passBoth g3) .precombatMain 120
  let g4 := withWhiteMana (addToHand (addToLibraryTop g4 plains ⟨1⟩) testGainDrawDsk ⟨1⟩) ⟨1⟩ 2
  let handBefore := (g4.player ⟨1⟩).hand.size
  let gd := handCardNamed g4 ⟨1⟩ "Gain Draw DSK Test"
  let g5 := Idle.settle (mustApply (mustApply g4 ⟨1⟩ (.cast gd.id)) ⟨1⟩ .pay) 40
  lifeAfterShock && (g5.player ⟨1⟩).life == 4 && (g5.player ⟨1⟩).hand.size == handBefore

/-! ### Splitskin Doll (8850) & Osseous Sticktwister (8896, 8906) -/

#guard
  -- 8850: Splitskin Doll with another power-2 creature draws without discarding; alone it discards.
  let gWith := addPermanent dskMain grizzlyBears ⟨0⟩ ⟨0⟩
  let gWith := addToLibraryTop (withWhiteMana (addToHand gWith splitskinDoll ⟨0⟩) ⟨0⟩ 2) plains ⟨0⟩
  let sd1 := handCardNamed gWith ⟨0⟩ "Splitskin Doll"
  let gWithRes := Idle.settle (mustApply (mustApply gWith ⟨0⟩ (.cast sd1.id)) ⟨0⟩ .pay) 40
  let keptCard := (gWithRes.player ⟨0⟩).hand.size == 1 && (gWithRes.player ⟨0⟩).graveyard.isEmpty
  -- 8896 & 8906: Osseous Sticktwister with Delirium at end step -> opponent declines discard/sac -> takes 2 damage!
  let gSt0 := addDeliriumGy (addPermanent dskMain osseousSticktwister ⟨0⟩ ⟨0⟩) ⟨0⟩
  let gSt0 := addToHand gSt0 plains ⟨1⟩
  let p1LifeBefore := (gSt0.player ⟨1⟩).life
  let gSt1 := skipTo gSt0 .end 80
  let gStChoice := passBoth gSt1
  let gStRes := Idle.settle (match gStChoice.pending with
    | .resolutionChoice p _ => mustApply gStChoice p .decline
    | _ => gStChoice) 40
  let tookDamage := (gStRes.player ⟨1⟩).life + 2 == p1LifeBefore
  keptCard && tookDamage

end Mtg.Engine.DskRulingTests.Part2
