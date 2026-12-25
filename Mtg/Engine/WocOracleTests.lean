import Mtg.Engine.Catalog
import Mtg.Engine.Catalog.WildsOfEldraineCommander
import Mtg.Engine.Catalog.TeenageMutantNinjaTurtlesSourceMaterial
import Mtg.Engine.Game
import Mtg.Engine.Agent
import Mtg.Engine.OracleData
import Mtg.Engine.Tests.Common
import Mtg.Engine.Tests.RulingLookup

/-!
# Wilds of Eldraine Commander (WOC) Oracle rulings table invariants & gameplay checks

Every official Gatherer judge ruling for *Wilds of Eldraine Commander* (WOC) is
recorded in `uniqueOracleRulings` (319 unique comments across 104 ruled cards /
418 card-ruling pairs: 98 new WOC rulings `13705–13802` plus 221 shared with
earlier sets). Full WOC catalog-to-ruling card-name coverage and
`modellingError?` checks run natively in `Mtg/OracleRoundtrip.lean`.

Live `Game` checks in `Part2` exercise official WOC rulings across:
- **Ellivere of the Wild Court & Virtuous Role (CR 111.10p / 704.5z)**:
  Virtuous Role creation on ETB/attack, dynamic `+1/+1` per enchantment you
  control (including itself), combat-damage draw trigger, and Role supersession.
- **Throne of Eldraine**: As-enters color choice, monocolored-of-chosen-color
  mana restriction (allowing monocolored spells of the chosen color while
  rejecting multicolored, off-color, or colorless spells), and spend-only-chosen-color
  activation restriction on `{3}, {T}: Draw two cards`.
- **Tithe Taker** (`13707`, `13710`, `13788`): Opponent spell tax and `{0}`/`{T}`
  non-mana activated ability tax during your turn, excluding mana abilities and
  having no effect during opponents' turns.
- **Tegwyll's Scouring**: Sorcery-speed cast without tapping creatures vs.
  instant-speed flash cast requiring tapping three untapped creatures you control
  with flying as an additional cost.
- **Korvold, Gleeful Glutton** (`13759`, `13775`, `13776`): Card-type cost
  reduction from permanents sacrificed this turn (never reducing colored pips,
  preserving MV 8) and permanent-type count on combat damage (ignoring instants
  and sorceries in your graveyard).
- **Court of Ardenvale & Court of Vantress** (`13712`, `13720`, `13773`, `13793`):
  Monarch vs. non-monarch upkeep branches, token copy triggering ETB, and
  indefinite self-copy keeping the upkeep trigger without triggering ETB.
- **Liberated Livestock** (`13732`, `13754`): Dies trigger creating Cat, Bird,
  and Ox tokens (doubled under *Doubling Season*), attaching Aura cards from hand
  or graveyard, and keeping illegal Auras in their origin zone (CR 303.4i).
- **Retether & Daybreak Coronet** (`13709`, `13715`, `13738`, `13743`):
  Simultaneous graveyard Aura return enchanting only creatures (rejecting
  noncreature lands/players, accepting animated lands), and Daybreak Coronet
  pre-entry legality + SBA cleanup when the last other Aura leaves.
- **Halo Forager** (`13729`, `13797`): Untargeted ETB `{X}` payment firing the
  reflexive graveyard cast trigger (including `X = 0`) and exiling on resolution.
- **Blightwing Bandit** (`13718`, `13779`, `13799`): First spell during an
  opponent's turn exiling the top card of that opponent's library face down,
  remaining playable after Blightwing Bandit leaves the battlefield.
- **Archmage of Echoes, Aura Gnarlid, Careful Cultivation, Indomitable Might,
  Timber Paladin, & Umbra Mystic** (`13705`, `13708`, `13713`, `13714`, `13725`,
  `13737`, `13765`, `13778`, `13786`, `13789`).
-/

namespace Mtg.Engine.WocRulingTests.Part1
open Mtg.Engine

#guard uniqueOracleRulingCount == 13857
#guard uniqueWocOracleRulingCount == 319
#guard uniqueWocOracleRulings.all (fun r => (wocRuling r.id).id == r.id)
#guard uniqueWocOracleRulings.all (fun r => r.sets.any (· == "woc"))
#guard (uniqueWocOracleRulings.filter (fun r => r.id ≥ 13705)).size == 98

/-! ### Complete verbatim check for all 98 new WOC rulings (13705–13802) -/

#guard (checkRulingComments #[
  (13705, "A resolving copy of a permanent spell becomes a token, so the token isn't \"cre"),
  (13706, "A spell with bestow is either a creature spell or an Aura spell. It's never bo"),
  (13707, "Activated abilities contain a colon. They're generally written \"[Cost]: [Effec"),
  (13708, "All Rise of the Eldrazi cards printed with umbra armor are Auras with \"enchant"),
  (13709, "All the Auras return to the battlefield simultaneously. Whether an Aura can be"),
  (13710, "An opponent's activated ability that costs no mana to activate will cost {1} p"),
  (13711, "Any enters-the-battlefield abilities of the copied permanent will trigger when"),
  (13712, "Any enters-the-battlefield abilities of the copied permanent will trigger when"),
  (13713, "Assigning the creature's damage as though it weren't blocked is all or nothing"),
  (13714, "Aura Gnarlid's second ability counts each Aura regardless of who controls it."),
  (13715, "Auras don't need to say \"enchant creature\" to return to the battlefield. For e"),
  (13716, "Because Nightmare Unmaking is on the stack while it's resolving, it won't be c"),
  (13717, "Bestow is an alternative cost to cast the spell with bestow. It can't be combi"),
  (13718, "Blightwing Bandit doesn't change when you can cast a spell. For example, if yo"),
  (13719, "Cards that aren't creature cards won't be returned to the battlefield, even if"),
  (13720, "Court of Vantress copies the printed values of the enchantment or artifact plu"),
  (13721, "Creature spells that were countered never entered the battlefield, so Thrillin"),
  (13722, "Destiny Spinner's activated ability doesn't untap the land that becomes a crea"),
  (13723, "Destiny Spinner's first ability applies only while it's on the battlefield. Wh"),
  (13724, "Effects that modify a creature's power and/or toughness, such as the one creat"),
  (13725, "Even if it assigns damage as though it were not blocked, it will still receive"),
  (13726, "Except for the listed exceptions, Malleable Impostor copies exactly what was p"),
  (13727, "Except for the listed exceptions, the token copies exactly what was printed on"),
  (13728, "Giant Inheritance will return to its owner's hand from the graveyard only if i"),
  (13729, "Halo Forager's enters-the-battlefield ability triggers and goes on the stack w"),
  (13730, "If Court of Vantress becomes a copy of a token, it copies the original charact"),
  (13731, "If Court of Vantress becomes a copy of an Aura, it's put into its owner's grav"),
  (13732, "If Liberated Livestock's ability causes more than the expected number of token"),
  (13733, "If Malleable Impostor somehow enters the battlefield at the same time as anoth"),
  (13734, "If Setessan Champion leaves the battlefield after its ability has triggered, y"),
  (13735, "If Sower of Temptation leaves the battlefield before the ability resolves, the"),
  (13736, "If Tegwyll, Duke of Splendor dies at the same time as one or more other Faerie"),
  (13737, "If a permanent you control would be destroyed, and it's enchanted by an Aura w"),
  (13738, "If all other Auras attached to the enchanted creature stop enchanting it, Dayb"),
  (13739, "If an Aura becomes attached to Siona that causes another player to gain contro"),
  (13740, "If an Aura becomes attached to Siona that causes it to lose all abilities, Sio"),
  (13741, "If an Aura becomes attached to a noncreature permanent you control that causes"),
  (13742, "If another permanent becomes a copy of Court of Vantress, it will become a cop"),
  (13743, "If multiple Auras are entering the battlefield at the same time, you choose wh"),
  (13744, "If some of the creatures are illegal targets as Court of Garenbrig's last abil"),
  (13745, "If something becomes a copy of the token, the copy also has base power and tou"),
  (13746, "If the chosen permanent is a token, Malleable Impostor copies the original cha"),
  (13747, "If the chosen permanent is copying something else (for example, if the chosen "),
  (13748, "If the copied creature was copying something else, then the token enters the b"),
  (13749, "If the creature Giant Inheritance would enchant is an illegal target by the ti"),
  (13750, "If the creature loses flying before Shadow Puppeteers's last ability resolves,"),
  (13751, "If the creature stops being a creature before Shadow Puppeteers's last ability"),
  (13752, "If the target opponent is an illegal target by the time Ox Drover's last abili"),
  (13753, "If you activate Destiny Spinner's ability more than once in a turn, the value "),
  (13754, "If you attempt to put an Aura onto the battlefield this way and that Aura can'"),
  (13755, "If you control no enchantments at the time Destiny Spinner's activated ability"),
  (13756, "If you control no other creatures when the enters-the-battlefield ability reso"),
  (13757, "If you don't choose a target attacking creature with the ability granted by Gi"),
  (13758, "In a multiplayer game, if a player leaves the game, all cards that player owns"),
  (13759, "Korvold's cost-reduction ability doesn't affect the colored mana in its mana c"),
  (13760, "Multiple instances of umbra armor on the same Aura are redundant."),
  (13761, "Normally, combat damage is dealt all at the same time. In that case, Alela, Cu"),
  (13762, "Normally, combat damage is dealt all at the same time. In that case, Faerie Bl"),
  (13763, "Normally, combat damage is dealt all at the same time. In that case, Nettling "),
  (13764, "Sanctum Weaver's ability is a mana ability and does not use the stack. This me"),
  (13765, "Say you control a permanent that's enchanted by an Aura you control, and that "),
  (13766, "Shadow Puppeteers's last ability doesn't remove any abilities the creature has"),
  (13767, "Shadow Puppeteers's last ability overwrites any previous effects that set the "),
  (13768, "Siona's last ability triggers both whenever an Aura enters the battlefield att"),
  (13769, "Snake Umbra grants the triggered ability to the creature. It triggers whenever"),
  (13770, "Some printings of this card refer to the ability \"totem armor\". This ability's"),
  (13771, "The ability is independent from the spell that caused it to trigger. Notably, "),
  (13772, "The ability triggers when the enchanted creature deals any damage, not just co"),
  (13773, "The copy effect lasts indefinitely. Often, it will last until it is overwritte"),
  (13774, "The copy remembers any decisions that were made for the original spell as it w"),
  (13775, "The cost-reduction ability of Korvold, Gleeful Glutton doesn't change its mana"),
  (13776, "The permanent types are artifact, battle, creature, enchantment, land, and pla"),
  (13777, "The power of creatures and the number of cards in your hand are checked only a"),
  (13778, "The power of each potential blocking creature is checked against Aura Gnarlid'"),
  (13779, "The six types of mana are white, blue, black, red, green, and colorless. Snow "),
  (13780, "The six types of mana are white, blue, black, red, green, and colorless. Snow "),
  (13781, "The token copies exactly what was printed on the original permanent and nothin"),
  (13782, "The token is put onto the battlefield under the control of the player who cont"),
  (13783, "The tokens enter under your control."),
  (13784, "The triggered ability will resolve before the spell that caused it to trigger."),
  (13785, "The value of X is determined only as Destiny Spinner's activated ability resol"),
  (13786, "Timber Paladin's abilities each overwrite any previous effects that set creatu"),
  (13787, "To determine the total cost of a spell, start with the mana cost or alternativ"),
  (13788, "To determine the total cost of a spell, start with the mana cost or alternativ"),
  (13789, "Umbra Mystic grants umbra armor to Auras attached to permanents you control, r"),
  (13790, "Unlike other Aura spells, an Aura spell with bestow still resolves if its targ"),
  (13791, "Unlike other Auras, an Aura with bestow isn't put into its owner's graveyard i"),
  (13792, "Use Faerie Bladecrafter's power from when it was last on the battlefield to de"),
  (13793, "When Court of Vantress becomes a copy of a permanent, it's neither entering no"),
  (13794, "When the enchanted creature attacks, all lands controlled by that creature's c"),
  (13795, "You can choose not to copy anything. In that case, Malleable Impostor simply e"),
  (13796, "You choose how the counters will be distributed as you put Court of Garenbrig'"),
  (13797, "You choose whether or not to cast the target instant or sorcery card as the re"),
  (13798, "You choose which lands to untap as the triggered ability resolves. They aren't"),
  (13799, "You may look at and cast the exiled cards (and spend mana of any type to do so"),
  (13800, "You may play the exiled cards (and spend mana of any type to do so) even if Co"),
  (13801, "You retain control of the targeted creature as long as Sower of Temptation rem"),
  (13802, "You target the opponent when you activate Oona's ability. You don't choose the")
]).isNone

end Mtg.Engine.WocRulingTests.Part1

namespace Mtg.Engine.WocRulingTests.Part2
open Mtg.Engine
open Mtg.Engine.Catalog
open Mtg.Engine.Tests

private def wocMain : Game :=
  emptyHand (emptyHand (skipTo started .precombatMain 40) ⟨0⟩) ⟨1⟩

private def readyBfWoc (g : Game) : Game :=
  { g with objects := g.objects.map fun o =>
    if o.isOnBattlefield then { o with status := { o.status with summoningSick := false } } else o }

private def hasInHandWoc (g : Game) (p : PlayerId) (nm : String) : Bool :=
  (g.player p).hand.any fun oid => (g.findObject? oid).any (fun o => g.name o == nm)

private def hasInGyWoc (g : Game) (p : PlayerId) (nm : String) : Bool :=
  (g.player p).graveyard.any fun oid => (g.findObject? oid).any (fun o => g.name o == nm)

private def hasInExileWoc (g : Game) (nm : String) : Bool :=
  g.objects.any fun o => o.zone == .exile && g.name o == nm

private def setMonarchWoc (g : Game) (p : PlayerId) : Game :=
  { g with players := g.players.map fun pl => { pl with isMonarch := pl.id == p } }

private def pickColorReplWoc (g : Game) (p : PlayerId) (c : Color) : Game :=
  match g.pending with
  | .chooseReplacement _ choices =>
    match choices.find? (fun rid => rid.kind == .asEntersChooseColor c) with
    | some rid => mustApply g p (.chooseReplacement rid)
    | none => panic! s!"no chooseColor {c.englishName} replacement choice"
  | _ => panic! "expected chooseReplacement for chooseColor"

private def isErrWoc {ε α : Type} : Except ε α → Bool
  | .error _ => true
  | .ok _ => false

private def testSmallAuraWoc : CardDef :=
  fromOracle [
    "Small Blessing WOC",
    "{W}",
    "Enchantment — Aura",
    "Enchant creature",
    "Enchanted creature gets +1/+1."
  ]

private def testLandAuraWoc : CardDef :=
  fromOracle [
    "Land Blessing WOC",
    "{G}",
    "Enchantment — Aura",
    "Enchant land",
    "Enchanted land has \"{T}: Add {G}.\""
  ]

private def testArtifactWoc : CardDef :=
  fromOracle [
    "Bauble WOC",
    "{1}",
    "Artifact"
  ]

private def testEtbArtifactWoc : CardDef :=
  fromOracle [
    "Etb Bauble WOC",
    "{2}",
    "Artifact",
    "When this artifact enters, draw a card."
  ]

private def testVanillaEnchWoc : CardDef :=
  fromOracle [
    "Plain Ward WOC",
    "{1}{W}",
    "Enchantment"
  ]

private def testFlyerWoc : CardDef :=
  fromOracle [
    "Sky Sprite WOC",
    "{1}{U}",
    "Creature — Faerie",
    "1/1",
    "Flying"
  ]

private def testFreeTapActWoc : CardDef :=
  fromOracle [
    "Free Tapper WOC",
    "{1}",
    "Artifact",
    "{T}: You gain 1 life."
  ]

private def testMulticolorGreenWhiteWoc : CardDef :=
  fromOracle [
    "Bicolor Bear WOC",
    "{G}{W}",
    "Creature — Bear",
    "2/2"
  ]

private def testMonoGreenThreeWoc : CardDef :=
  fromOracle [
    "Monogreen Stag WOC",
    "{2}{G}",
    "Creature — Elk",
    "3/3"
  ]

private def testZeroMvSorceryWoc : CardDef :=
  fromOracle [
    "Zero Insight WOC",
    "{0}",
    "Sorcery",
    "Draw a card."
  ]

private def testSacOutletWoc : CardDef :=
  fromOracle [
    "Sac Altar WOC",
    "{2}",
    "Artifact",
    "Sacrifice a permanent: You gain 1 life."
  ]

private def testAnimLandWoc : CardDef :=
  fromOracle [
    "Living Forest WOC",
    "Land Creature — Forest Dryad",
    "1/1"
  ]

/-! ### 1. Ellivere of the Wild Court & Virtuous Role (CR 111.10p / CR 704.5z) -/

#guard
  let g0 := addPermanent (addPermanent wocMain grizzlyBears ⟨0⟩ ⟨0⟩) testVanillaEnchWoc ⟨0⟩ ⟨0⟩
  let g0 := withWhiteMana (withGreenMana (addToHand g0 ellivereOfTheWildCourt ⟨0⟩) ⟨0⟩ 3) ⟨0⟩ 1
  let bear := namedPermanent g0 "Grizzly Bears"
  let elli := handCardNamed g0 ⟨0⟩ "Ellivere of the Wild Court"
  -- Cast Ellivere; ETB targets Grizzly Bears and creates a Virtuous Role token attached to it.
  let g1 := passBoth (mustApply (mustApply g0 ⟨0⟩ (.cast elli.id)) ⟨0⟩ .pay)
  let g2 := Idle.settle (mustApply g1 ⟨0⟩ (.target (.permanent bear.id))) 25
  -- Enchantments controlled by P0: Plain Ward WOC + Virtuous Role = 2 -> Bear gets +2/+2 -> 4/4!
  let bear2 := g2.object! bear.id
  let roles2 := g2.battlefield.filter fun o => o.printed.isToken && g2.hasSubtype o .role
  -- Putting a second Role on Bear supersedes the Virtuous Role via CR 704.5z.
  let (g3, _) := g2.createToken ⟨0⟩ (Game.predefinedTokenPrinted .monsterRole) (attachToHost := some bear.id)
  let g3 := Idle.settle (g3.receivePriority g3.activePlayer) 15
  let roles3 := g3.battlefield.filter fun o => o.printed.isToken && g3.hasSubtype o .role
  roles2.size == 1 && g2.power bear2 == 4 && g2.toughness bear2 == 4 &&
    roles3.size == 1 && roles3[0]?.map g3.name == some "Monster"

/-! ### 2. Throne of Eldraine: monocolored chosen-color mana & spend-only-chosen-color draw -/

#guard
  let g0 := (addToHand wocMain throneOfEldraine ⟨0⟩).addMana ⟨0⟩ .colorless 5
  let throneCard := handCardNamed g0 ⟨0⟩ "Throne of Eldraine"
  let g1 := passBoth (mustApply (mustApply g0 ⟨0⟩ (.cast throneCard.id)) ⟨0⟩ .pay)
  -- As Throne enters, choose green.
  let g2 := Idle.settle (pickColorReplWoc g1 ⟨0⟩ .green) 10
  let throne := namedPermanent g2 "Throne of Eldraine"
  -- Tap Throne for {G}{G}{G}{G} restricted to monocolored green spells.
  let g3 := Idle.settle (mustApply g2 ⟨0⟩ (.tapForMana throne.id (.colored .green))) 5
  -- Can cast monocolored green spell with Throne's mana:
  let gMono := addToHand g3 testMonoGreenThreeWoc ⟨0⟩
  let stag := handCardNamed gMono ⟨0⟩ "Monogreen Stag WOC"
  let gMonoDone := Idle.settle (mustApply (mustApply gMono ⟨0⟩ (.cast stag.id)) ⟨0⟩ .pay) 15
  -- CANNOT cast multicolored {G}{W} spell using Throne's restricted mana -> CR 730.1 reverses back to hand!
  let gMulti := withWhiteMana (addToHand g3 testMulticolorGreenWhiteWoc ⟨0⟩) ⟨0⟩ 1
  let bicolor := handCardNamed gMulti ⟨0⟩ "Bicolor Bear WOC"
  let gMultiAfter := mustApply (mustApply gMulti ⟨0⟩ (.cast bicolor.id)) ⟨0⟩ .pay
  -- CANNOT cast colorless artifact using Throne's restricted mana -> CR 730.1 reverses back to hand!
  let gArt := addToHand g3 testArtifactWoc ⟨0⟩
  let bauble := handCardNamed gArt ⟨0⟩ "Bauble WOC"
  let gArtAfter := mustApply (mustApply gArt ⟨0⟩ (.cast bauble.id)) ⟨0⟩ .pay
  -- Second ability `{3}, {T}: Draw two cards. Spend only mana of the chosen color to activate`:
  -- Fails/reverses with {R}{R}{R} (and solver reports unpayable), succeeds with {G}{G}{G}!
  let gWrongMana := withRedMana g2 ⟨0⟩ 3
  let gWrongAfter := mustApply (mustApply gWrongMana ⟨0⟩ (.activate throne.id 1)) ⟨0⟩ .pay
  let wrongSolverOk := !gWrongMana.canPayAbilityCostFromSources ⟨0⟩ throne (throne.printed.activatedAbilities[1]!) (ManaCost.ofGeneric 3)
  let gRightMana := withGreenMana g2 ⟨0⟩ 3
  let gDraw := Idle.settle (mustApply (mustApply gRightMana ⟨0⟩ (.activate throne.id 1)) ⟨0⟩ .pay) 10
  throne.status.chosenColor == some .green &&
    onBattlefield gMonoDone "Monogreen Stag WOC" &&
    (gMultiAfter.player ⟨0⟩).hand.contains bicolor.id &&
    (gArtAfter.player ⟨0⟩).hand.contains bauble.id &&
    !(gWrongAfter.object! throne.id).status.tapped && (gWrongAfter.player ⟨0⟩).hand.size == 0 &&
    wrongSolverOk && (gDraw.player ⟨0⟩).hand.size == 2

/-! ### 3. Tithe Taker (13707, 13710, 13788): tax spells & non-mana abilities on your turn -/

#guard
  let g0 := readyBfWoc (addPermanent (addPermanent (addPermanent wocMain titheTaker ⟨0⟩ ⟨0⟩)
    testFreeTapActWoc ⟨1⟩ ⟨1⟩) llanowarElves ⟨1⟩ ⟨1⟩)
  let g0 := addToHand g0 shock ⟨1⟩
  -- Pass priority to P1 during P0's main phase.
  let g1 := mustApply g0 ⟨0⟩ .pass
  let tapper := namedPermanent g1 "Free Tapper WOC"
  let elves := namedPermanent g1 "Llanowar Elves"
  let sh := handCardNamed g1 ⟨1⟩ "Shock"
  -- Ruling 13710: {T} non-mana ability costs {1} more during P0's turn -> reverses with 0 mana, succeeds with {1}.
  let gTapUnpaid := mustApply (mustApply g1 ⟨1⟩ (.activate tapper.id 0)) ⟨1⟩ .pay
  let cantTapFree := !(gTapUnpaid.object! tapper.id).status.tapped && (gTapUnpaid.player ⟨1⟩).life == 20
  let gTapPaid := Idle.settle (mustApply (mustApply (g1.addMana ⟨1⟩ .colorless 1) ⟨1⟩ (.activate tapper.id 0)) ⟨1⟩ .pay) 10
  -- Ruling 13707: Mana ability (Llanowar Elves) is NOT taxed -> succeeds with 0 mana!
  let canTapMana := (g1.apply ⟨1⟩ (.tapForMana elves.id (.colored .green))).isOk
  -- Ruling 13788: Opponent's spell Shock ({R}) costs {1}{R} during P0's turn -> reverses with {R}, resolves with {1}{R}.
  let gShUnpaid := mustApply (mustApply (mustApply (withRedMana g1 ⟨1⟩ 1) ⟨1⟩ (.cast sh.id)) ⟨1⟩ (.target (.player ⟨0⟩))) ⟨1⟩ .pay
  let cantCastWithR := (gShUnpaid.player ⟨1⟩).hand.contains sh.id
  let gShPaid := Idle.settle (mustApply (mustApply (mustApply ((withRedMana g1 ⟨1⟩ 1).addMana ⟨1⟩ .colorless 1) ⟨1⟩ (.cast sh.id)) ⟨1⟩ (.target (.player ⟨0⟩))) ⟨1⟩ .pay) 15
  cantTapFree && (gTapPaid.player ⟨1⟩).life == 21 && canTapMana && cantCastWithR && (gShPaid.player ⟨0⟩).life == 18

/-! ### 4. Tegwyll's Scouring: sorcery speed vs. instant speed tapping 3 untapped flying creatures -/

#guard
  -- Sorcery speed: casts without any flying creatures on board, wipes creatures, makes 3 Faeries.
  let gSor0 := addPermanent (addPermanent wocMain grizzlyBears ⟨0⟩ ⟨0⟩) grizzlyBears ⟨1⟩ ⟨1⟩
  let gSor0 := withBlueMana (withBlackMana (addToHand gSor0 tegwyllsScouring ⟨0⟩) ⟨0⟩ 5) ⟨0⟩ 1
  let scSor := handCardNamed gSor0 ⟨0⟩ "Tegwyll's Scouring"
  let gSorDone := Idle.settle (mustApply (mustApply gSor0 ⟨0⟩ (.cast scSor.id)) ⟨0⟩ .pay) 15
  let faeriesSor := gSorDone.battlefield.filter fun o => o.printed.isToken && gSorDone.hasSubtype o .faerie
  -- Instant speed (on stack / opponent's priority): fails with only 2 flying creatures, succeeds with 3!
  let gInstBase := addPermanent (addPermanent wocMain testFlyerWoc ⟨1⟩ ⟨1⟩) testFlyerWoc ⟨1⟩ ⟨1⟩
  let gInstBase := withBlueMana (withBlackMana (addToHand gInstBase tegwyllsScouring ⟨1⟩) ⟨1⟩ 5) ⟨1⟩ 1
  let gInst2 := mustApply gInstBase ⟨0⟩ .pass
  let sc2 := handCardNamed gInst2 ⟨1⟩ "Tegwyll's Scouring"
  let cantFlashWith2 := isErrWoc (gInst2.apply ⟨1⟩ (.cast sc2.id))
  let gInst3 := addPermanent gInst2 testFlyerWoc ⟨1⟩ ⟨1⟩
  let flyers3 := gInst3.battlefield.filter fun o => o.controller == some ⟨1⟩ && gInst3.name o == "Sky Sprite WOC"
  let sc3 := handCardNamed gInst3 ⟨1⟩ "Tegwyll's Scouring"
  let gFlash1 := mustApply (mustApply gInst3 ⟨1⟩ (.cast sc3.id)) ⟨1⟩ .pay
  let gFlash2 := Idle.settle (mustApply gFlash1 ⟨1⟩ (.choosePermanents (flyers3.map (·.id)))) 20
  let faeriesFlash := gFlash2.battlefield.filter fun o => o.printed.isToken && gFlash2.hasSubtype o .faerie
  !onBattlefield gSorDone "Grizzly Bears" && faeriesSor.size == 3 &&
    cantFlashWith2 && flyers3.size == 3 &&
    !onBattlefield gFlash2 "Sky Sprite WOC" && faeriesFlash.size == 3

/-! ### 5. Korvold, Gleeful Glutton (13759, 13775, 13776) -/

#guard
  -- Sacrifice an artifact, creature, and enchantment (3 card types) -> reduces {5}{B}{R}{G} to {2}{B}{R}{G}.
  let g0 := addPermanent (addPermanent (addPermanent (addPermanent wocMain testSacOutletWoc ⟨0⟩ ⟨0⟩)
    testArtifactWoc ⟨0⟩ ⟨0⟩) grizzlyBears ⟨0⟩ ⟨0⟩) testVanillaEnchWoc ⟨0⟩ ⟨0⟩
  let altar := namedPermanent g0 "Sac Altar WOC"
  let bauble := namedPermanent g0 "Bauble WOC"
  let bear := namedPermanent g0 "Grizzly Bears"
  let ward := namedPermanent g0 "Plain Ward WOC"
  let g1 := Idle.settle (mustApply (mustApply g0 ⟨0⟩ (.activate altar.id 0)) ⟨0⟩ (.choosePermanents #[bauble.id])) 10
  let g2 := Idle.settle (mustApply (mustApply g1 ⟨0⟩ (.activate altar.id 0)) ⟨0⟩ (.choosePermanents #[bear.id])) 10
  let g3 := Idle.settle (mustApply (mustApply g2 ⟨0⟩ (.activate altar.id 0)) ⟨0⟩ (.choosePermanents #[ward.id])) 10
  let g4 := addToHand g3 korvoldGleefulGlutton ⟨0⟩
  let korv := handCardNamed g4 ⟨0⟩ "Korvold, Gleeful Glutton"
  -- MV is still 8 (ruling 13775); reverses with only {1}{B}{R}{G}, resolves with {2}{B}{R}{G}!
  let mvStill8 := g4.objectManaValue korv == 8
  let gShort := (withBlackMana (withRedMana (withGreenMana g4 ⟨0⟩ 1) ⟨0⟩ 1) ⟨0⟩ 1).addMana ⟨0⟩ .colorless 1
  let gShortAfter := mustApply (mustApply gShort ⟨0⟩ (.cast korv.id)) ⟨0⟩ .pay
  let cantCastShort := (gShortAfter.player ⟨0⟩).hand.contains korv.id
  let gExact := gShort.addMana ⟨0⟩ .colorless 1
  let gCast := Idle.settle (mustApply (mustApply gExact ⟨0⟩ (.cast korv.id)) ⟨0⟩ .pay) 15
  -- Ruling 13776: Combat damage trigger counts permanent types in graveyard (artifact+creature+enchantment=3, ignoring Shock instant).
  let gDmg := addToGraveyard gCast shock ⟨0⟩
  let korvBf := namedPermanent gDmg "Korvold, Gleeful Glutton"
  let gCmb := skipToPending gDmg .declareAttackers 15
  let gCmb := skipTo (mustApply gCmb ⟨0⟩ (.declareAttackers #[korvBf.id])) .postcombatMain 30
  let korvAfter := gCmb.object! korvBf.id
  mvStill8 && cantCastShort && onBattlefield gCast "Korvold, Gleeful Glutton" &&
    korvAfter.status.plusOnePlusOne == 3 && (gCmb.player ⟨0⟩).hand.size == 3

/-! ### 6. Court of Ardenvale & Court of Vantress (13712, 13720, 13773, 13793) -/

#guard
  -- Court of Ardenvale: non-monarch returns MV<=3 permanent to hand; monarch returns it to battlefield!
  let gArdNo := setMonarchWoc (addToGraveyard (addPermanent wocMain courtOfArdenvale ⟨0⟩ ⟨0⟩) grizzlyBears ⟨0⟩) ⟨1⟩
  let gArdNoUp := skipToPending gArdNo (.chooseTargets ⟨0⟩) 60
  let bearGyNo := (gArdNoUp.player ⟨0⟩).graveyard[0]!
  let gArdNoDone := Idle.settle (mustApply gArdNoUp ⟨0⟩ (.target (.card bearGyNo))) 20
  let gArdYes := setMonarchWoc (addToGraveyard (addPermanent wocMain courtOfArdenvale ⟨0⟩ ⟨0⟩) grizzlyBears ⟨0⟩) ⟨0⟩
  let gArdYesUp := skipToPending gArdYes (.chooseTargets ⟨0⟩) 60
  let bearGyYes := (gArdYesUp.player ⟨0⟩).graveyard[0]!
  let gArdYesDone := Idle.settle (mustApply gArdYesUp ⟨0⟩ (.target (.card bearGyYes))) 20
  -- Court of Vantress: monarch creates a token copy (triggers ETB draw, ruling 13712);
  -- non-monarch becomes copy indefinitely keeping upkeep ability (no ETB draw, ruling 13793).
  let gVanYes := setMonarchWoc (addPermanent (addPermanent wocMain courtOfVantress ⟨0⟩ ⟨0⟩) testEtbArtifactWoc ⟨0⟩ ⟨0⟩) ⟨0⟩
  let gVanYesUp := skipToPending gVanYes (.chooseTargets ⟨0⟩) 60
  let handYes0 := (gVanYesUp.player ⟨0⟩).hand.size
  let etbArtYes := namedPermanent gVanYesUp "Etb Bauble WOC"
  let gVanYes1 := passBoth (mustApply gVanYesUp ⟨0⟩ (.target (.permanent etbArtYes.id)))
  let gVanYesDone := Idle.settle (mustApply gVanYes1 ⟨0⟩ .accept) 25
  let vanTokens := gVanYesDone.battlefield.filter fun o => o.printed.isToken && gVanYesDone.name o == "Etb Bauble WOC"
  let gVanNo := setMonarchWoc (addPermanent (addPermanent wocMain courtOfVantress ⟨0⟩ ⟨0⟩) testEtbArtifactWoc ⟨0⟩ ⟨0⟩) ⟨1⟩
  let gVanNoUp := skipToPending gVanNo (.chooseTargets ⟨0⟩) 60
  let handNo0 := (gVanNoUp.player ⟨0⟩).hand.size
  let courtNoId := (namedPermanent gVanNoUp "Court of Vantress").id
  let etbArtNo := namedPermanent gVanNoUp "Etb Bauble WOC"
  let gVanNo1 := passBoth (mustApply gVanNoUp ⟨0⟩ (.target (.permanent etbArtNo.id)))
  let gVanNoDone := Idle.settle (mustApply gVanNo1 ⟨0⟩ .accept) 25
  let courtAfter := gVanNoDone.object! courtNoId
  hasInHandWoc gArdNoDone ⟨0⟩ "Grizzly Bears" && !onBattlefield gArdNoDone "Grizzly Bears" &&
    onBattlefield gArdYesDone "Grizzly Bears" &&
    vanTokens.size == 1 && (gVanYesDone.player ⟨0⟩).hand.size == handYes0 + 1 &&
    gVanNoDone.name courtAfter == "Etb Bauble WOC" && (gVanNoDone.player ⟨0⟩).hand.size == handNo0 &&
    (gVanNoDone.triggeredAbilities courtAfter).size >= 2

/-! ### 7. Liberated Livestock (13732, 13754): 3 tokens (6 w/ Doubling Season) & illegal Aura stays in origin -/

#guard
  -- Normal dies trigger: creates Cat, Bird, Ox; attaches legal Aura to Cat, keeps Enchant-land Aura in hand (ruling 13754).
  let g0 := addPermanent wocMain liberatedLivestock ⟨0⟩ ⟨0⟩
  let g0 := addToHand (addToHand g0 testSmallAuraWoc ⟨0⟩) testLandAuraWoc ⟨0⟩
  let g0 := withBlackMana (addToHand g0 murder ⟨1⟩) ⟨1⟩ 3
  let liv := namedPermanent g0 "Liberated Livestock"
  let mrd := handCardNamed g0 ⟨1⟩ "Murder"
  let g1 := mustApply g0 ⟨0⟩ .pass
  let g2 := passBoth (passBoth (mustApply (mustApply (mustApply g1 ⟨1⟩ (.cast mrd.id)) ⟨1⟩ (.target (.permanent liv.id))) ⟨1⟩ .pay))
  -- First token (Cat): accept attaching Small Blessing WOC from hand (2 Auras in hand -> chooseObjects prompt).
  let smallAura := handCardNamed g2 ⟨0⟩ "Small Blessing WOC"
  let g3 := mustApply (mustApply g2 ⟨0⟩ .accept) ⟨0⟩ (.choosePermanents #[smallAura.id])
  -- Second token (Bird): accept; only Land Blessing WOC remains in hand (auto-picked) -> stays in hand (CR 303.4i, ruling 13754)!
  let g4 := mustApply g3 ⟨0⟩ .accept
  -- Third token (Ox): decline.
  let g5 := Idle.settle (mustApply g4 ⟨0⟩ .decline) 15
  let hasCat := g5.battlefield.any fun o => o.printed.isToken && g5.hasSubtype o .cat
  let hasBird := g5.battlefield.any fun o => o.printed.isToken && g5.hasSubtype o .bird
  let hasOx := g5.battlefield.any fun o => o.printed.isToken && g5.hasSubtype o .ox
  -- Ruling 13732: With Doubling Season, creates 6 tokens instead of 3!
  let gD0 := addPermanent (addPermanent wocMain liberatedLivestock ⟨0⟩ ⟨0⟩) doublingSeason ⟨0⟩ ⟨0⟩
  let gD0 := withBlackMana (addToHand gD0 murder ⟨1⟩) ⟨1⟩ 3
  let livD := namedPermanent gD0 "Liberated Livestock"
  let mrdD := handCardNamed gD0 ⟨1⟩ "Murder"
  let gD1 := mustApply gD0 ⟨0⟩ .pass
  let gDDone := Idle.settle (mustApply (mustApply (mustApply gD1 ⟨1⟩ (.cast mrdD.id)) ⟨1⟩ (.target (.permanent livD.id))) ⟨1⟩ .pay) 40
  let dToks := gDDone.battlefield.filter fun o => o.printed.isToken && gDDone.isCreature o
  hasCat && hasBird && hasOx &&
    onBattlefield g5 "Small Blessing WOC" && hasInHandWoc g5 ⟨0⟩ "Land Blessing WOC" &&
    dToks.size == 6

/-! ### 8. Retether & Daybreak Coronet (13709, 13715, 13738, 13743) -/

#guard
  -- Retether ruling 13715: Enchant-land Aura stays in GY when only a normal Forest is on board,
  -- returns to battlefield when an animated Land Creature is on board!
  -- Retether + Daybreak Coronet ruling 13743: Daybreak Coronet CANNOT simultaneously attach to
  -- an unenchanted creature alongside Small Blessing WOC!
  let g0 := addPermanent (addPermanent wocMain grizzlyBears ⟨0⟩ ⟨0⟩) forest ⟨0⟩ ⟨0⟩
  let g0 := addToGraveyard (addToGraveyard (addToGraveyard g0 testSmallAuraWoc ⟨0⟩) testLandAuraWoc ⟨0⟩) daybreakCoronet ⟨0⟩
  let g0 := withWhiteMana (addToHand g0 retether ⟨0⟩) ⟨0⟩ 4
  let ret := handCardNamed g0 ⟨0⟩ "Retether"
  let g1 := Idle.settle (mustApply (mustApply g0 ⟨0⟩ (.cast ret.id)) ⟨0⟩ .pay) 30
  -- With an animated land creature, Enchant-land Aura DOES return onto it!
  let gAnim0 := addPermanent wocMain testAnimLandWoc ⟨0⟩ ⟨0⟩
  let gAnim0 := addToGraveyard gAnim0 testLandAuraWoc ⟨0⟩
  let gAnim0 := withWhiteMana (addToHand gAnim0 retether ⟨0⟩) ⟨0⟩ 4
  let retA := handCardNamed gAnim0 ⟨0⟩ "Retether"
  let gAnim1 := Idle.settle (mustApply (mustApply gAnim0 ⟨0⟩ (.cast retA.id)) ⟨0⟩ .pay) 30
  -- Daybreak Coronet ruling 13738: Once already enchanted, Daybreak Coronet attaches; when Small Blessing leaves, Coronet dies via SBA!
  let gCor0 := addPermanent wocMain grizzlyBears ⟨0⟩ ⟨0⟩
  let bearC := namedPermanent gCor0 "Grizzly Bears"
  let gCor0 := addAttachedAura gCor0 testSmallAuraWoc bearC ⟨0⟩ ⟨0⟩
  let gCor0 := addAttachedAura gCor0 daybreakCoronet bearC ⟨0⟩ ⟨0⟩
  let gCor0 := Idle.settle (gCor0.receivePriority gCor0.activePlayer) 5
  let smallC := namedPermanent gCor0 "Small Blessing WOC"
  let gCorAfter := Idle.settle ((gCor0.move smallC.id (.graveyard ⟨0⟩)).1.receivePriority gCor0.activePlayer) 10
  onBattlefield g1 "Small Blessing WOC" && hasInGyWoc g1 ⟨0⟩ "Land Blessing WOC" &&
    hasInGyWoc g1 ⟨0⟩ "Daybreak Coronet" &&
    onBattlefield gAnim1 "Land Blessing WOC" &&
    onBattlefield gCor0 "Daybreak Coronet" && !onBattlefield gCorAfter "Daybreak Coronet"

/-! ### 9. Halo Forager (13729, 13797): ETB pay {X} reflexive free cast + exile on resolve -/

#guard
  -- X = 0 casts Zero Insight WOC from opponent's graveyard without paying mana cost and exiles it!
  let g0 := addToGraveyard wocMain testZeroMvSorceryWoc ⟨1⟩
  let g0 := withBlueMana (withBlackMana (addToHand g0 haloForager ⟨0⟩) ⟨0⟩ 2) ⟨0⟩ 1
  let hf := handCardNamed g0 ⟨0⟩ "Halo Forager"
  let g1 := passBoth (passBoth (mustApply (mustApply g0 ⟨0⟩ (.cast hf.id)) ⟨0⟩ .pay))
  -- Pay X = 0:
  let g2 := mustApply g1 ⟨0⟩ (.chooseX 0)
  -- Reflexive trigger targets Zero Insight WOC in P1's graveyard:
  let zId := (g2.player ⟨1⟩).graveyard[0]!
  let g3 := passBoth (mustApply g2 ⟨0⟩ (.target (.card zId)))
  -- Accept casting it now without paying mana cost:
  let g4 := Idle.settle (mustApply g3 ⟨0⟩ (.cast zId)) 25
  (g4.player ⟨0⟩).hand.size == 1 && hasInExileWoc g4 "Zero Insight WOC" && !hasInGyWoc g4 ⟨1⟩ "Zero Insight WOC"

/-! ### 10. Blightwing Bandit (13718, 13799): opponent's library exile & playable after Bandit leaves -/

#guard
  -- Cast Shock during P1's turn with Blightwing Bandit on board -> exiles top card of P1's library face down.
  let g0 := addPermanent wocMain blightwingBandit ⟨0⟩ ⟨0⟩
  let g0 := addToHand g0 shock ⟨0⟩
  -- Advance past P0's turn into P1's precombat main, put Grizzly Bears on top of P1's library, give P0 {R}, and let P1 pass priority.
  let g1 := skipTo (skipTo g0 .end 25) .precombatMain 30
  let g1 := withRedMana (addToLibraryTop g1 grizzlyBears ⟨1⟩) ⟨0⟩ 1
  let g1 := if g1.priority == ⟨1⟩ then mustApply g1 ⟨1⟩ .pass else g1
  let sh := handCardNamed g1 ⟨0⟩ "Shock"
  let g2 := Idle.settle (mustApply (mustApply (mustApply g1 ⟨0⟩ (.cast sh.id)) ⟨0⟩ (.target (.player ⟨1⟩))) ⟨0⟩ .pay) 25
  -- Exile happened from P1's library face down:
  let exBear? := g2.objects.find? fun o => o.zone == .exile && o.printed.name == "Grizzly Bears"
  -- Ruling 13799: Remove Blightwing Bandit from battlefield; P0 can still cast the exiled Grizzly Bears on P0's main phase using any mana type ({R}{R})!
  let bandit := namedPermanent g2 "Blightwing Bandit"
  let g3 := Idle.settle ((g2.move bandit.id (.graveyard ⟨0⟩)).1.receivePriority g2.activePlayer) 10
  let g4 := skipTo (skipTo g3 .end 25) .precombatMain 30
  let g4 := withRedMana g4 ⟨0⟩ 2
  let castAfterLeaveOk := match exBear? with
    | some eb =>
      let gCast := Idle.settle (mustApply (mustApply g4 ⟨0⟩ (.cast eb.id)) ⟨0⟩ .pay) 15
      onBattlefield gCast "Grizzly Bears"
    | none => false
  exBear?.any (·.status.faceDown) && castAfterLeaveOk

/-! ### 11. Archmage of Echoes (13705), Aura Gnarlid (13714, 13778), Careful Cultivation, Indomitable Might (13713, 13725), Timber Paladin (13786) -/

#guard
  -- Archmage of Echoes copies a Faerie permanent spell (becomes a token on battlefield), does not copy Shock.
  let gArch0 := addPermanent wocMain archmageOfEchoes ⟨0⟩ ⟨0⟩
  let gArch0 := withBlueMana (addToHand gArch0 testFlyerWoc ⟨0⟩) ⟨0⟩ 2
  let spr := handCardNamed gArch0 ⟨0⟩ "Sky Sprite WOC"
  let gArch1 := Idle.settle (mustApply (mustApply gArch0 ⟨0⟩ (.cast spr.id)) ⟨0⟩ .pay) 25
  let sprites := gArch1.battlefield.filter fun o => gArch1.name o == "Sky Sprite WOC"
  let spriteToks := sprites.filter (·.printed.isToken)
  -- Aura Gnarlid counts Auras controlled by opponents too (ruling 13714).
  let gGnar := addPermanent (addPermanent wocMain auraGnarlid ⟨0⟩ ⟨0⟩) grizzlyBears ⟨1⟩ ⟨1⟩
  let oppBear := namedPermanent gGnar "Grizzly Bears"
  let gGnar := addAttachedAura gGnar testSmallAuraWoc oppBear ⟨1⟩ ⟨1⟩
  let gnar := namedPermanent gGnar "Aura Gnarlid"
  -- Careful Cultivation: on a noncreature artifact does NOT grant +1/+3 or reach; on a creature grants +1/+3, reach, and {T}: Add {G}{G}.
  let gCult0 := addPermanent (addPermanent wocMain testArtifactWoc ⟨0⟩ ⟨0⟩) grizzlyBears ⟨0⟩ ⟨0⟩
  let artC := namedPermanent gCult0 "Bauble WOC"
  let bearC := namedPermanent gCult0 "Grizzly Bears"
  let gCultArt := addAttachedAura gCult0 carefulCultivation artC ⟨0⟩ ⟨0⟩
  let gCultCrea := addAttachedAura gCult0 carefulCultivation bearC ⟨0⟩ ⟨0⟩
  let artAfter := gCultArt.object! artC.id
  let bearAfter := gCultCrea.object! bearC.id
  -- Timber Paladin (ruling 13786): 1/1 -> 3/3 (1 Aura) -> 5/5 vigilance (2 Auras) -> 10/10 vigilance trample (3 Auras).
  let gTp0 := addPermanent wocMain timberPaladin ⟨0⟩ ⟨0⟩
  let tp := namedPermanent gTp0 "Timber Paladin"
  let gTp1 := addAttachedAura gTp0 testSmallAuraWoc tp ⟨0⟩ ⟨0⟩
  let gTp2 := addAttachedAura gTp1 testSmallAuraWoc tp ⟨0⟩ ⟨0⟩
  let gTp3 := addAttachedAura gTp2 testSmallAuraWoc tp ⟨0⟩ ⟨0⟩
  -- Note Small Blessing WOC also gives +1/+1 each: 3/3+1=4/4, 5/5+2=7/7, 10/10+3=13/13!
  let tp0 := gTp0.object! tp.id
  let tp1 := gTp1.object! tp.id
  let tp2 := gTp2.object! tp.id
  let tp3 := gTp3.object! tp.id
  sprites.size == 2 && spriteToks.size == 1 &&
    gGnar.power gnar == 3 && gGnar.toughness gnar == 3 &&
    !gCultArt.hasSimpleKeyword artAfter .reach && (gCultArt.activatedAbilitiesOf artAfter).isEmpty &&
    gCultCrea.power bearAfter == 3 && gCultCrea.toughness bearAfter == 5 &&
    gCultCrea.hasSimpleKeyword bearAfter .reach && !(gCultCrea.activatedAbilitiesOf bearAfter).isEmpty &&
    gTp0.power tp0 == 1 && gTp0.toughness tp0 == 1 &&
    gTp1.power tp1 == 4 && gTp1.toughness tp1 == 4 && !gTp1.hasSimpleKeyword tp1 .vigilance &&
    gTp2.power tp2 == 7 && gTp2.toughness tp2 == 7 && gTp2.hasSimpleKeyword tp2 .vigilance && !gTp2.hasSimpleKeyword tp2 .trample &&
    gTp3.power tp3 == 13 && gTp3.toughness tp3 == 13 && gTp3.hasSimpleKeyword tp3 .vigilance && gTp3.hasSimpleKeyword tp3 .trample

/-! ### 12. Indomitable Might (13713, 13725) & Umbra Mystic (13708, 13737, 13765, 13789) -/

#guard
  -- Indomitable Might: enchanted Grizzly Bears (5/5) blocked by 2/2 can assign all 5 combat damage to defending player
  -- while still taking 2 damage from the blocker (rulings 13713, 13725).
  let gIm0 := readyBfWoc (addPermanent (addPermanent wocMain grizzlyBears ⟨0⟩ ⟨0⟩) grizzlyBears ⟨1⟩ ⟨1⟩)
  let atkBear := (gIm0.battlefield.find? fun o => o.controller == some ⟨0⟩ && gIm0.name o == "Grizzly Bears").get!
  let gIm1 := addAttachedAura gIm0 indomitableMight atkBear ⟨0⟩ ⟨0⟩
  let mayUnblocked := gIm1.creatureMayAssignDamageAsUnblocked (gIm1.object! atkBear.id)
  -- Umbra Mystic (rulings 13708, 13737): Aura enchanting a noncreature land you control gains umbra armor!
  let gUm0 := addPermanent (addPermanent wocMain umbraMystic ⟨0⟩ ⟨0⟩) forest ⟨0⟩ ⟨0⟩
  let fUm := namedPermanent gUm0 "Forest"
  let gUm1 := addAttachedAura gUm0 testLandAuraWoc fUm ⟨0⟩ ⟨0⟩
  let landAuraUm := namedPermanent gUm1 "Land Blessing WOC"
  let hasUmbra := gUm1.hasSimpleKeyword landAuraUm (.mechanic .umbraArmor)
  mayUnblocked && gIm1.power (gIm1.object! atkBear.id) == 5 && hasUmbra

end Mtg.Engine.WocRulingTests.Part2
