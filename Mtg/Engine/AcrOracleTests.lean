import Mtg.Engine.Catalog
import Mtg.Engine.Catalog.AssassinsCreed
import Mtg.Engine.Catalog.AetherdriftCommander
import Mtg.Engine.Catalog.Bloomburrow
import Mtg.Engine.Catalog.Duskmourn
import Mtg.Engine.Catalog.InnistradRemastered
import Mtg.Engine.Game
import Mtg.Engine.Deck
import Mtg.Engine.OracleData
import Mtg.Engine.Tests.Common
import Mtg.Engine.Tests.RulingLookup

/-!
# Assassin's Creed (ACR) Oracle rulings table invariants & gameplay checks

Every official Gatherer judge ruling for *Magic: The Gathering—Assassin's Creed* (ACR) is recorded
in `uniqueOracleRulings` (189 unique comments across 89 ruled cards / 300 card-ruling pairs: 133 new
ACR rulings `9669–9801` plus 56 shared with earlier sets). Full ACR catalog-to-ruling card-name
coverage and `modellingError?` checks run natively in `Mtg/OracleRoundtrip.lean`.

Live `Game` checks in `Part2` exercise official Gatherer ACR rulings across:
- **Disguise & Cloak** (`9672`, `9684`, `9685`, `9707`, `9710`, `9711`, `9763`, `9764`, `9777`,
  `9778`): casting *Arno Dorian* face down for `{3}` as a `2/2` colorless nameless MV-0 creature
  with `ward {2}`, turning face up via special action, Layer-6 ability-removal suppression of
  disguise turn-face-up (`9711`) vs. continued mana-cost turn-face-up on cloaked creature cards
  (`9778`), *Become Anonymous* pile shuffling and cloaking tapped, cloaked DFC (*Delver of Secrets*)
  front-face reveal (`9710`), and cloaked disguise creature dual turn-face-up (`9707`).
- **Adrestia** (`9674`, `9675`, `9780`): crewed-by-Assassin LKI check even after the crewing
  Assassin departs, vs. non-Assassin crew not triggering.
- **Alexios, Deimos of Kosmos** (`9678`, `9679`, `9718`): upkeep control transfer, `+1/+1` counter,
  haste, attacking owner's planeswalker while unable to attack owner, and sacrifice prohibition.
- **Brotherhood Headquarters** (`9669`, `9785`): colored mana usable for Assassin spells, spells
  with freerunning (both printed and Ezio-granted, even without paying freerunning), and graveyard
  Assassin abilities, while rejected on non-Assassin non-freerunning spells.
- **Bureau Headmaster** (`9689`, `9759`): generic-only cost reduction for Equipment spells and
  equip abilities (including restricted equip variants), leaving colored equip mana intact.
- **Conspiracy** (`9670`, `9677`, `9734`, `9755`) & **Roshan, Hidden Magister**: creature-type
  replacement on battlefield and off-battlefield, `"Legend"` rejection, `"Wall"` still attacking,
  and timestamp ordering against *Roshan, Hidden Magister* / *Maskwood Nexus*.
- **Crystal Skull, Isu Spyglass** (`9731`): top-of-library historic casting while disallowing
  face-down Disguise cast of a historic card from the library top.
- **Shay Cormac** (`9687`, `9713`, `9757`): stripping hexproof, indestructible, protection, shroud,
  and ward (including Disguise `ward {2}`) so previously marked lethal damage kills an indestructible
  creature, leaving late-entering permanents unaffected, and bounty counter death triggers.
- **Sokrates, Athenian Teacher** (`9720`): combat damage prevention and floor-half draw for both
  players, plus continued card draw when damage can't be prevented (*Sunspine Lynx*).
- **Apple of Eden, Isu Relic** (`9752`, `9753`, `9800`): face-down hand exile, owner-draw delayed
  trigger on play/cast (even if countered), exclusion of later-drawn cards, and end-step return of
  only unplayed exiled cards.
- **Shaun & Rebecca, Agents** (`9733`), **Bleeding Effect** (`9723`, `9769`), **Fall of the First
  Civilization**, **Viewpoint Synchronization** (`9736`), **Chain Assassination** (`9726`, `9729`),
  **Ratonhnhaké:ton** (`9792`, `9798`), **Ezio Auditore da Firenze** (`9781`), **Jacob Frye**
  (`9688`), **Senu, Keen-Eyed Protector** (`9680`, `9756`), **Sigurd, Jarl of Ravensthorpe**
  (`9754`), and **The Capitoline Triad** (`9694`, `9761`, `9762`).
-/

namespace Mtg.Engine.AcrRulingTests.Part1
open Mtg.Engine

#guard uniqueOracleRulingCount == 14853
#guard uniqueAcrOracleRulingCount == 189
#guard uniqueAcrOracleRulings.all (fun r => (acrRuling r.id).id == r.id)
#guard uniqueAcrOracleRulings.all (fun r => r.sets.any (· == "acr"))
#guard (uniqueAcrOracleRulings.filter (fun r => r.id ≥ 9669)).size == 133

/-! ### Complete verbatim check for all 133 new ACR rulings (9669–9801) -/

#guard (checkRulingComments #[
  (9669, "\"Assassin sources\" include any objects with the Assassin creature type. This mea"),
  (9670, "\"Legend\" is no longer a creature type, and may not be chosen."),
  (9671, "\"Partner with [name]\" represents two abilities. The first is a triggered ability"),
  (9672, "A disguise ability lets you cast a card face down by paying {3} and announcing t"),
  (9673, "Activated abilities include a colon and are written in the form \"[cost]: [effect"),
  (9674, "Adrestia's second ability will trigger as long as it was crewed by an Assassin t"),
  (9675, "Adrestia's second ability will trigger only if it was crewed this turn by a crea"),
  (9676, "Adéwalé's last ability triggers only if it's already in your graveyard as a Vehi"),
  (9677, "Affected spells, cards, and creatures lose all of their other creature types."),
  (9678, "Alexios can attack planeswalkers its owner controls and battles its owner protec"),
  (9679, "Alexios can't be sacrificed for any reason. If an effect instructs you to sacrif"),
  (9680, "Although Senu enters the battlefield attacking as a result of its last ability, "),
  (9681, "Although the tokens created by the third chapter ability enter the battlefield a"),
  (9682, "Although the tokens enter the battlefield attacking, they were never declared as"),
  (9683, "Any enters-the-battlefield abilities of the copied card will trigger when the to"),
  (9684, "Any time you have priority, you can turn a cloaked permanent you control face up"),
  (9685, "Any time you have priority, you may turn the face-down creature face up by revea"),
  (9686, "Auras attached to creatures exiled with Haytham Kenway's last ability will be pu"),
  (9687, "Because damage remains marked on a creature until damage is removed as the turn "),
  (9688, "Because you're paying the spell's costs, if the spell has {X} in its mana cost, "),
  (9689, "Bureau Headmaster's last ability reduces only the amount of generic mana in equi"),
  (9690, "Can't target itself because you choose the target before you tap him. At that ti"),
  (9691, "Damage dealt to creatures remains on those creatures until the cleanup step or u"),
  (9692, "Does not undo any effects which triggered on declaration of attackers or blocker"),
  (9693, "Each of the tokens copies exactly what was printed on the card in exile and noth"),
  (9694, "Effects that modify a creature's power and/or toughness without setting it will "),
  (9695, "Excalibur's mana value doesn't change no matter what the total mana value of his"),
  (9696, "Except for the listed exceptions, the token copies exactly what was printed on t"),
  (9697, "If Adéwalé leaves your graveyard before its last ability resolves, the ability w"),
  (9698, "If Alexios can't attack for any reason (such as being tapped), then it doesn't a"),
  (9699, "If Alexios is controlled by a player other than its owner and its controller lea"),
  (9700, "If Alexios's owner leaves the game, Alexios leaves the game along with them."),
  (9701, "If Ezio loses first strike after it has already dealt first-strike combat damage"),
  (9702, "If Havi and another legendary creature you control die at the same time, Havi's "),
  (9703, "If Haytham Kenway leaves the battlefield before its last ability resolves, the t"),
  (9704, "If Palazzo Archers is no longer on the battlefield when its triggered ability re"),
  (9705, "If a card copied by one of the tokens had any \"when [this permanent] enters the "),
  (9706, "If a card in exile has {X} in its mana cost, X is 0 for the purpose of determini"),
  (9707, "If a cloaked creature would have disguise (or morph) if it were face up, you may"),
  (9708, "If a creature is already attacking or blocking when it's detained, it won't be r"),
  (9709, "If a creature you control with deathtouch deals combat damage to a player at the"),
  (9710, "If a double-faced card is cloaked, it will be put onto the battlefield face down"),
  (9711, "If a face-down creature loses its abilities, it can't be turned face up with a d"),
  (9712, "If a noncreature permanent is detained and later turns into a creature, it won't"),
  (9713, "If a permanent enters the battlefield under an opponent's control with hexproof,"),
  (9714, "If a permanent or a card in a graveyard has {X} in its mana cost, X is 0 for the"),
  (9715, "If a permanent's activated ability is on the stack when that permanent is detain"),
  (9716, "If a tapped permanent you control has more than one of the subtypes listed in Ed"),
  (9717, "If a token is exiled with Haytham Kenway's last ability, it will cease to exist "),
  (9718, "If an effect instructs you to sacrifice a creature and you control any creatures"),
  (9719, "If an exiled card has {X} in its mana cost, X is 0."),
  (9720, "If damage dealt by a creature with the ability granted by Sokrates's last abilit"),
  (9721, "If either creature is an illegal target as Hunter's Bow's first ability tries to"),
  (9722, "If either one of the targets of The Animus's last ability is illegal when the ab"),
  (9723, "If one of the creature cards in your graveyard has one or more variants of the l"),
  (9724, "If the creature is no longer tapped when the Assassin's ability resolves, then t"),
  (9725, "If the equipped creature is dealt damage at the same time that you gain life (mo"),
  (9726, "If the target creature is a legal target but isn't destroyed, most likely becaus"),
  (9727, "If the target creature is an illegal target as Escape Detection tries to resolve"),
  (9728, "If the target creature is an illegal target as Mjölnir's last ability triers to "),
  (9729, "If the target creature is an illegal target by the time Chain Assassination trie"),
  (9730, "If the target of Fall of the First Civilization's first chapter ability is an il"),
  (9731, "If the top card of your library is a historic card with a disguise or morph abil"),
  (9732, "If the triggered ability causes two Assassins to be created (due to an effect su"),
  (9733, "If you activate the mana ability of Shaun & Rebecca, Agents while in the process"),
  (9734, "If you choose Wall, then your creatures can still attack because creature types "),
  (9735, "If you discard a card with one or more of the types  listed in Mary Read and Ann"),
  (9736, "If you find two or fewer basic land cards, you'll put them onto the battlefield "),
  (9737, "If you have no cards in hand as Jackdaw's first ability resolves, you may still "),
  (9738, "If you leave the game before the second delayed trigger resolves, the cards rema"),
  (9739, "If you leave the game, the cards remain exiled face down indefinitely. No player"),
  (9740, "If your Commander deck has two commanders, you can only include cards whose own "),
  (9741, "In the rare case where a legendary creature becomes a copy of another legendary "),
  (9742, "It does not replace any use of creature types in card text."),
  (9743, "Lands are never cast, so abilities that trigger \"whenever you cast a historic sp"),
  (9744, "No player may take any actions between the time you create the Assassin token an"),
  (9745, "Once Lydia Frye has been blocked, increasing the blocking creature's power to 3 "),
  (9746, "Once a creature you control has become blocked by a single creature, giving it m"),
  (9747, "Once an Assassin creature or commander you control deals combat damage to a play"),
  (9748, "Once you announce you're casting a spell, no player may take actions until the s"),
  (9749, "Once you announce you're casting a spell, no player may take actions until the s"),
  (9750, "Once you determine the cost to cast Excalibur, you may activate mana abilities t"),
  (9751, "Once you determine the cost to cast The Capitoline Triad, you may activate mana "),
  (9752, "Only cards in the target opponent's hand when Apple of Eden's ability resolves w"),
  (9753, "Only cards still exiled with Apple of Eden's ability will be returned to their o"),
  (9754, "Putting a lore counter on a Saga will usually cause the next chapter ability to "),
  (9755, "Replacement effects that modify creatures of a certain type as they enter the ba"),
  (9756, "Senu's last ability will trigger only if Senu is already exiled at the point imm"),
  (9757, "Shay Cormac's last ability looks for any bounty counter on a creature, not just "),
  (9758, "Shay Cormac's second ability resolves before the spell or ability that caused it"),
  (9759, "Some Equipment creature cards in other sets have reconfigure, a different abilit"),
  (9760, "The Assassin token that you create enters the battlefield as a 1/1 creature. Any"),
  (9761, "The Capitoline Triad's mana value doesn't change no matter how many historic car"),
  (9762, "The ability of the emblem created by The Capitoline Triad overwrites all previou"),
  (9763, "The creature spell is a 2/2 creature spell with ward {2} that has no name, mana "),
  (9764, "The face-down spell has no mana cost and a mana value of 0. When you cast a face"),
  (9765, "The first step of casting a spell is to move it to the stack. If this causes the"),
  (9766, "The last ability of Templar Knight also lets you ignore the \"singleton\" rule in "),
  (9767, "The last ability of Templar Knight lets you ignore the \"four-of\" rule. It doesn'"),
  (9768, "The pile is shuffled to disguise  from your opponents which card is which. After"),
  (9769, "The set of creatures affected by Bleeding Effect's ability and how they are affe"),
  (9770, "The set of creatures that gain deathtouch is determined as Hemlock Vial's last a"),
  (9771, "The static abilities of a detained permanent still apply. The triggered abilitie"),
  (9772, "The target legendary creature copies exactly what was printed on the card in exi"),
  (9773, "The token is a Thopter artifact creature in addition to its other types. Its pow"),
  (9774, "The value of X is calculated only once, as Lydia Frye's last ability resolves."),
  (9775, "The value of X is determined only as Leonardo's first ability resolves. Once tha"),
  (9776, "This can grant a creature type to animated lands and artifacts that would otherw"),
  (9777, "To cloak a card, put it onto the battlefield face down. It becomes a 2/2 face-do"),
  (9778, "Unlike a face-down creature that was cast using a disguise or morph ability, a c"),
  (9779, "Use the mana value of the legendary creature that died as it last existed on the"),
  (9780, "When Adrestia attacks, if it hasn't already been crewed by an Assassin this turn"),
  (9781, "When Ezio's triggered ability resolves, it checks to see if that player has 10 o"),
  (9782, "When a player leaves a multiplayer game, any continuous effects with durations t"),
  (9783, "You can tap any two untapped artifacts you control to pay the cost of Shao Jun's"),
  (9784, "You can tap your lands for mana while the triggered ability is on the stack. How"),
  (9785, "You can use the mana produced by Brotherhood Headquarters's last ability to cast"),
  (9786, "You can't try to attach an Equipment to the target creature if that Equipment ca"),
  (9787, "You choose which player, planeswalker, or battle Senu is attacking when you put "),
  (9788, "You choose which player, planeswalker, or battle the Assassin tokens are attacki"),
  (9789, "You choose which player, planeswalker, or battle the tokens are attacking. Each "),
  (9790, "You don't choose a target for Evie Frye's last ability at the time you activate "),
  (9791, "You don't choose a target for Labyrinth Adversary's last ability at the time it "),
  (9792, "You don't choose a target for Ratonhnhaké:ton's last ability at the time it trig"),
  (9793, "You don't choose a target for Smoke Bomb's last ability at the time it triggers."),
  (9794, "You don't have to choose a target historic card to activate Abstergo Entertainme"),
  (9795, "You lose only 2 life when Cleopatra's last ability resolves regardless of how ma"),
  (9796, "You may choose the \"Revelation\" mode even if you have one or fewer cards in your"),
  (9797, "You may target a creature that is already tapped with Tranquilize. If the target"),
  (9798, "You may target an Equipment card with the reflexive triggered ability that can't"),
  (9799, "You must ensure that your face-down spells and permanents can be easily differen"),
  (9800, "You pay all costs and follow all normal timing rules for cards played this way. "),
  (9801, "You'll untap all lands you control even if the player can't discard a card.")
]).isNone

end Mtg.Engine.AcrRulingTests.Part1

namespace Mtg.Engine.AcrRulingTests.Part2
open Mtg.Engine
open Mtg.Engine.Catalog
open Mtg.Engine.Tests

private def acrMain : Game :=
  emptyHand (emptyHand (skipTo started .precombatMain 40) ⟨0⟩) ⟨1⟩

private def readyBfAcr (g : Game) : Game :=
  { g with objects := g.objects.map fun o =>
    if o.isOnBattlefield then { o with status := { o.status with summoningSick := false } } else o }

private def isErrAcr {α β : Type} : Except α β → Bool
  | .error _ => true
  | .ok _ => false

private def clearLibAcr (g : Game) (p : PlayerId) : Game :=
  let objs := g.objects.filter (fun o => o.zone != Zone.library p)
  { g with
    objects := objs
    stateIndex := g.stateIndex.rebuildObjects objs
    players := g.players.map fun pl => if pl.id == p then { pl with library := #[] } else pl }

private def pushLibTopAcr (g : Game) (p : PlayerId) (c : CardDef) : Game :=
  (g.allocObject c p (.library p) none).1

private def addToGraveyardAcr (g : Game) (p : PlayerId) (c : CardDef) : Game :=
  (g.allocObject c p (.graveyard p) none).1

private def hasPermanentAcr (g : Game) (p : PlayerId) (nm : String) : Bool :=
  (g.permanentsOf p).any (fun o => g.name o == nm)

private def testDressDownAcr : CardDef :=
  fromOracle [
    "Dress Down ACR Test",
    "{1}{U}",
    "Enchantment",
    "Creatures lose all abilities."
  ]

private def testIndestructibleAcr : CardDef :=
  fromOracle [
    "Steel Sentinel ACR",
    "{2}{W}",
    "Creature — Knight",
    "2/2",
    "Indestructible"
  ]

private def testHexproofWhiteAcr : CardDef :=
  fromOracle [
    "Pale Knight ACR",
    "{1}{B}",
    "Creature — Knight",
    "2/2",
    "Flying, hexproof from white"
  ]

private def testEquipGreenAcr : CardDef :=
  fromOracle [
    "Emerald Blade ACR",
    "{2}",
    "Artifact — Equipment",
    "Equipped creature gets +1/+1.",
    "Equip {1}{G}"
  ]

private def testEquipOneAcr : CardDef :=
  fromOracle [
    "Iron Dagger ACR",
    "{1}",
    "Artifact — Equipment",
    "Equipped creature gets +1/+0.",
    "Equip {1}"
  ]

private def testSacCreatureAcr : CardDef :=
  fromOracle [
    "Edict ACR",
    "{1}{B}",
    "Sorcery",
    "Target player sacrifices a creature."
  ]

private def testGainLifeAcr : CardDef :=
  fromOracle [
    "Salve ACR",
    "{W}",
    "Instant",
    "You gain 5 life."
  ]

private def testCounterspellAcr : CardDef :=
  fromOracle [
    "Counterspell ACR",
    "{U}{U}",
    "Instant",
    "Counter target spell."
  ]

private def testGyAssassinAcr : CardDef :=
  fromOracle [
    "Crypt Assassin ACR",
    "{B}",
    "Creature — Human Assassin",
    "1/1",
    "{B}: Return this card from your graveyard to your hand."
  ]

private def testArtifactRelicAcr (nm : String) : CardDef :=
  fromOracle [nm, "{1}", "Artifact"]

/-! ### Disguise & Cloak (9672, 9684, 9685, 9707, 9710, 9711, 9763, 9764, 9777, 9778) -/

#guard
  -- 9672, 9685, 9763, 9764: Cast Arno Dorian face down via Disguise ({3}) -> 2/2 nameless colorless
  -- MV-0 creature with ward {2}; opponent's Lightning Bolt triggers ward {2} (countered if declined);
  -- turning face up via special action ({B}{R}) removes ward {2} and restores 3/3 Arno Dorian.
  let g0 := addToHand (acrMain.addMana ⟨0⟩ .colorless 3) arnoDorian ⟨0⟩
  let arno := handCardNamed g0 ⟨0⟩ "Arno Dorian"
  let g1 := mustApply g0 ⟨0⟩ (.cast arno.id)
  let g2 := mustApply g1 ⟨0⟩ (.announceAlternativeCast true)
  let g3 := Idle.settle (mustApply g2 ⟨0⟩ .pay) 40
  let fdOpt := (g3.permanentsOf ⟨0⟩).find? (·.status.faceDown)
  match fdOpt with
  | none => false
  | some fd =>
    let fdStatsOk :=
      fd.status.faceDownWard &&
      g3.name fd == "" &&
      g3.power fd == 2 && g3.toughness fd == 2 &&
      g3.colors fd == ColorSet.empty &&
      g3.objectManaValue fd == 0 &&
      (g3.evalLayer6Fast fd).wards == #[CostSpec.ofMana (ManaCost.ofGeneric 2)]
    -- Opponent targets face-down creature with Lightning Bolt and declines ward {2} -> Bolt countered!
    let g4 := withRedMana (addToHand (mustApply g3 ⟨0⟩ .pass) lightningBolt ⟨1⟩) ⟨1⟩ 1
    let bolt := handCardNamed g4 ⟨1⟩ "Lightning Bolt"
    let g5 := mustApply (mustApply (mustApply g4 ⟨1⟩ (.cast bolt.id)) ⟨1⟩ (.target (.permanent fd.id))) ⟨1⟩ .pay
    let g6 := passBoth g5
    let wardTriggered := match g6.pending with | .payWard ⟨1⟩ .. => true | _ => false
    let g7 := Idle.settle (mustApply g6 ⟨1⟩ .decline) 40
    let stillAlive := (g7.findObject? fd.id).any (·.isOnBattlefield)
    -- Turn Arno Dorian face up for {B}{R} via special action (CR 116.2b / 702.168d)
    let g8 := withBlackMana (withRedMana (g7.receivePriority ⟨0⟩) ⟨0⟩ 1) ⟨0⟩ 1
    let g9 := mustApply (mustApply g8 ⟨0⟩ (.activate fd.id 0)) ⟨0⟩ .pay
    let arnoUp := g9.object! fd.id
    fdStatsOk && wardTriggered && stillAlive &&
      !arnoUp.status.faceDown && !arnoUp.status.faceDownWard &&
      g9.name arnoUp == "Arno Dorian" && g9.power arnoUp == 3 && g9.toughness arnoUp == 3 &&
      (g9.evalLayer6Fast arnoUp).wards.isEmpty

#guard
  -- 9711 & 9778: Under Dress Down ("Creatures lose all abilities"), a disguised creature (Arno Dorian)
  -- CANNOT be turned face up with disguise (9711), while a cloaked creature card (Grizzly Bears) CAN
  -- still be turned face up by paying its mana cost (9778)!
  let g0 := addToHand (acrMain.addMana ⟨0⟩ .colorless 3) arnoDorian ⟨0⟩
  let arno := handCardNamed g0 ⟨0⟩ "Arno Dorian"
  let g1 := Idle.settle (mustApply (mustApply (mustApply g0 ⟨0⟩ (.cast arno.id)) ⟨0⟩ (.announceAlternativeCast true)) ⟨0⟩ .pay) 40
  let fdArno := ((g1.permanentsOf ⟨0⟩).find? (·.status.faceDown)).get!
  -- Cloak Grizzly Bears onto Player 0's battlefield
  let (g2, bearObj) := g1.allocObject grizzlyBears ⟨0⟩ (.library ⟨0⟩) none
  let (g2, bearId) := g2.putOntoBattlefield bearObj.id ⟨0⟩ (enterMods := #[.cloak])
  let g2 := addPermanent g2 testDressDownAcr ⟨1⟩ ⟨1⟩
  let g2 := withGreenMana (withBlackMana (withRedMana (g2.addMana ⟨0⟩ .colorless 2) ⟨0⟩ 1) ⟨0⟩ 1) ⟨0⟩ 1
  let g2 := g2.receivePriority ⟨0⟩
  let arnoBlocked := isErrAcr (g2.apply ⟨0⟩ (.activate fdArno.id 0))
  let bearRes := g2.apply ⟨0⟩ (.activate bearId 0)
  match bearRes with
  | .error _ => false
  | .ok g3 =>
    let g4 := mustApply g3 ⟨0⟩ .pay
    let bearUp := g4.object! bearId
    arnoBlocked && !bearUp.status.faceDown && g4.name bearUp == "Grizzly Bears"

#guard
  -- 9684, 9707, 9710, 9768, 9777: Become Anonymous exiles target permanent + top 2 library cards
  -- face down, shuffles via orderInto, and cloaks all 3 tapped with ward {2}.
  -- Cloaked DFC (Delver of Secrets) turns front face up for {U} (9710); cloaked Disguise creature
  -- (Aveline de Grandpré) exposes both disguise and mana-cost turn-face-up options (9707).
  let g0 := clearLibAcr acrMain ⟨0⟩
  let g0 := pushLibTopAcr (pushLibTopAcr g0 ⟨0⟩ delverOfSecrets) ⟨0⟩ avelineDeGrandpre
  let g0 := addPermanent g0 grizzlyBears ⟨0⟩ ⟨0⟩
  let bear := namedPermanent g0 "Grizzly Bears"
  let g0 := withBlueMana (addToHand (g0.addMana ⟨0⟩ .colorless 2) becomeAnonymous ⟨0⟩) ⟨0⟩ 2
  let ba := handCardNamed g0 ⟨0⟩ "Become Anonymous"
  let g1 := passBoth (mustApply (mustApply (mustApply g0 ⟨0⟩ (.cast ba.id)) ⟨0⟩ (.target (.permanent bear.id))) ⟨0⟩ .pay)
  let g2 := match g1.pending with
    | .resolveRandom (.orderInto ids _ _ (some _)) => Idle.settle (mustApply g1 ⟨0⟩ (.supplyOrder ids)) 40
    | _ => g1
  let cloaked := (g2.permanentsOf ⟨0⟩).filter (fun o => o.status.faceDown && o.status.faceDownWard && o.status.tapped)
  let delverOpt := cloaked.find? (fun o => o.printed.name == "Delver of Secrets")
  let avelineOpt := cloaked.find? (fun o => o.printed.name == "Aveline de Grandpré")
  match delverOpt, avelineOpt with
  | some dObj, some aObj =>
    let aTurnUps := (g2.activatedAbilitiesOf aObj).filter (·.isTurnFaceUp)
    let g3 := withBlueMana (g2.receivePriority ⟨0⟩) ⟨0⟩ 1
    let g4 := mustApply (mustApply g3 ⟨0⟩ (.activate dObj.id 0)) ⟨0⟩ .pay
    let dUp := g4.object! dObj.id
    cloaked.size == 3 &&
      (g2.evalLayer6Fast dObj).wards == #[CostSpec.ofMana (ManaCost.ofGeneric 2)] &&
      aTurnUps.size == 2 &&
      !dUp.status.faceDown && !dUp.status.transformed && g4.name dUp == "Delver of Secrets"
  | _, _ => false

/-! ### Adrestia (9674, 9675, 9780) -/

#guard
  -- 9674: Adrestia crewed by an Assassin (Arno Dorian) still triggers draw + becomes an Assassin
  -- when attacking even if Arno Dorian leaves the battlefield before combat!
  let g0 := readyBfAcr (addPermanent (addPermanent acrMain adrestia ⟨0⟩ ⟨0⟩) arnoDorian ⟨0⟩ ⟨0⟩)
  let adr := namedPermanent g0 "Adrestia"
  let arno := namedPermanent g0 "Arno Dorian"
  let g1 := Idle.settle (mustApply (mustApply g0 ⟨0⟩ (.activate adr.id 0)) ⟨0⟩ (.choosePermanents #[arno.id])) 40
  -- Destroy Arno Dorian before combat
  let g2 := withBlackMana (addToHand g1 murder ⟨0⟩) ⟨0⟩ 2
  let g2 := g2.addMana ⟨0⟩ .colorless 1
  let mrd := handCardNamed g2 ⟨0⟩ "Murder"
  let g3 := Idle.settle (mustApply (mustApply (mustApply g2 ⟨0⟩ (.cast mrd.id)) ⟨0⟩ (.target (.permanent arno.id))) ⟨0⟩ .pay) 40
  let handBefore := (g3.player ⟨0⟩).hand.size
  let gAtk := skipToPending g3 .declareAttackers 40
  let g4 := Idle.settle (mustApply gAtk ⟨0⟩ (.declareAttackers #[adr.id] (defender := some ⟨1⟩))) 40
  let adrNow := g4.object! adr.id
  !hasPermanentAcr g4 ⟨0⟩ "Arno Dorian" &&
    (g4.player ⟨0⟩).hand.size == handBefore + 1 &&
    g4.hasSubtype adrNow .assassin

#guard
  -- 9675, 9780: Adrestia crewed by a non-Assassin (Grizzly Bears) does NOT trigger when attacking.
  let g0 := readyBfAcr (addPermanent (addPermanent acrMain adrestia ⟨0⟩ ⟨0⟩) grizzlyBears ⟨0⟩ ⟨0⟩)
  let adr := namedPermanent g0 "Adrestia"
  let bear := namedPermanent g0 "Grizzly Bears"
  let g1 := Idle.settle (mustApply (mustApply g0 ⟨0⟩ (.activate adr.id 0)) ⟨0⟩ (.choosePermanents #[bear.id])) 40
  let handBefore := (g1.player ⟨0⟩).hand.size
  let gAtk := skipToPending g1 .declareAttackers 40
  let g2 := Idle.settle (mustApply gAtk ⟨0⟩ (.declareAttackers #[adr.id] (defender := some ⟨1⟩))) 40
  let adrNow := g2.object! adr.id
  (g2.player ⟨0⟩).hand.size == handBefore && !g2.hasSubtype adrNow .assassin

/-! ### Alexios, Deimos of Kosmos (9678, 9679, 9718) -/

#guard
  -- 9678: Player 0 owns Alexios; on Player 1's upkeep Player 1 gains control, untaps, puts a +1/+1
  -- counter on it, and gives it haste. Alexios CANNOT attack Player 0, CAN attack Player 0's planeswalker!
  let g0 := addPermanent (addPermanent acrMain alexiosDeimosOfKosmos ⟨0⟩ ⟨0⟩) lilianaOfTheVeil ⟨0⟩ ⟨0⟩
  let alex := namedPermanent g0 "Alexios, Deimos of Kosmos"
  let lili := namedPermanent g0 "Liliana of the Veil"
  -- Give Liliana starting loyalty counters (so SBA doesn't kill her) and tap Alexios on Player 0's
  -- turn so Player 0's combat skips cleanly; Player 1's upkeep transfers control, untaps Alexios,
  -- adds a +1/+1 counter, and grants haste!
  let g0 := g0.recordPutCounters lili.id .loyalty 3
  let g0 := { g0 with objects := g0.objects.map fun o =>
      if o.id == alex.id then { o with status := { o.status with tapped := true } } else o }
  -- Advance to Player 1's declareAttackers step (passing through Player 1's upkeep trigger)
  let gP1Main := skipTo (skipTo g0 .end 40) .upkeep 40
  let gP1Atk := skipToPending (Idle.settle gP1Main 40) .declareAttackers 40
  let alexNow := gP1Atk.object! alex.id
  let ctrlOk := gP1Atk.controlledBy alexNow ⟨1⟩ && alexNow.status.counterCount .plusOnePlusOne == 1
  let cantHitOwner := isErrAcr (gP1Atk.apply ⟨1⟩ (.declareAttackers #[alex.id] (defender := some ⟨0⟩)))
  let canHitPw := (gP1Atk.apply ⟨1⟩ (.declareAttackers #[alex.id] (planeswalkers := #[some lili.id]))).isOk
  ctrlOk && cantHitOwner && canHitPw

#guard
  -- 9679, 9718: Alexios can't be sacrificed; when forced to sacrifice a creature alongside Grizzly Bears,
  -- Player 0 must sacrifice Grizzly Bears and Alexios survives.
  let g0 := addPermanent (addPermanent acrMain alexiosDeimosOfKosmos ⟨0⟩ ⟨0⟩) grizzlyBears ⟨0⟩ ⟨0⟩
  let g0 := withBlackMana (addToHand (g0.addMana ⟨0⟩ .colorless 1) testSacCreatureAcr ⟨0⟩) ⟨0⟩ 1
  let edict := handCardNamed g0 ⟨0⟩ "Edict ACR"
  let g1 := Idle.settle (mustApply (mustApply (mustApply g0 ⟨0⟩ (.cast edict.id)) ⟨0⟩ (.target (.player ⟨0⟩))) ⟨0⟩ .pay) 40
  hasPermanentAcr g1 ⟨0⟩ "Alexios, Deimos of Kosmos" && !hasPermanentAcr g1 ⟨0⟩ "Grizzly Bears"

/-! ### Brotherhood Headquarters (9669, 9785) -/

#guard
  -- 9669 & 9785: Brotherhood Headquarters's colored mana can cast a spell with freerunning
  -- (Viewpoint Synchronization, even without paying freerunning), cast an Assassin spell granted
  -- freerunning by Ezio, and activate an ability of an Assassin card in a graveyard — but CANNOT
  -- pay for a non-Assassin non-freerunning creature (Grizzly Bears).
  let g0 := addPermanent acrMain brotherhoodHeadquarters ⟨0⟩ ⟨0⟩
  let hq := namedPermanent g0 "Brotherhood Headquarters"
  -- Tap Brotherhood Headquarters for {G} (ability 1) -> Viewpoint Synchronization ({4}{G}) succeeds!
  let gVs := addToHand (g0.addMana ⟨0⟩ .colorless 4) viewpointSynchronization ⟨0⟩
  let vs := handCardNamed gVs ⟨0⟩ "Viewpoint Synchronization"
  let gVs1 := mustApply gVs ⟨0⟩ (.activateManaAbility hq.id 1 #[.colored .green] #[])
  let vsOk := match (mustApply gVs1 ⟨0⟩ (.cast vs.id)).apply ⟨0⟩ .pay with
    | .ok gDone => gDone.stack.size == 1
    | .error _ => false
  -- Tap Brotherhood Headquarters for {G} -> Grizzly Bears ({1}{G}) reverses (CR 734.1)!
  let gBear := addToHand (g0.addMana ⟨0⟩ .colorless 1) grizzlyBears ⟨0⟩
  let bear := handCardNamed gBear ⟨0⟩ "Grizzly Bears"
  let gBear1 := mustApply gBear ⟨0⟩ (.activateManaAbility hq.id 1 #[.colored .green] #[])
  let bearFail := match (mustApply gBear1 ⟨0⟩ (.cast bear.id)).apply ⟨0⟩ .pay with
    | .error _ => true
    | .ok gRev => gRev.stack.isEmpty
  -- 9669: Tap Brotherhood Headquarters for {B} -> activate Assassin card in graveyard succeeds!
  let gGy := addToGraveyardAcr g0 ⟨0⟩ testGyAssassinAcr
  let gyId := ((gGy.player ⟨0⟩).graveyard[0]?).get!
  let gGy1 := mustApply gGy ⟨0⟩ (.activateManaAbility hq.id 1 #[.colored .black] #[])
  let gyOk := match (mustApply gGy1 ⟨0⟩ (.activate gyId 0)).apply ⟨0⟩ .pay with
    | .ok gDone => gDone.stack.size == 1
    | .error _ => false
  vsOk && bearFail && gyOk

/-! ### Bureau Headmaster (9689, 9759) -/

#guard
  -- 9689, 9759: Bureau Headmaster reduces Equip {1} to {0} and Equip {1}{G} to {G} (not {0}).
  let g0 := readyBfAcr (addPermanent (addPermanent (addPermanent (addPermanent acrMain bureauHeadmaster ⟨0⟩ ⟨0⟩)
    grizzlyBears ⟨0⟩ ⟨0⟩) testEquipOneAcr ⟨0⟩ ⟨0⟩) testEquipGreenAcr ⟨0⟩ ⟨0⟩)
  let bear := namedPermanent g0 "Grizzly Bears"
  let dagger := namedPermanent g0 "Iron Dagger ACR"
  let emerald := namedPermanent g0 "Emerald Blade ACR"
  -- Equip Iron Dagger ({1} -> {0}) with zero mana in pool!
  let g1a := mustApply (mustApply g0 ⟨0⟩ (.activate dagger.id 0)) ⟨0⟩ (.target (.permanent bear.id))
  let g1 := Idle.settle (match g1a.pending with | .activateManaAbilities ⟨0⟩ => mustApply g1a ⟨0⟩ .pay | _ => g1a) 40
  let daggerAttached := (g1.object! dagger.id).attachedTo == some bear.id
  -- Equip Emerald Blade ({1}{G} -> {G}): reverses with 0 mana (CR 734.1), succeeds with {G}!
  let emProp := mustApply (mustApply g1 ⟨0⟩ (.activate emerald.id 0)) ⟨0⟩ (.target (.permanent bear.id))
  let emFailNoMana := match emProp.apply ⟨0⟩ .pay with
    | .error _ => true
    | .ok gRev => gRev.stack.isEmpty && (gRev.object! emerald.id).attachedTo.isNone
  let g2 := Idle.settle (mustApply (withGreenMana emProp ⟨0⟩ 1) ⟨0⟩ .pay) 40
  let emAttached := (g2.object! emerald.id).attachedTo == some bear.id
  daggerAttached && emFailNoMana && emAttached

/-! ### Conspiracy (9670, 9677, 9734, 9755) & Roshan, Hidden Magister -/

#guard
  -- 9670, 9677, 9734: Casting Conspiracy rejects "Legend" (9670); choosing "Wall" replaces Bear on
  -- battlefield and in hand/library/graveyard (9677) while still letting Grizzly Bears attack (9734)!
  let g0 := addPermanent (addToHand acrMain grizzlyBears ⟨0⟩) grizzlyBears ⟨0⟩ ⟨0⟩
  let g0 := withBlackMana (addToHand (g0.addMana ⟨0⟩ .colorless 3) conspiracy ⟨0⟩) ⟨0⟩ 2
  let con := handCardNamed g0 ⟨0⟩ "Conspiracy"
  let g1 := passBoth (mustApply (mustApply g0 ⟨0⟩ (.cast con.id)) ⟨0⟩ .pay)
  let legendRejected := isErrAcr (g1.apply ⟨0⟩ (.chooseName "Legend"))
  let g2 := Idle.settle (mustApply g1 ⟨0⟩ (.chooseName "Wall")) 40
  let bearBf := namedPermanent g2 "Grizzly Bears"
  let bearHand := handCardNamed g2 ⟨0⟩ "Grizzly Bears"
  let subOk :=
    g2.hasSubtype bearBf .wall && !g2.hasSubtype bearBf .bear &&
    g2.hasSubtype bearHand .wall && !g2.hasSubtype bearHand .bear
  let gAtk := skipToPending (readyBfAcr g2) .declareAttackers 40
  let canAttackAsWall := (gAtk.apply ⟨0⟩ (.declareAttackers #[bearBf.id] (defender := some ⟨1⟩))).isOk
  legendRejected && subOk && canAttackAsWall

/-! ### Crystal Skull, Isu Spyglass (9731) -/

#guard
  -- 9731: Top card of library is Arno Dorian (legendary = historic, with Disguise {B}{R}).
  -- Can cast Arno Dorian face up from top of library, CANNOT cast it face down via Disguise!
  let g0 := clearLibAcr (addPermanent acrMain crystalSkullIsuSpyglass ⟨0⟩ ⟨0⟩) ⟨0⟩
  let g0 := pushLibTopAcr g0 ⟨0⟩ arnoDorian
  let topId := ((g0.player ⟨0⟩).library.back?).get!
  let g0 := withBlackMana (withRedMana (g0.addMana ⟨0⟩ .colorless 3) ⟨0⟩ 1) ⟨0⟩ 1
  let canCastNormal := g0.canCastFrontFace ⟨0⟩ (g0.object! topId)
  let cantMorphTop := !g0.canCastMorphFaceDown ⟨0⟩ (g0.object! topId)
  canCastNormal && cantMorphTop

/-! ### Shay Cormac (9687, 9713, 9757) -/

#guard
  -- 9687, 9713: Steel Sentinel (2/2 Indestructible) is dealt 2 damage (Shock) and survives;
  -- Shay Cormac's {1} ability removes indestructible (and ward {2} from a disguised creature),
  -- causing Steel Sentinel to die immediately to SBA, while a late-entering indestructible creature
  -- still has indestructible (9713).
  let g0 := addPermanent (addPermanent acrMain shayCormac ⟨0⟩ ⟨0⟩) testIndestructibleAcr ⟨1⟩ ⟨1⟩
  let sent := namedPermanent g0 "Steel Sentinel ACR"
  let shay := namedPermanent g0 "Shay Cormac"
  let g1 := withRedMana (addToHand g0 shock ⟨0⟩) ⟨0⟩ 1
  let shk := handCardNamed g1 ⟨0⟩ "Shock"
  let g2 := Idle.settle (mustApply (mustApply (mustApply g1 ⟨0⟩ (.cast shk.id)) ⟨0⟩ (.target (.permanent sent.id))) ⟨0⟩ .pay) 40
  let survivedShock := hasPermanentAcr g2 ⟨1⟩ "Steel Sentinel ACR"
  let g3 := g2.addMana ⟨0⟩ .colorless 1
  let g4 := Idle.settle (mustApply (mustApply g3 ⟨0⟩ (.activate shay.id 0)) ⟨0⟩ .pay) 40
  let diedAfterShay := !hasPermanentAcr g4 ⟨1⟩ "Steel Sentinel ACR"
  -- Late-entering Steel Sentinel still has indestructible (9713)
  let g5 := addPermanent g4 testIndestructibleAcr ⟨1⟩ ⟨1⟩
  let lateSent := namedPermanent g5 "Steel Sentinel ACR"
  survivedShock && diedAfterShay && g5.hasIndestructible lateSent

/-! ### Sokrates, Athenian Teacher (9720) -/

#guard
  -- 9720: Sokrates prevents combat damage to player from Craw Wurm (6/4) -> 0 damage dealt, both
  -- players draw 6/2 = 3 cards. With Sunspine Lynx ("Damage can't be prevented"), Craw Wurm deals
  -- 6 damage AND both players STILL draw 3 cards!
  let g0 := readyBfAcr (addPermanent (addPermanent acrMain sokratesAthenianTeacher ⟨1⟩ ⟨1⟩) crawWurm ⟨0⟩ ⟨0⟩)
  let sok := namedPermanent g0 "Sokrates, Athenian Teacher"
  let wurm := namedPermanent g0 "Craw Wurm"
  let p0Hand0 := (g0.player ⟨0⟩).hand.size
  let p1Hand0 := (g0.player ⟨1⟩).hand.size
  let p1Life0 := (g0.player ⟨1⟩).life
  let gAtk := skipToPending g0 .declareAttackers 40
  let g1 := mustApply gAtk ⟨0⟩ (.declareAttackers #[wurm.id] (defender := some ⟨1⟩))
  let g2 := mustApply g1 ⟨0⟩ .pass
  let g3 := Idle.settle (mustApply (mustApply g2 ⟨1⟩ (.activate sok.id 0)) ⟨1⟩ (.target (.permanent wurm.id))) 40
  let gPost := skipTo g3 .postcombatMain 40
  let preventedOk :=
    (gPost.player ⟨1⟩).life == p1Life0 &&
    (gPost.player ⟨0⟩).hand.size == p0Hand0 + 3 &&
    (gPost.player ⟨1⟩).hand.size == p1Hand0 + 3
  -- Now repeat with Sunspine Lynx ("Damage can't be prevented") on the battlefield!
  let gU0 := addPermanent g0 sunspineLynx ⟨0⟩ ⟨0⟩
  let gUAtk := skipToPending gU0 .declareAttackers 40
  let gU1 := mustApply gUAtk ⟨0⟩ (.declareAttackers #[wurm.id] (defender := some ⟨1⟩))
  let gU2 := mustApply gU1 ⟨0⟩ .pass
  let gU3 := Idle.settle (mustApply (mustApply gU2 ⟨1⟩ (.activate sok.id 0)) ⟨1⟩ (.target (.permanent wurm.id))) 40
  let gUPost := skipTo gU3 .postcombatMain 40
  let unpreventableOk :=
    (gUPost.player ⟨1⟩).life == p1Life0 - 6 &&
    (gUPost.player ⟨0⟩).hand.size == p0Hand0 + 3 &&
    (gUPost.player ⟨1⟩).hand.size == p1Hand0 + 3
  preventedOk && unpreventableOk

/-! ### Apple of Eden, Isu Relic (9752, 9753, 9800) -/

#guard
  -- 9752, 9753, 9800: Exiles opponent's hand (Grizzly Bears + Hill Giant) face down; Player 0 casts
  -- Grizzly Bears using any mana -> delayed trigger makes Player 1 draw a card (not exiled!);
  -- at next end step only unplayed Hill Giant returns to Player 1's hand.
  let g0 := readyBfAcr (addPermanent (addToHand (addToHand acrMain grizzlyBears ⟨1⟩) hillGiant ⟨1⟩)
    appleOfEdenIsuRelic ⟨0⟩ ⟨0⟩)
  let apple := namedPermanent g0 "Apple of Eden, Isu Relic"
  let g1 := Idle.settle (mustApply (mustApply (mustApply g0 ⟨0⟩ (.activate apple.id 0)) ⟨0⟩ (.target (.player ⟨1⟩))) ⟨0⟩ .pay) 40
  let exiled1 := (g1.zoneObjects .exile).filter (·.status.faceDown)
  let bearExOpt := exiled1.find? (fun o => o.printed.name == "Grizzly Bears")
  match bearExOpt with
  | none => false
  | some bearEx =>
    let g2 := withBlueMana g1 ⟨0⟩ 2
    let g3 := Idle.settle (mustApply (mustApply g2 ⟨0⟩ (.cast bearEx.id)) ⟨0⟩ .pay) 40
    let p1HandAfterCast := (g3.player ⟨1⟩).hand.size
    let gEnd := Idle.settle (skipTo g3 .end 40) 40
    let p1HandAtEnd := (gEnd.player ⟨1⟩).hand.size
    exiled1.size == 2 &&
      hasPermanentAcr g3 ⟨0⟩ "Grizzly Bears" &&
      p1HandAfterCast == 1 &&
      p1HandAtEnd == 2 &&
      (gEnd.player ⟨1⟩).hand.any (fun id => (gEnd.findObject? id).any (fun o => o.printed.name == "Hill Giant"))

/-! ### Shaun & Rebecca, Agents (9733) -/

#guard
  -- 9733: Activating {T}: Add {C} adds {C} and queues a reflexive mill-2 trigger onto waitingTriggers/stack.
  let g0 := readyBfAcr (addPermanent acrMain shaunAndRebeccaAgents ⟨0⟩ ⟨0⟩)
  let sr := namedPermanent g0 "Shaun & Rebecca, Agents"
  let gy0 := (g0.player ⟨0⟩).graveyard.size
  let g1 := mustApply g0 ⟨0⟩ (.activateManaAbility sr.id 0 #[.colorless] #[])
  let manaAdded := (g1.player ⟨0⟩).manaPool.colorless == 1
  let notMilledYet := (g1.player ⟨0⟩).graveyard.size == gy0 && !g1.stack.isEmpty
  let g2 := Idle.settle g1 40
  let milledAfterResolve := (g2.player ⟨0⟩).graveyard.size == gy0 + 2
  manaAdded && notMilledYet && milledAfterResolve

/-! ### Bleeding Effect (9723, 9769) -/

#guard
  -- 9723, 9769: Shares flying and hexproof from white (NOT bare hexproof!) from graveyard creature
  -- card to battlefield creatures at beginning of combat; creatures entering later don't gain them.
  let testWhiteSrcAcr : CardDef := fromOracle ["White Guard ACR", "{W}", "Creature — Human", "1/1"]
  let g0 := addToGraveyardAcr (addPermanent (addPermanent (addPermanent acrMain bleedingEffect ⟨0⟩ ⟨0⟩)
    grizzlyBears ⟨0⟩ ⟨0⟩) testWhiteSrcAcr ⟨1⟩ ⟨1⟩) ⟨0⟩ testHexproofWhiteAcr
  let bear := namedPermanent g0 "Grizzly Bears"
  let whiteSrc := namedPermanent g0 "White Guard ACR"
  let gComb := Idle.settle (skipTo g0 .beginningOfCombat 40) 40
  let bearNow := gComb.object! bear.id
  let bearHas := gComb.hasFlying bearNow && !gComb.hasHexproof bearNow &&
    gComb.hasHexproofFrom bearNow (some whiteSrc) && !gComb.hasHexproofFrom bearNow (some bearNow)
  let gLate := addPermanent gComb hillGiant ⟨0⟩ ⟨0⟩
  let giant := namedPermanent gLate "Hill Giant"
  bearHas && !gLate.hasFlying giant

/-! ### Viewpoint Synchronization (9736) -/

#guard
  -- 9736: Searching library with 3 basic lands puts 2 tapped onto battlefield and 1 into hand;
  -- searching with only 2 basic lands puts both tapped onto battlefield and 0 into hand.
  let g0 := clearLibAcr acrMain ⟨0⟩
  let g0 := pushLibTopAcr (pushLibTopAcr (pushLibTopAcr g0 ⟨0⟩ forest) ⟨0⟩ island) ⟨0⟩ mountain
  let g0 := withGreenMana (addToHand (g0.addMana ⟨0⟩ .colorless 4) viewpointSynchronization ⟨0⟩) ⟨0⟩ 1
  let vs := handCardNamed g0 ⟨0⟩ "Viewpoint Synchronization"
  let g1 := passBoth (mustApply (mustApply g0 ⟨0⟩ (.cast vs.id)) ⟨0⟩ .pay)
  let libIds := (g1.player ⟨0⟩).library
  let g2 := Idle.settle (mustApply g1 ⟨0⟩ (.choosePermanents libIds)) 40
  let bfLands3 := ((g2.permanentsOf ⟨0⟩).filter (fun o => g2.isLand o && o.status.tapped)).size
  let handLands3 := (g2.player ⟨0⟩).hand.size
  -- Now with only 2 basic lands in library:
  let gB0 := clearLibAcr acrMain ⟨0⟩
  let gB0 := pushLibTopAcr (pushLibTopAcr gB0 ⟨0⟩ forest) ⟨0⟩ island
  let gB0 := withGreenMana (addToHand (gB0.addMana ⟨0⟩ .colorless 4) viewpointSynchronization ⟨0⟩) ⟨0⟩ 1
  let vsB := handCardNamed gB0 ⟨0⟩ "Viewpoint Synchronization"
  let gB1 := passBoth (mustApply (mustApply gB0 ⟨0⟩ (.cast vsB.id)) ⟨0⟩ .pay)
  let libIdsB := (gB1.player ⟨0⟩).library
  let gB2 := Idle.settle (mustApply gB1 ⟨0⟩ (.choosePermanents libIdsB)) 40
  let bfLands2 := ((gB2.permanentsOf ⟨0⟩).filter (fun o => gB2.isLand o && o.status.tapped)).size
  let handLands2 := (gB2.player ⟨0⟩).hand.size
  bfLands3 == 2 && handLands3 == 1 && bfLands2 == 2 && handLands2 == 0

/-! ### Fall of the First Civilization Ch III -/

#guard
  -- Ch III: each player chooses up to 3 nonland permanents they control, then destroys the rest
  -- (honoring indestructible).
  let g0 := addPermanent (addPermanent (addPermanent (addPermanent (addPermanent acrMain
    (testArtifactRelicAcr "Relic A") ⟨0⟩ ⟨0⟩)
    (testArtifactRelicAcr "Relic B") ⟨0⟩ ⟨0⟩)
    (testArtifactRelicAcr "Relic C") ⟨0⟩ ⟨0⟩)
    (testArtifactRelicAcr "Relic D") ⟨0⟩ ⟨0⟩)
    testIndestructibleAcr ⟨0⟩ ⟨0⟩
  let g0 := addPermanent g0 fallOfTheFirstCivilization ⟨0⟩ ⟨0⟩
  let saga := namedPermanent g0 "Fall of the First Civilization"
  let relA := namedPermanent g0 "Relic A"
  let relB := namedPermanent g0 "Relic B"
  let relC := namedPermanent g0 "Relic C"
  -- Put 2 lore counters on Saga, then advance to Player 0's next precombatMain so Ch III triggers!
  let g1 := g0.recordPutCounters saga.id .lore 2
  let gP1Main := skipTo (skipTo g1 .end 40) .precombatMain 40
  let gP0Main := skipTo (skipTo gP1Main .end 40) .precombatMain 40
  let g2 := passBoth gP0Main
  let g3 := match g2.pending with
    | .resolutionChoice ⟨0⟩ (.chooseObjects _) =>
      Idle.settle (mustApply g2 ⟨0⟩ (.choosePermanents #[relA.id, relB.id, relC.id])) 40
    | _ => g2
  hasPermanentAcr g3 ⟨0⟩ "Relic A" && hasPermanentAcr g3 ⟨0⟩ "Relic B" &&
    hasPermanentAcr g3 ⟨0⟩ "Relic C" && !hasPermanentAcr g3 ⟨0⟩ "Relic D" &&
    hasPermanentAcr g3 ⟨0⟩ "Steel Sentinel ACR"

/-! ### Chain Assassination (9726) -/

#guard
  -- 9726: Destroying an only creature does NOT draw a card (only target died); destroying an
  -- indestructible creature after another creature already died DOES draw a card!
  let g0 := addPermanent acrMain grizzlyBears ⟨1⟩ ⟨1⟩
  let bear := namedPermanent g0 "Grizzly Bears"
  let g0 := withBlackMana (addToHand (g0.addMana ⟨0⟩ .colorless 2) chainAssassination ⟨0⟩) ⟨0⟩ 2
  let ca := handCardNamed g0 ⟨0⟩ "Chain Assassination"
  let g1 := Idle.settle (mustApply (mustApply (mustApply g0 ⟨0⟩ (.cast ca.id)) ⟨0⟩ (.target (.permanent bear.id))) ⟨0⟩ .pay) 40
  let noDrawWhenOnlyTargetDied := (g1.player ⟨0⟩).hand.size == 0
  -- Now target Steel Sentinel (indestructible) after Grizzly Bears died this turn -> draws 1 card!
  let g2 := addPermanent g1 testIndestructibleAcr ⟨1⟩ ⟨1⟩
  let sent := namedPermanent g2 "Steel Sentinel ACR"
  let g2 := withBlackMana (addToHand (g2.addMana ⟨0⟩ .colorless 2) chainAssassination ⟨0⟩) ⟨0⟩ 2
  let ca2 := handCardNamed g2 ⟨0⟩ "Chain Assassination"
  let g3 := Idle.settle (mustApply (mustApply (mustApply g2 ⟨0⟩ (.cast ca2.id)) ⟨0⟩ (.target (.permanent sent.id))) ⟨0⟩ .pay) 40
  noDrawWhenOnlyTargetDied && hasPermanentAcr g3 ⟨1⟩ "Steel Sentinel ACR" &&
    (g3.player ⟨0⟩).hand.size == 1

/-! ### Ratonhnhaké:ton (9792) -/

#guard
  -- 9792: Ratonhnhaké:ton has hexproof and is unblockable before dealing damage; dealing combat
  -- damage creates a 1/1 Assassin token and reflexive trigger returns Iron Dagger ACR from graveyard
  -- and attaches it to that token, after which Ratonhnhaké:ton no longer has hexproof.
  let g0 := readyBfAcr (addToGraveyardAcr (addPermanent acrMain ratonhnhaketon ⟨0⟩ ⟨0⟩) ⟨0⟩ testEquipOneAcr)
  let rat := namedPermanent g0 "Ratonhnhaké:ton"
  let daggerGyId := ((g0.player ⟨0⟩).graveyard[0]?).get!
  let preHex := g0.hasHexproof rat
  let gAtk := skipToPending g0 .declareAttackers 40
  let g1 := mustApply gAtk ⟨0⟩ (.declareAttackers #[rat.id] (defender := some ⟨1⟩))
  let gBlk := skipToPending g1 .declareBlockers 40
  let g2 := passBoth (passBoth (mustApply gBlk ⟨1⟩ (.declareBlockers #[])))
  let g3 := Idle.settle (mustApply g2 ⟨0⟩ (.target (.card daggerGyId))) 40
  let ratNow := g3.object! rat.id
  let tokOpt := (g3.permanentsOf ⟨0⟩).find? (fun o => o.printed.isToken && g3.hasSubtype o .assassin)
  let daggerBfOpt := (g3.permanentsOf ⟨0⟩).find? (fun o => g3.name o == "Iron Dagger ACR")
  match tokOpt, daggerBfOpt with
  | some tok, some dag =>
    preHex && !g3.hasHexproof ratNow && dag.attachedTo == some tok.id
  | _, _ => false

/-! ### Ezio Auditore da Firenze (9781) -/

#guard
  -- 9781: Ezio deals combat damage to Player 1 at 10 life -> pay {W}{U}{B}{R}{G} queues reflexive
  -- trigger; even if Player 1 casts Salve (+5 life to 12) in response, Player 1 still loses the game!
  let g0 := readyBfAcr (addPermanent acrMain ezioAuditoreDaFirenze ⟨0⟩ ⟨0⟩)
  let g0 := { g0 with players := g0.players.map fun pl =>
      if pl.id == ⟨1⟩ then { pl with life := 10 } else pl }
  let g0 := addToHand g0 testGainLifeAcr ⟨1⟩
  let ezio := namedPermanent g0 "Ezio Auditore da Firenze"
  let salve := handCardNamed g0 ⟨1⟩ "Salve ACR"
  let gAtk := skipToPending g0 .declareAttackers 40
  let g1 := mustApply gAtk ⟨0⟩ (.declareAttackers #[ezio.id] (defender := some ⟨1⟩))
  let gBlk := skipToPending g1 .declareBlockers 40
  let g2 := passBoth (passBoth (mustApply gBlk ⟨1⟩ (.declareBlockers #[])))
  -- Add {W}{U}{B}{R}{G} to Player 0 and {W} to Player 1 in combatDamage (CR 500.4 empties between steps)
  let g2 := withWhiteMana (withBlueMana (withBlackMana (withRedMana (withGreenMana g2 ⟨0⟩ 1) ⟨0⟩ 1) ⟨0⟩ 1) ⟨0⟩ 1) ⟨0⟩ 1
  let g2 := withWhiteMana g2 ⟨1⟩ 1
  -- Accept paying {W}{U}{B}{R}{G} -> reflexive lose-game trigger goes on stack!
  let g3 := mustApply g2 ⟨0⟩ .accept
  -- Player 0 passes priority, Player 1 responds with Salve ACR gaining 5 life (to 12 life)
  let g4 := mustApply g3 ⟨0⟩ .pass
  let g5 := mustApply (mustApply g4 ⟨1⟩ (.cast salve.id)) ⟨1⟩ .pay
  let g6 := Idle.settle g5 40
  g6.over && g6.result == some (.won ⟨0⟩)

/-! ### Senu, Keen-Eyed Protector (9680, 9756) & Sigurd, Jarl of Ravensthorpe (9754) -/

#guard
  -- 9754: Sigurd putting a lore counter on a Saga already at its final chapter (3 lore counters
  -- with Chapter III trigger still on the stack so CR 704.5s hasn't sacrificed it yet) does NOT
  -- re-trigger Chapter III!
  let testAddLoreAcr : CardDef :=
    fromOracle ["Add Lore ACR", "{R}", "Instant", "Put a lore counter on target Saga."]
  let g0 := readyBfAcr (addPermanent (addPermanent acrMain sigurdJarlOfRavensthorpe ⟨0⟩ ⟨0⟩)
    theAesirEscapeValhalla ⟨0⟩ ⟨0⟩)
  let sig := namedPermanent g0 "Sigurd, Jarl of Ravensthorpe"
  let saga := namedPermanent g0 "The Aesir Escape Valhalla"
  let g1 := addToHand (g0.recordPutCounters saga.id .lore 2) testAddLoreAcr ⟨0⟩
  let addLore := handCardNamed g1 ⟨0⟩ "Add Lore ACR"
  let gAtk := skipToPending g1 .declareAttackers 40
  let g2 := withRedMana (mustApply gAtk ⟨0⟩ (.declareAttackers #[sig.id] (defender := some ⟨1⟩))) ⟨0⟩ 2
  -- Put the 3rd (final) lore counter on Saga at instant speed during combat -> Ch III goes on stack!
  let g3 := passBoth (mustApply (mustApply (mustApply g2 ⟨0⟩ (.cast addLore.id)) ⟨0⟩ (.target (.permanent saga.id))) ⟨0⟩ .pay)
  let g3 := match g3.pending with
    | .chooseTriggerToStack ⟨0⟩ => mustApply g3 ⟨0⟩ (.stackTriggers (List.range (g3.waitingTriggersOf ⟨0⟩).size).toArray)
    | _ => g3
  let g3 := match g3.pending with
    | .chooseTargets ⟨0⟩ => mustApply g3 ⟨0⟩ .decline
    | _ => g3
  let g3 := match g3.pending with
    | .chooseTargets ⟨0⟩ => mustApply g3 ⟨0⟩ .decline
    | _ => g3
  let stackBeforeBoast := g3.stack.size
  -- Boast {1}: put a 4th lore counter on Saga (already at 3 = final chapter) -> NO new chapter trigger!
  let g4 := mustApply (mustApply (mustApply g3 ⟨0⟩ (.activate sig.id 0)) ⟨0⟩ (.target (.permanent saga.id))) ⟨0⟩ .pay
  let g5 := passBoth g4
  let g6 := match g5.pending with
    | .resolutionChoice ⟨0⟩ (.chooseOption _) => mustApply g5 ⟨0⟩ (.chooseMode 0)
    | _ => g5
  let g6 := match g6.pending with
    | .chooseTargets ⟨0⟩ => mustApply g6 ⟨0⟩ .decline
    | _ => g6
  let chapterTrigs := g6.stack.filter (fun se => (g6.findObject? se.objectId).any (fun o => o.sourceId == some saga.id))
  (g6.object! saga.id).status.counterCount .lore == 4 && chapterTrigs.size == 1 && stackBeforeBoast >= 1

/-! ### PR Review Regression Guards (Conspiracy 9776, Disguise stack/copy/graveyard, Cloak 701.58b/e/g, Sokrates 616.1, Display Rank) -/

#guard
  -- 9776: Conspiracy grants chosen type to a typeless animated artifact (battlefield fast path)
  -- AND to a typeless creature card in hand/graveyard (off-battlefield fast path).
  let typelessCrAcr : CardDef :=
    { name := "Nameless Automaton ACR", manaCost := ManaCost.ofGeneric 2,
      types := #[.creature], subtypes := #[], power := some (.fixed 2), toughness := some (.fixed 2) }
  let g0 := addPermanent (addPermanent acrMain (testArtifactRelicAcr "Relic A") ⟨0⟩ ⟨0⟩) conspiracy ⟨0⟩ ⟨0⟩
  let g0 := addToHand g0 typelessCrAcr ⟨0⟩
  let con := namedPermanent g0 "Conspiracy"
  let rel := namedPermanent g0 "Relic A"
  let handCr := handCardNamed g0 ⟨0⟩ "Nameless Automaton ACR"
  let g1 : Game := { g0 with objects := g0.objects.map fun o =>
    if o.id == con.id then { o with status := { o.status with chosenCreatureType := some .assassin } } else o }
  -- Animate Relic A as a creature without adding any subtype
  let g2 := g1.createEffect
    (.layered (.objects #[rel.id]) (.types .add #[.creature] #[] #[] #[] #[] #[] false false) .untilEndOfTurn)
  let relNow := g2.object! rel.id
  let handNow := g2.object! handCr.id
  g2.isCreature relNow && g2.hasSubtype relNow .assassin && g2.hasSubtype handNow .assassin

#guard
  -- CR 702.168b / 708.2 / 707.10: Face-down Disguise spell on the stack has `ward {2}` in
  -- `currentKeywords`, `hasKeyword`, and `wardCostsOn`; copying it on the stack preserves
  -- `faceDownWard` and `ward {2}` both on the stack and after resolving onto the battlefield.
  let g0 := addToHand (acrMain.addMana ⟨0⟩ .colorless 3) arnoDorian ⟨0⟩
  let arno := handCardNamed g0 ⟨0⟩ "Arno Dorian"
  let g1 := mustApply (mustApply (mustApply g0 ⟨0⟩ (.cast arno.id)) ⟨0⟩ (.announceAlternativeCast true)) ⟨0⟩ .pay
  let stackSpell := g1.object! (g1.stack.back!).objectId
  let ward2 : KeywordAbility := .ward (CostSpec.ofMana (ManaCost.ofGeneric 2))
  let stackHasWard :=
    (g1.currentKeywords stackSpell).contains ward2 &&
    !(g1.wardCostsOn stackSpell).isEmpty
  let (g2, copyId?) := g1.copyStackSpellWithId stackSpell ⟨0⟩
  match copyId? with
  | none => false
  | some cid =>
    let stackCopy := g2.object! cid
    let copyStackWard :=
      stackCopy.status.faceDown && stackCopy.status.faceDownWard &&
      (g2.currentKeywords stackCopy).contains ward2 &&
      !(g2.wardCostsOn stackCopy).isEmpty
    let g3 := Idle.settle g2 40
    let fdPerms := (g3.permanentsOf ⟨0⟩).filter (·.status.faceDown)
    stackHasWard && copyStackWard && fdPerms.size == 2 &&
      fdPerms.all (fun o => o.status.faceDownWard && !(g3.wardCostsOn o).isEmpty)

#guard
  -- CR 701.58e: Cloaking multiple cards directly from a library enters them one at a time
  -- (distinct batch IDs), while Become Anonymous cloaks its already-exiled pile simultaneously.
  let g0 := clearLibAcr acrMain ⟨0⟩
  let g0 := pushLibTopAcr (pushLibTopAcr g0 ⟨0⟩ grizzlyBears) ⟨0⟩ hillGiant
  let libIds := (g0.player ⟨0⟩).library.reverse
  let evBefore := g0.events.size
  let g1 := g0.cloakIdsInOrder ⟨0⟩ libIds false
  let libMoveBatches := (g1.events.extract evBefore g1.events.size).filterMap fun ev =>
    match ev.change with
    | .rules (.zone (.moved _ _ _ .battlefield _ _ _)) => ev.batch
    | _ => none
  libMoveBatches.size == 2 && libMoveBatches[0]? != libMoveBatches[1]?

#guard
  -- CR 702.168b: A Disguise card in your graveyard can be cast face down via a clean graveyard
  -- cast permission ("You may cast creature spells from your graveyard."), but NOT via Flashback.
  let testGyCastPermAcr : CardDef :=
    { name := "Crypt Conduit ACR", manaCost := ManaCost.ofGeneric 2, types := #[.enchantment],
      staticAbilities := #[.ruleModifying none (.play (.mayPlayFrom .you .graveyard (.hasType .creature) false))] }
  let g0 := addToGraveyardAcr (addPermanent acrMain testGyCastPermAcr ⟨0⟩ ⟨0⟩) ⟨0⟩ arnoDorian
  let gyId := ((g0.player ⟨0⟩).graveyard[0]?).get!
  let g1 := g0.addMana ⟨0⟩ .colorless 3
  let canGyDisguise := g1.canCastMorphFaceDown ⟨0⟩ (g1.object! gyId)
  let g2 := Idle.settle (mustApply (mustApply (mustApply g1 ⟨0⟩ (.cast gyId)) ⟨0⟩ (.announceAlternativeCast true)) ⟨0⟩ .pay) 40
  let fdOpt := (g2.permanentsOf ⟨0⟩).find? (·.status.faceDown)
  canGyDisguise && fdOpt.any (·.status.faceDownWard)

#guard
  -- CR 615.12 / 616.1 (Sokrates ruling 9720): Under Sunspine Lynx + Furnace-style damage doubler,
  -- applying the doubler first doubles 6 -> 12 so Sokrates draws 6; applying Sokrates first draws
  -- 3 before doubling to 12; and two Sokrates instances on the same creature BOTH draw (distinct abilityIdx).
  let testDoublerAcr : CardDef :=
    fromOracle ["Damage Furnace ACR", "{1}{R}{R}{R}", "Enchantment",
      "If a source would deal damage to a permanent or player, it deals double that damage instead."]
  let g0 := readyBfAcr (addPermanent (addPermanent (addPermanent (addPermanent acrMain
    sokratesAthenianTeacher ⟨1⟩ ⟨1⟩) crawWurm ⟨0⟩ ⟨0⟩) sunspineLynx ⟨0⟩ ⟨0⟩) testDoublerAcr ⟨0⟩ ⟨0⟩)
  let sok := namedPermanent g0 "Sokrates, Athenian Teacher"
  let wurm := namedPermanent g0 "Craw Wurm"
  let furn := namedPermanent g0 "Damage Furnace ACR"
  let gAtk := skipToPending g0 .declareAttackers 40
  let g1 := mustApply gAtk ⟨0⟩ (.declareAttackers #[wurm.id] (defender := some ⟨1⟩))
  let g2 := mustApply g1 ⟨0⟩ .pass
  let g3 := Idle.settle (mustApply (mustApply g2 ⟨1⟩ (.activate sok.id 0)) ⟨1⟩ (.target (.permanent wurm.id))) 40
  let ridFurn : ReplacementId := { kind := .multiplyDamage, object := some furn.id }
  let ridSok : ReplacementId := { kind := .preventCombatDamageToPlayerDrawHalf, object := some wurm.id, player := some ⟨1⟩, abilityIdx := 0 }
  -- Doubler first: 6 -> 12, then Sokrates draws 12/2 = 6 each
  let gDoubFirst := { g3 with replacementOrder := #[ridFurn, ridSok] }
  let repDF := gDoubFirst.replaceDamage 6 (src? := some (gDoubFirst.object! wurm.id))
    (recipientPlayer? := some ⟨1⟩) (combat := true)
  -- Sokrates first: draws 6/2 = 3 each, then doubler doubles 6 -> 12
  let gSokFirst := { g3 with replacementOrder := #[ridSok, ridFurn] }
  let repSF := gSokFirst.replaceDamage 6 (src? := some (gSokFirst.object! wurm.id))
    (recipientPlayer? := some ⟨1⟩) (combat := true)
  -- Two Sokrates activations on Craw Wurm under Sunspine Lynx (no doubler) -> both instances draw 3+3!
  let gTwo0 := readyBfAcr (addPermanent (addPermanent (addPermanent acrMain
    sokratesAthenianTeacher ⟨1⟩ ⟨1⟩) crawWurm ⟨0⟩ ⟨0⟩) sunspineLynx ⟨0⟩ ⟨0⟩)
  let sok2 := namedPermanent gTwo0 "Sokrates, Athenian Teacher"
  let wurm2 := namedPermanent gTwo0 "Craw Wurm"
  let gTwo1 := mustApply (skipToPending gTwo0 .declareAttackers 40) ⟨0⟩ (.declareAttackers #[wurm2.id] (defender := some ⟨1⟩))
  let gTwo2 := Idle.settle (mustApply (mustApply (mustApply gTwo1 ⟨0⟩ .pass) ⟨1⟩ (.activate sok2.id 0)) ⟨1⟩ (.target (.permanent wurm2.id))) 40
  -- Untap Sokrates and activate a second time on the same Craw Wurm
  let gTwo2u := { gTwo2 with objects := gTwo2.objects.map fun o =>
    if o.id == sok2.id then { o with status := { o.status with tapped := false } } else o }
  let gTwo3 := Idle.settle (mustApply (mustApply (mustApply gTwo2u ⟨0⟩ .pass) ⟨1⟩ (.activate sok2.id 0)) ⟨1⟩ (.target (.permanent wurm2.id))) 40
  let gTwoPost := skipTo gTwo3 .postcombatMain 40
  repDF.amount == 12 && repDF.drawHalfSpecs.map (fun (_, _, d, _) => d) == #[6] &&
    repSF.amount == 12 && repSF.drawHalfSpecs.map (fun (_, _, d, _) => d) == #[3] &&
    (gTwoPost.player ⟨0⟩).hand.size == 6 && (gTwoPost.player ⟨1⟩).hand.size == 6

#guard
  -- CR 701.58b / ruling 9684 & CR 701.58g: Cloak mana-cost turn-face-up checks the underlying
  -- printed card face (ignoring Layer-1 copy effects), and `turnPermanentFaceUp` blocks turning a
  -- cloaked instant/sorcery face up and cites CR 701.58g.
  let g0 := addPermanent acrMain (testArtifactRelicAcr "Relic A") ⟨0⟩ ⟨0⟩
  let g0 := addPermanent g0 grizzlyBears ⟨0⟩ ⟨0⟩
  let g0 := addPermanent g0 shock ⟨0⟩ ⟨0⟩
  let rel := namedPermanent g0 "Relic A"
  let bear := namedPermanent g0 "Grizzly Bears"
  let shk := namedPermanent g0 "Shock"
  let g1 : Game := { g0 with objects := g0.objects.map fun o =>
    if o.id == rel.id || o.id == bear.id || o.id == shk.id then
      { o with status := { o.status with faceDown := true, manifested := true, faceDownWard := true } }
    else o }
  -- Copy effect makes cloaked noncreature Relic A copy Grizzly Bears, and cloaked creature Grizzly Bears copy Relic A
  let g2 := g1.createEffect (.layered (.objects #[rel.id]) (.copy grizzlyBears) .untilEndOfTurn)
  let g2 := g2.createEffect (.layered (.objects #[bear.id]) (.copy (testArtifactRelicAcr "Relic A")) .untilEndOfTurn)
  let relHasTurnUp := (g2.activatedAbilitiesOf (g2.object! rel.id)).any (·.isTurnFaceUp)
  let bearHasTurnUp := (g2.activatedAbilitiesOf (g2.object! bear.id)).any (·.isTurnFaceUp)
  let g3 := g2.turnPermanentFaceUp ⟨0⟩ shk.id
  let shkStayedFd := (g3.object! shk.id).status.faceDown
  let logged58g := g3.log.back?.any (·.contains "CR 701.58g")
  let distinctRank :=
    KeywordAbility.displayOrder (.disguise (CostSpec.ofMana (ManaCost.ofGeneric 2))) !=
      KeywordAbility.displayOrder (.offspring (CostSpec.ofMana (ManaCost.ofGeneric 2)))
  !relHasTurnUp && bearHasTurnUp && shkStayedFd && logged58g && distinctRank

#guard
  -- CR 202.3b / 601.3 / 708.2a / 702.168b: Face-down Morph/Disguise permission probes have
  -- mana value 0 (not 3). A graveyard MV <= 2 permission allows casting Arno Dorian (printed MV 4)
  -- face down (and forbids casting it face up), while a graveyard MV >= 3 permission forbids
  -- casting it face down (and allows face up).
  let testGyMvLe2Acr : CardDef :=
    { name := "Lurrus Conduit ACR", manaCost := ManaCost.ofGeneric 2, types := #[.enchantment],
      staticAbilities := #[.ruleModifying none (.play (.mayPlayFrom .you .graveyard
        (.all #[.hasType .creature, .stat .manaValue .le (.const 2)]) false))] }
  let testGyMvGe3Acr : CardDef :=
    { name := "High MV Conduit ACR", manaCost := ManaCost.ofGeneric 2, types := #[.enchantment],
      staticAbilities := #[.ruleModifying none (.play (.mayPlayFrom .you .graveyard
        (.stat .manaValue .ge (.const 3)) false))] }
  let gLe0 := addToGraveyardAcr (addPermanent acrMain testGyMvLe2Acr ⟨0⟩ ⟨0⟩) ⟨0⟩ arnoDorian
  let gyLeId := ((gLe0.player ⟨0⟩).graveyard[0]?).get!
  let gLe1 := gLe0.addMana ⟨0⟩ .colorless 3
  let leCantFront := !gLe1.canCastFrontFace ⟨0⟩ (gLe1.object! gyLeId)
  let leCanMorph := gLe1.canCastMorphFaceDown ⟨0⟩ (gLe1.object! gyLeId)
  let gLeStart := mustApply gLe1 ⟨0⟩ (.cast gyLeId)
  let leDeclineErr := !(gLeStart.apply ⟨0⟩ (.announceAlternativeCast false)).isOk
  let gLeCast := Idle.settle (mustApply (mustApply gLeStart ⟨0⟩ (.announceAlternativeCast true)) ⟨0⟩ .pay) 40
  let leHasWard := (gLeCast.permanentsOf ⟨0⟩).any (fun o => o.status.faceDown && o.status.faceDownWard)
  let gGe0 := addToGraveyardAcr (addPermanent acrMain testGyMvGe3Acr ⟨0⟩ ⟨0⟩) ⟨0⟩ arnoDorian
  let gyGeId := ((gGe0.player ⟨0⟩).graveyard[0]?).get!
  let geCanFront := gGe0.canCastFrontFace ⟨0⟩ (gGe0.object! gyGeId)
  let geCantMorph := !gGe0.canCastMorphFaceDown ⟨0⟩ (gGe0.object! gyGeId)
  leCantFront && leCanMorph && leDeclineErr && leHasWard && geCanFront && geCantMorph

#guard
  -- CR 702.168b / 608.2g: Resolution cast from graveyard (`validateResolutionCast`,
  -- `canDefaultCastCard`, and `executeResolutionCast`) allows casting a Disguise card face down
  -- for {3} when `onlyExplicitPerm := false` and the filter permits creature spells, rejects when
  -- `onlyExplicitPerm := true` with no explicit graveyard permission, and rejects when the filter
  -- restricts to `.fromGraveyardArtifactInstantOrSorcery`.
  let g0 := (addToGraveyardAcr acrMain ⟨0⟩ arnoDorian).addMana ⟨0⟩ .colorless 3
  let gyId := ((g0.player ⟨0⟩).graveyard[0]?).get!
  let openSpec : ResolutionCastSpec := {
    eligible := #[gyId]
    withoutPaying := false
    onlyExplicitPerm := false
    filter := .any
    prompt := "may cast that card from your graveyard"
  }
  let explicitOnlySpec : ResolutionCastSpec := { openSpec with onlyExplicitPerm := true }
  let openCanDefault := g0.canDefaultCastCard ⟨0⟩ openSpec gyId
  let openValOk := (g0.validateResolutionCast ⟨0⟩ openSpec gyId).isOk
  let gPrompt := g0.change (.pending (.resolutionChoice ⟨0⟩ (.castDuringResolution openSpec)))
  let gCast := Idle.settle (mustApply (mustApply (mustApply gPrompt ⟨0⟩ (.cast gyId)) ⟨0⟩ (.announceAlternativeCast true)) ⟨0⟩ .pay) 40
  let fdWard := (gCast.permanentsOf ⟨0⟩).any (fun o => o.status.faceDown && o.status.faceDownWard)
  let explicitCantDefault := !g0.canDefaultCastCard ⟨0⟩ explicitOnlySpec gyId
  -- Artifact creature with Disguise cannot be cast face down under an artifact/instant/sorcery filter
  let testArtDisguiseAcr : CardDef :=
    { name := "Clockwork Spy ACR", manaCost := { symbols := #[.generic 2, .colored .blue, .colored .red] },
      types := #[.artifact, .creature], power := some (.fixed 3), toughness := some (.fixed 3),
      keywords := #[.disguise (CostSpec.ofMana (ManaCost.ofGeneric 2))] }
  let gArt := (addToGraveyardAcr acrMain ⟨0⟩ testArtDisguiseAcr).addMana ⟨0⟩ .colorless 3
  let artId := ((gArt.player ⟨0⟩).graveyard[0]?).get!
  let artSpec : ResolutionCastSpec := {
    eligible := #[artId]
    withoutPaying := false
    filter := .fromGraveyardArtifactInstantOrSorcery
    prompt := "may cast an artifact, instant, or sorcery card from your graveyard"
  }
  let artCantDefaultFd := !gArt.canDefaultCastCard ⟨0⟩ artSpec artId
  openCanDefault && openValOk && fdWard && explicitCantDefault && artCantDefaultFd

#guard
  -- CR 615.12 / 616.1: When Sokrates applies before a damage-redirection replacement under
  -- Sunspine Lynx ("Damage can't be prevented"), the redirect still redirects the 6 combat
  -- damage onto the permanent AND both players still draw 3 cards from `rep.drawHalfSpecs`.
  let testRedirectorAcr : CardDef :=
    { name := "Damage Redirector ACR", manaCost := ManaCost.ofGeneric 4,
      types := #[.creature], power := some (.fixed 2), toughness := some (.fixed 10),
      staticAbilities := #[.replacement none (.redirectDamage (.player .you) .this)] }
  let g0 := readyBfAcr (addPermanent (addPermanent (addPermanent (addPermanent acrMain
    sokratesAthenianTeacher ⟨1⟩ ⟨1⟩) crawWurm ⟨0⟩ ⟨0⟩) sunspineLynx ⟨0⟩ ⟨0⟩) testRedirectorAcr ⟨1⟩ ⟨1⟩)
  let sok := namedPermanent g0 "Sokrates, Athenian Teacher"
  let wurm := namedPermanent g0 "Craw Wurm"
  let redir := namedPermanent g0 "Damage Redirector ACR"
  let g1 := mustApply (skipToPending g0 .declareAttackers 40) ⟨0⟩ (.declareAttackers #[wurm.id] (defender := some ⟨1⟩))
  let g2 := Idle.settle (mustApply (mustApply (mustApply g1 ⟨0⟩ .pass) ⟨1⟩ (.activate sok.id 0)) ⟨1⟩ (.target (.permanent wurm.id))) 40
  let ridSok : ReplacementId := { kind := .preventCombatDamageToPlayerDrawHalf, object := some wurm.id, player := some ⟨1⟩, abilityIdx := 0 }
  let ridRedir : ReplacementId := { kind := .redirectDamage, object := some redir.id }
  let gOrd := { g2 with replacementOrder := #[ridSok, ridRedir] }
  let gPost := skipTo gOrd .postcombatMain 40
  (gPost.player ⟨1⟩).life == 20 &&
    (gPost.object! redir.id).status.damage == 6 &&
    (gPost.player ⟨0⟩).hand.size == 3 &&
    (gPost.player ⟨1⟩).hand.size == 3

#guard
  -- CR 118.8 / 118.9a / 601.2f / 702.168b: Casting a Disguise card face down from a graveyard via
  -- a static extra-cost permission (Kotis, Sibsig Champion; Osteomancer Adept) preserves the
  -- permission's additional cost and entry counter (and clears the finality counter when an
  -- unrestricted permission applies instead).
  let gK0 := addToGraveyardAcr (addToGraveyardAcr (addToGraveyardAcr
    (addPermanent acrMain kotisSibsigChampion ⟨0⟩ ⟨0⟩) ⟨0⟩ arnoDorian) ⟨0⟩ grizzlyBears) ⟨0⟩ grizzlyBears
  let kArnoId := ((gK0.player ⟨0⟩).graveyard[0]?).get!
  -- Only 2 other cards in graveyard: Kotis's "exile three other cards" cannot be paid.
  let kotisCantWith2 := !gK0.canCastMorphFaceDown ⟨0⟩ (gK0.object! kArnoId)
  -- With 3 other cards in graveyard: Kotis requires exiling 3 cards in addition to paying {3}.
  let gK1 := (addToGraveyardAcr gK0 ⟨0⟩ grizzlyBears).addMana ⟨0⟩ .colorless 3
  let kOtherIds := (gK1.player ⟨0⟩).graveyard.filter (· != kArnoId)
  let kotisCanWith3 := gK1.canCastMorphFaceDown ⟨0⟩ (gK1.object! kArnoId)
  let gKPayMana := mustApply (mustApply (mustApply gK1 ⟨0⟩ (.cast kArnoId)) ⟨0⟩ (.announceAlternativeCast true)) ⟨0⟩ .pay
  let kotisPromptsExile :=
    match gKPayMana.pending with
    | .resolutionChoice ⟨0⟩ (.payProposalCost _ (.costPicks _ _)) => true
    | _ => false
  let gKDeclined := mustApply gKPayMana ⟨0⟩ .decline
  let kotisDeclineReverses := (gKDeclined.permanentsOf ⟨0⟩).all (!·.status.faceDown)
  let gKDone := Idle.settle (mustApply gKPayMana ⟨0⟩ (.choosePermanents kOtherIds)) 40
  let kotisFdWard := (gKDone.permanentsOf ⟨0⟩).any (fun o => o.status.faceDown && o.status.faceDownWard)
  let kotisExiled3 :=
    (gKDone.objects.filter (·.zone == .exile)).size == 3 && (gKDone.player ⟨0⟩).graveyard.isEmpty
  -- Osteomancer Adept: forage additional cost + finality counter; also test switching from an
  -- unrestricted MV >= 3 permission (matching face-up Arno Dorian MV 4) to Osteomancer Adept on
  -- face-down Disguise (MV 0).
  let testGyMvGe3Acr : CardDef :=
    { name := "High MV Conduit ACR 2", manaCost := ManaCost.ofGeneric 2, types := #[.enchantment],
      staticAbilities := #[.ruleModifying none (.play (.mayPlayFrom .you .graveyard
        (.stat .manaValue .ge (.const 3)) false))] }
  let gO0 := readyBfAcr (addPermanent (addPermanent acrMain osteomancerAdept ⟨0⟩ ⟨0⟩) testGyMvGe3Acr ⟨0⟩ ⟨0⟩)
  let gO0 := addToGraveyardAcr (addToGraveyardAcr (addToGraveyardAcr (addToGraveyardAcr gO0
    ⟨0⟩ arnoDorian) ⟨0⟩ grizzlyBears) ⟨0⟩ grizzlyBears) ⟨0⟩ grizzlyBears
  let osteo := namedPermanent gO0 "Osteomancer Adept"
  let oArnoId := ((gO0.player ⟨0⟩).graveyard[0]?).get!
  let oOtherIds := (gO0.player ⟨0⟩).graveyard.filter (· != oArnoId)
  let gO1 := (Idle.settle (mustApply gO0 ⟨0⟩ (.activate osteo.id 0)) 40).addMana ⟨0⟩ .colorless 3
  let gOPayMana := mustApply (mustApply (mustApply gO1 ⟨0⟩ (.cast oArnoId)) ⟨0⟩ (.announceAlternativeCast true)) ⟨0⟩ .pay
  let osteoPromptsForage :=
    match gOPayMana.pending with
    | .resolutionChoice ⟨0⟩ (.payProposalCost _ (.costPicks _ _)) => true
    | _ => false
  let gODone := Idle.settle (mustApply gOPayMana ⟨0⟩ (.choosePermanents oOtherIds)) 40
  let osteoFdFinality := (gODone.permanentsOf ⟨0⟩).any fun o =>
    o.status.faceDown && o.status.faceDownWard && o.status.counters.count .finality == 1
  -- When an unrestricted creature graveyard permission ALSO applies, no forage and no finality counter.
  let testUnrestGyAcr : CardDef :=
    { name := "Free Crypt ACR", manaCost := ManaCost.ofGeneric 2, types := #[.enchantment],
      staticAbilities := #[.ruleModifying none (.play (.mayPlayFrom .you .graveyard (.hasType .creature) false))] }
  let gOFree := addPermanent gO1 testUnrestGyAcr ⟨0⟩ ⟨0⟩
  let gOFreeDone := Idle.settle (mustApply (mustApply (mustApply gOFree ⟨0⟩ (.cast oArnoId)) ⟨0⟩ (.announceAlternativeCast true)) ⟨0⟩ .pay) 40
  let freeNoFinality := (gOFreeDone.permanentsOf ⟨0⟩).any fun o =>
    o.status.faceDown && o.status.faceDownWard && o.status.counters.count .finality == 0
  kotisCantWith2 && kotisCanWith3 && kotisPromptsExile && kotisDeclineReverses &&
    kotisFdWard && kotisExiled3 && osteoPromptsForage && osteoFdFinality && freeNoFinality

end Mtg.Engine.AcrRulingTests.Part2
