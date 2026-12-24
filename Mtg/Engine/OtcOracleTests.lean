import Mtg.Engine.Catalog
import Mtg.Engine.Catalog.OutlawsOfThunderJunctionCommander
import Mtg.Engine.Game
import Mtg.Engine.Agent
import Mtg.Engine.Deck
import Mtg.Engine.OracleData
import Mtg.Engine.Tests.Common
import Mtg.Engine.Tests.RulingLookup

/-!
# Outlaws of Thunder Junction Commander (OTC) Oracle rulings table invariants & gameplay checks

Every official Gatherer judge ruling for *Outlaws of Thunder Junction Commander* (OTC) is
recorded in `uniqueOracleRulings` (707 unique comments across 219 ruled cards / 885 card-ruling
pairs: 238 new OTC rulings `10865–11102` plus 469 shared with earlier sets). Full OTC
catalog-to-ruling card-name coverage and `modellingError?` checks run natively in
`Mtg/OracleRoundtrip.lean`.

Live `Game` checks in `Part2` exercise official Gatherer OTC rulings across:
- **Cipher (CR 702.99a)** (`10919`, `10931`, `10938`, `10943`, `10959`, `11021`, `11025`, `11040`,
  `11069`, `11072`, `11074`): *Arcane Heist* resolving to cast an opponent's graveyard spell with
  exile replacement, encoding onto a creature without targeting, combat-damage copy-cast without
  re-encoding, control change transferring the trigger, Layer 6 ability removal suppressing the
  trigger while remaining encoded, and declining cipher.
- **Will of the council (CR 701.38)** (`10881`, `10893`, `10986`, `10996`, `11003`): *Council's
  Judgment* mandatory turn-order voting, non-targeting hexproof/protection bypass, unanimous exile,
  tie exiling all tied permanents simultaneously, and empty candidate pool exiling nothing.
- **The Mimeoplasm** (`11013`, `11042`, `11048`, `11065`, `11076`): exiling two creature cards
  across different graveyards, entering as a copy of the first with `+1/+1` counters equal to the
  second's power (stacking with copied ETB `+1/+1` counters), and refusing to exile only one card.
- **Baleful Mastery** (`10925`, `10961`, `10964`, `11029`): normal `{3}{B}` cast vs. alternative
  `{1}{B}` cast making an opponent draw while preserving mana value 4 on the stack.
- **Forger's Foundry** (`11023`, `11027`, `11052`, `11071`, `11077`): spending Foundry mana on
  MV ≤ 3 instant/sorcery to exile it linked to Foundry, casting linked cards free, stack MV check
  with `X`, and exile trigger still working after Foundry leaves the battlefield.
- **Marshland Bloodcaster** (`10896`, `10940`, `10957`, `10990`): paying life equal to mana value
  for the next spell cast this turn, and consuming the one-shot permission even if declined.
- **Bloodthirsty Adversary** (`10874`, `10888`, `11054`), **Felix Five-Boots** (`10899`, `10900`),
  **Dune Chanter** & **Yuma, Proud Protector** (`11102`), **Graywater's Fixer** (`10907`),
  **Thieving Skydiver** (`10935`, `11018`, `11044`), **Winding Way**, **Aetherborn Marauder**
  (`10917`, `11075`, `11080`, `11084`), **Void Attendant** (`10998`), **Bladegriff Prototype**
  (`10897`, `10930`), **Cataclysmic Prospecting**, **Thieving Varmint** (`11088`), **Stolen Goods**
  (`10948`, `11066`, `11092`), **Seize the Spotlight**, **We Ride at Dawn** (`10963`),
  **Mistmeadow Skulk** (`10870`, `11036`, `11055`), **Arcane Bombardment** (`10911`, `10976`),
  **Finale of Promise** (`10877`, `11020`), **Dire Fleet Ravager** (`10902`), and
  **Nantuko Cultivator** (`10927`, `11078`).
-/

namespace Mtg.Engine.OtcRulingTests.Part1
open Mtg.Engine

#guard uniqueOracleRulingCount == 13704
#guard uniqueOtcOracleRulingCount == 707
#guard uniqueOtcOracleRulings.all (fun r => (otcRuling r.id).id == r.id)
#guard uniqueOtcOracleRulings.all (fun r => r.sets.any (· == "otc"))
#guard (uniqueOtcOracleRulings.filter (fun r => r.id ≥ 10865)).size == 238

/-! ### Complete verbatim check for all 238 new OTC rulings (10865–11102) -/

#guard (checkRulingComments #[
  (10865, "\"Cascade\" means \"When you cast this spell, exile cards from the top of your libr"),
  (10866, "\"Outlaw sources\" include any objects with at least one of the Assassin, Mercenar"),
  (10867, "A creature controlled by an opponent that deals combat damage to another opponen"),
  (10868, "A creature that's both a Plant and a Treefolk gets only +2/+0 from Kirri's first"),
  (10869, "A creature with a \"partner with\" ability can't partner with any creature other t"),
  (10870, "A face-down creature has a mana value of 0, so Mistmeadow Skulk doesn't have pro"),
  (10871, "A nonland permanent card is an artifact, creature, enchantment, or planeswalker "),
  (10872, "A split card that's an instant and a sorcery card may be the target of Finale of"),
  (10873, "Activating the ability with X = 0 will cause all creatures you control to become"),
  (10874, "After you pay the {2}{R} cost one or more times, a second ability triggers and y"),
  (10875, "Any cards you don't cast will remain in exile."),
  (10876, "Any change to a land's type or abilities gained by a land can affect the types o"),
  (10877, "As Finale of Promise resolves, first you cast the target instant card and/or the"),
  (10878, "As the first mode is performed, first the player whose turn it is chooses a card"),
  (10879, "As the third mode is performed, first the player whose turn it chooses a creatur"),
  (10880, "As you activate a ninjutsu ability, you reveal the Ninja card in your hand and r"),
  (10881, "Because the votes are cast in turn order, each player will know the votes of pla"),
  (10882, "Bounty Board's last ability looks for any bounty counter on any creature, not ju"),
  (10883, "Cactus Preserve doesn't care about any restrictions or riders your lands put on "),
  (10884, "Cactus Preserve's second ability checks the effects of all mana-producing abilit"),
  (10885, "Card types that can appear on cards in a graveyard include artifact, creature, e"),
  (10886, "Casting the card causes it to leave exile. You can't cast it multiple times."),
  (10887, "Causing an opponent to lose the game after you've announced that you're casting "),
  (10888, "Copies cast this way are cast during the resolution of the ability. You don't ha"),
  (10889, "Crackling Spellslinger's second ability triggers if you cast it from any zone. I"),
  (10890, "Creatures with reach (such as Giant Spider) don't actually have flying, so they "),
  (10891, "Dazzling Sphinx's triggered ability lets you cast the exiled card during the res"),
  (10892, "Dunes of the Dead's second ability doesn't allow you to sacrifice it whenever yo"),
  (10893, "Each player must vote for one of the candidate permanents. They can't abstain."),
  (10894, "Effects that reduce what you pay to cast a spell don't affect its mana value."),
  (10895, "Electrostatic Field's triggered ability resolves before the spell that caused it"),
  (10896, "Even after the ability resolves, you may choose to not pay life rather than pay "),
  (10897, "Even though the player who was dealt damage chooses the target for Bladegriff Pr"),
  (10898, "Fallen Shinobi's triggered ability doesn't change when you can play the exiled c"),
  (10899, "Felix's last ability affects only triggered abilities whose trigger conditions r"),
  (10900, "Felix's last ability doesn't copy the triggered ability; it just causes the abil"),
  (10901, "For each chosen mode, perform that mode in its entirety before continuing on to "),
  (10902, "For example, if you have 13 life, you'll lose 5 life."),
  (10903, "Gaining control of a creature doesn't cause you to gain control of any Auras or "),
  (10904, "Genesis Hydra's first ability will resolve before Genesis Hydra does. Notably, i"),
  (10905, "Ghostly Pilferer's first ability triggers during your untap step, but it's put o"),
  (10906, "Gonti doesn't change when you can cast the exiled card. For example, if you exil"),
  (10907, "Graywater's Fixer itself doesn't have encore. Its ability applies only while it'"),
  (10908, "Hazezon doesn't allow you to activate abilities (such as cycling) of land cards "),
  (10909, "Hazezon doesn't change the times when you can play those land cards. You can sti"),
  (10910, "If \"the rest\" is zero cards, either because X was 0 or because X was 1 and that "),
  (10911, "If Arcane Bombardment leaves the battlefield, the exiled cards remain in exile. "),
  (10912, "If Cactus Preserve becomes a creature but you haven't controlled it continuously"),
  (10913, "If Scaretiller becomes tapped while casting a spell or activating an ability, th"),
  (10914, "If a Treasure you control is already a creature when Vihaan's second ability res"),
  (10915, "If a card has {X} in its mana cost, you must choose 0 as its value."),
  (10916, "If a card with jump-start is put into your graveyard during your turn, you'll be"),
  (10917, "If a creature has been dealt damage, that damage remains marked on it until the "),
  (10918, "If a creature leaves the battlefield while the ability granted to it by Dead Bef"),
  (10919, "If a creature with an encoded card deals combat damage to more than one player s"),
  (10920, "If a creature with trample you control would deal combat damage to a blocking cr"),
  (10921, "If a creature you control but don't own dies at the same time that its owner lea"),
  (10922, "If a creature you control but don't own dies at the same time that your life tot"),
  (10923, "If a player has 1 life, that player loses 1 life. If each player has 0 life afte"),
  (10924, "If a spell or ability causes you to put cards into your hand without specificall"),
  (10925, "If an effect increases or decreases the cost of spells you cast, that cost incre"),
  (10926, "If an effect instructs you to draw multiple cards, Niv-Mizzet's first triggered "),
  (10927, "If an effect modifies how many +1/+1 counters you put on Nantuko Cultivator, the"),
  (10928, "If an effect such as that of Chandra's Pyrohelix asks you to divide damage among"),
  (10929, "If an instant or sorcery card you cast this way is countered, it will still be e"),
  (10930, "If an opponent dealt damage by Bladegriff Prototype leaves the game before the t"),
  (10931, "If another player gains control of the creature, that player will control the tr"),
  (10932, "If any of the cards are land cards (perhaps because they were lands that had bec"),
  (10933, "If multiple land cards are put into your graveyard at once, Turntimber Sower's f"),
  (10934, "If one of those creatures was enchanted, its Aura won't be put into a player's g"),
  (10935, "If the Equipment can't be attached to Thieving Skydiver, most likely because Thi"),
  (10936, "If the card was both a land and a creature (such as Dryad Arbor), you will creat"),
  (10937, "If the countered spell had {X} in its mana cost, include the value chosen for th"),
  (10938, "If the creature leaves the battlefield, the exiled card will no longer be encode"),
  (10939, "If the exiled instant or sorcery card has an {X} in its mana cost, you must choo"),
  (10940, "If the next spell you cast has {X} in its mana cost, you must choose 0 as the va"),
  (10941, "If the opponent exiles their entire library without exiling an instant or sorcer"),
  (10942, "If the spell that's copied is modal (that is, it says \"Choose one—\" or the like)"),
  (10943, "If the spell with cipher doesn't resolve, none of its effects will happen, inclu"),
  (10944, "If the target player is an illegal target by the time Ukkima's last ability trie"),
  (10945, "If there are no nonland cards left in that library, the opponent will exile all "),
  (10946, "If you can't cast a card, perhaps because there are no legal targets available, "),
  (10947, "If you can't cast one of the target instant or sorcery cards, perhaps because th"),
  (10948, "If you can't cast the nonland card (perhaps because there are no legal targets a"),
  (10949, "If you cast Electric Revelation using flashback, you must still pay its addition"),
  (10950, "If you cast a card \"without paying its mana cost,\" you can't choose to cast it f"),
  (10951, "If you cast a card \"without paying its mana cost,\" you can't choose to cast it f"),
  (10952, "If you cast a card \"without paying its mana cost,\" you can't pay alternative cos"),
  (10953, "If you cast a card exiled with Smirking Spelljacker, it will go to the stack. Fr"),
  (10954, "If you cast a card without paying its mana cost, you can't choose to cast it for"),
  (10955, "If you cast a permanent spell this way, it will enter under your control when it"),
  (10956, "If you cast a spell \"without paying its mana cost,\" you can't choose to cast it "),
  (10957, "If you cast a spell for another cost \"rather than pay its mana cost,\" you can't "),
  (10958, "If you cast a spell with {X} in its cost without paying its mana cost, you must "),
  (10959, "If you cast an instant or sorcery spell with cipher this way, you may exile the "),
  (10960, "If you choose not to cast the copy, or you can't cast it (perhaps because there "),
  (10961, "If you choose to pay one alternative cost, you can't pay any other alternative c"),
  (10962, "If you control a second Angrath's Marauders, damage dealt by sources you control"),
  (10963, "If you control another player's commander, you won't create a Mercenary when you"),
  (10964, "If you copy a \"Mastery\" spell and the alternative cost was paid, the copy will r"),
  (10965, "If you don't cast the exiled instant or sorcery card, it's put on the bottom of "),
  (10966, "If you give double strike to a creature after either first-strike or normal comb"),
  (10967, "If you give double strike to a creature with first strike after first-strike com"),
  (10968, "If you have three non-sorcery card types among cards in your graveyard at the ti"),
  (10969, "If you have two commanders and they're both declared as attackers, We Ride at Da"),
  (10970, "If you leave the game, any remaining face-down exiled cards remain exiled face d"),
  (10971, "If you leave the game, the card remains exiled face down indefinitely. No player"),
  (10972, "If you really want, you can choose zero modes for Rankle's triggered ability, bu"),
  (10973, "If you sacrifice Dunes of the Dead to pay the activation cost of an ability, you"),
  (10974, "If you somehow control two Felixes, a creature you control dealing combat damage"),
  (10975, "If you wish to cast the exiled card, you must cast it while Chaos Wand's ability"),
  (10976, "If you've already cast an instant or sorcery spell the turn that Arcane Bombardm"),
  (10977, "If your Commander deck has two commanders, you can only include cards whose own "),
  (10978, "If your life total is brought to 0 or less at the same time that Ukkima is dealt"),
  (10979, "In a Two-Headed Giant game, Electrostatic Field's triggered ability causes the o"),
  (10980, "In a Two-Headed Giant game, Rankle's second mode causes each team to lose 1 life"),
  (10981, "In a Two-Headed Giant game, each player loses a third of the team's life total r"),
  (10982, "In a multiplayer game, if a player leaves the game, all cards that player owns l"),
  (10983, "In a multiplayer game, if a player leaves the game, all cards that player owns l"),
  (10984, "In a multiplayer game, you choose which opponent takes the prescribed action as "),
  (10985, "In the Commander variant, you can produce mana that isn't of your commander's co"),
  (10986, "In the unusual case that no permanents have any votes, nothing is exiled."),
  (10987, "It doesn't matter where your commander is (or commanders are, if you have more t"),
  (10988, "Kaza's cost reduction can reduce only generic mana in a spell's cost. It can't r"),
  (10989, "Lock and Load will count any other instant and sorcery spells you've cast this t"),
  (10990, "Marshland Bloodcaster's ability affects the next spell you cast after the abilit"),
  (10991, "Mass Mutiny can target untapped creatures."),
  (10992, "Mirror Entity's ability overwrites any effects that previously set a creature's "),
  (10993, "Neither mode of Scaretiller's ability counts as playing a land. It can put a lan"),
  (10994, "Nighthawk Scavenger counts card types, not cards. If the only card in your oppon"),
  (10995, "Niv-Mizzet's second triggered ability resolves before the spell that caused it t"),
  (10996, "None of the candidate permanents are targeted. Players may vote for a permanent "),
  (10997, "Once Ghostly Pilferer has been blocked, activating its last ability doesn't caus"),
  (10998, "Once you announce that you're activating this ability, players can't respond unt"),
  (10999, "Perennial Behemoth doesn't allow you to activate abilities (such as cycling) of "),
  (11000, "Perennial Behemoth doesn't change the times when you can play those land cards. "),
  (11001, "Players can cast spells and activate abilities after Niv-Mizzet's second trigger"),
  (11002, "Players can cast spells and activate abilities after the second triggered abilit"),
  (11003, "Players can't do anything after they finishing voting but before the \"winning\" p"),
  (11004, "Pteramander's activated ability can't reduce itself to less than {U} to activate"),
  (11005, "Pyretic Charge affects only creatures you control at the time it resolves. Creat"),
  (11006, "Replacement effects are unaffected by Felix's last ability. For example, if Char"),
  (11007, "Rumbleweed's first ability doesn't change its mana value, which is always 11."),
  (11008, "Rumbleweed's last ability affects only creatures you control at the time it reso"),
  (11009, "Sand Scout must be on the battlefield for its last ability to trigger. If it is "),
  (11010, "Savvy Trader's last ability can't reduce the amount of colored mana you pay for "),
  (11011, "Savvy Trader's last ability doesn't change the mana cost or mana value of any sp"),
  (11012, "Scaretiller's ability is a triggered ability, not an activated ability. It doesn"),
  (11013, "Specifically, if The Mimeoplasm as a copy of a creature card that enters the bat"),
  (11014, "Spells that can't be countered can still be exiled by Smirking Spelljacker's tri"),
  (11015, "Spells that were cast before Eris entered the battlefield count. If Eris was the"),
  (11016, "The ability that defines Nighthawk Scavenger's power applies in all zones, not j"),
  (11017, "The ability that defines Smoldering Stagecoach's power works in all zones, not j"),
  (11018, "The control-change effect of Thieving Skydiver lasts indefinitely. It doesn't we"),
  (11019, "The copies of Elemental Eruption created by its storm ability are put directly o"),
  (11020, "The copies that Finale of Promise creates are created on the stack, so they're n"),
  (11021, "The copy of the card with cipher is created in and cast from exile."),
  (11022, "The creature with ninjutsu enters the battlefield attacking the same player, pla"),
  (11023, "The delayed triggered ability will trigger whether Forger's Foundry is still on "),
  (11024, "The effect of Dire Fleet Daredevil doesn't change when you can cast the exiled c"),
  (11025, "The exiled card with cipher grants a triggered ability to the creature it's enco"),
  (11026, "The last ability of Queen Marchesa (long may she reign) checks to see if an oppo"),
  (11027, "The mana added by Forger's Foundry can be spent on anything, not just instant an"),
  (11028, "The mana value of a double-faced card in your graveyard is always the mana value"),
  (11029, "The mana value of a spell on the stack is determined by its mana cost, not any a"),
  (11030, "The mana value of a split card in the graveyard is the total mana value of both "),
  (11031, "The ninjutsu ability can be activated during the declare blockers step, combat d"),
  (11032, "The nonland card you cast via the triggered ability is cast as part of the resol"),
  (11033, "The number of Plant Warrior tokens created is equal to the number of land cards "),
  (11034, "The opponent stops exiling cards as soon as they exile any instant or sorcery ca"),
  (11035, "The phrase \"up to one\" was inadvertently omitted from Mass Mutiny's rules text. "),
  (11036, "The protection ability means the following: - Mistmeadow Skulk can't be blocked "),
  (11037, "The second mode of Heliod's Intervention causes the player to gain one amount of"),
  (11038, "The six types of mana are white, blue, black, red, green, and colorless. Snow ma"),
  (11039, "The spell that caused Arcane Bombardment's ability to trigger is normally still "),
  (11040, "The spell with cipher is encoded on the creature as part of that spell's resolut"),
  (11041, "The triggered ability of the \"partner with\" keyword still triggers in a Commande"),
  (11042, "The two creature cards may come from the same graveyard or different graveyards."),
  (11043, "Thief of Sanity's effect doesn't change when you can cast the exiled card. For e"),
  (11044, "Thieving Skydiver's ability can target an artifact you already control. You'll a"),
  (11045, "To determine the total cost of a spell, start with the mana cost or alternative "),
  (11046, "To determine the total cost of a spell, start with the mana cost or alternative "),
  (11047, "Treasures you control will keep any abilities they previously had while they're "),
  (11048, "Treat The Mimeoplasm as though it were the creature card it's copying entering t"),
  (11049, "Use Ukkima's power as it last existed on the battlefield to determine how much d"),
  (11050, "When a creature you control deals combat damage to one of your opponents, you ma"),
  (11051, "When casting an instant or sorcery card this way, ignore timing restrictions bas"),
  (11052, "When casting an instant or sorcery spell with {X} in its mana cost using the man"),
  (11053, "When the cascade ability resolves, you must exile cards. The only optional part "),
  (11054, "Whether or not you cast the copies this way, the original cards will remain in e"),
  (11055, "While a spell with X in its cost is on the stack, its mana value takes the chose"),
  (11056, "While resolving Ghostly Pilferer's first ability, you can't pay more than {2} to"),
  (11057, "You can cast Mass Mutiny even if an opponent doesn't control any creatures. You "),
  (11058, "You can choose a mode even if some or all players will be unaffected."),
  (11059, "You can choose only a creature to encode the card onto."),
  (11060, "You can still cast the exiled card if Thief of Sanity leaves the battlefield or "),
  (11061, "You can tap any untapped legendary creature you control, including one you haven"),
  (11062, "You can target and gain control of an untapped creature this way."),
  (11063, "You can't cast Curtains' Call without two creatures to target. If one becomes an"),
  (11064, "You can't choose a mode more than once."),
  (11065, "You can't choose to exile just one creature card."),
  (11066, "You cast the card from exile. Each land card exiled this way will remain exiled."),
  (11067, "You cast the cards one at a time, choosing modes, targets and so on. The last ca"),
  (11068, "You cast the cards one at a time, choosing modes, targets, and so on. The last c"),
  (11069, "You cast the copy of the card with cipher during the resolution of the triggered"),
  (11070, "You cast the desired copies as the triggered ability resolves. You don't get to "),
  (11071, "You cast the spells one at a time as Forger's Foundry's last ability is resolvin"),
  (11072, "You choose the creature as the spell resolves. The cipher ability doesn't target"),
  (11073, "You choose whether to cast the exiled card as Smirking Spelljacker's last abilit"),
  (11074, "You choose whether to cast the target instant or sorcery card as Arcane Heist re"),
  (11075, "You choose which counters to move as Aetherborn Marauder's triggered ability res"),
  (11076, "You choose which one The Mimeoplasm is copying and which one determines how many"),
  (11077, "You choose which spells (if any) to cast as Forger's Foundry's last ability reso"),
  (11078, "You discard, put counters, and draw all while Nantuko Cultivator's ability is re"),
  (11079, "You may choose not to cast the instant or sorcery card that you exiled. In that "),
  (11080, "You may choose to move zero +1/+1 counters."),
  (11081, "You may look at and cast that card (and spend mana as though it were mana of any"),
  (11082, "You may look at and play cards exiled face down with Dream-Thief's Bandana's fir"),
  (11083, "You may look at and play cards exiled face down with Gonti's last ability (and s"),
  (11084, "You may move +1/+1 counters from any number of other permanents you control, not"),
  (11085, "You may only cast a spell this way by paying the appropriate amount of life. You"),
  (11086, "You may play the card exiled with Savvy Trader's first ability even if Savvy Tra"),
  (11087, "You may spend the two mana added by the ability granted by Discreet Retreat on t"),
  (11088, "You may spend the two mana added by the last ability on the same spell you don't"),
  (11089, "You must discard exactly one land card to cast Magmatic Insight. You can't cast "),
  (11090, "You must follow all normal timing rules when casting a spell or playing a land t"),
  (11091, "You must follow the normal timing permissions and restrictions for the exiled ca"),
  (11092, "You must follow the normal timing restrictions of the exiled card."),
  (11093, "You must pay all costs to play cards exiled this way, and you must follow all no"),
  (11094, "You must still follow any timing restrictions and permissions when casting a spe"),
  (11095, "You pay all costs and follow all normal timing rules for cards played from exile"),
  (11096, "You pay all costs and follow all normal timing rules for cards played from exile"),
  (11097, "You pay all costs and follow all normal timing rules for cards played from exile"),
  (11098, "You pay all costs and follow all normal timing rules for cards played from exile"),
  (11099, "You pay all costs and follow all normal timing rules for the card played from ex"),
  (11100, "Your opponents can't look at the card they own that you manifested."),
  (11101, "Your precombat main phase is the main phase that happens immediately after your "),
  (11102, "Yuma must be on the battlefield for its last ability to trigger. If it is put in")
]).isNone

end Mtg.Engine.OtcRulingTests.Part1

namespace Mtg.Engine.OtcRulingTests.Part2

open Mtg.Engine
open Mtg.Engine.Catalog
open Mtg.Engine.Tests

private def otcMain : Game :=
  emptyHand (emptyHand (skipTo started .precombatMain 40) ⟨0⟩) ⟨1⟩

private def readyBfOtc (g : Game) : Game :=
  { g with objects := g.objects.map fun o =>
    if o.isOnBattlefield then { o with status := { o.status with summoningSick := false } } else o }

private def hasPermanentOtc (g : Game) (p : PlayerId) (nm : String) : Bool :=
  (g.permanentsOf p).any (fun o => g.name o == nm)

private def advanceToNextOwnMainOtc (g : Game) (p : PlayerId) (fuel : Nat := 140) : Game :=
  let startTurn := g.turnNumber
  let rec go (cur : Game) (n : Nat) : Game :=
    match n with
    | 0 => cur
    | k + 1 =>
      if cur.turnNumber > startTurn && cur.activePlayer == p && cur.step == .precombatMain &&
          cur.pending == .none && cur.stack.isEmpty then cur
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

private def testHexproofGiantOtc : CardDef :=
  fromOracle [
    "Hexproof Giant OTC Test",
    "{3}{G}",
    "Creature — Giant",
    "4/4",
    "Hexproof",
    "Protection from white"
  ]

private def testCounterCreatureOtc : CardDef :=
  fromOracle [
    "Clockwork Ooze OTC Test",
    "{2}{G}",
    "Creature — Ooze",
    "0/0",
    "This creature enters with two +1/+1 counters on it."
  ]

private def testXBlueSpellOtc : CardDef :=
  fromOracle [
    "Blue X Draw OTC Test",
    "{X}{U}",
    "Sorcery",
    "Draw X cards."
  ]

private def testXRedBurnOtc : CardDef :=
  fromOracle [
    "Blaze OTC Test",
    "{X}{R}",
    "Sorcery",
    "Blaze OTC Test deals X damage to any target."
  ]

private def testLifelinkCreatureOtc : CardDef :=
  fromOracle [
    "Lifelink Scout OTC Test",
    "{1}{W}",
    "Creature — Soldier",
    "2/2",
    "Lifelink"
  ]

private def testPridemateOtc : CardDef :=
  fromOracle [
    "Pridemate OTC Test",
    "{1}{W}",
    "Creature — Cat Soldier",
    "2/2",
    "Whenever you gain life, put a +1/+1 counter on this creature."
  ]

private def testCombatDrawOtc : CardDef :=
  fromOracle [
    "Saboteur OTC Test",
    "{1}{U}",
    "Creature — Rogue",
    "2/2",
    "Whenever this creature deals combat damage to a player, draw a card."
  ]

private def testEquipOtc : CardDef :=
  fromOracle [
    "Short Sword OTC Test",
    "{1}",
    "Artifact — Equipment",
    "Equipped creature gets +1/+1.",
    "Equip {1}"
  ]

private def testSorceryDrawOtc : CardDef :=
  fromOracle [
    "Divination OTC Test",
    "{2}{U}",
    "Sorcery",
    "Draw two cards."
  ]

private def testSimpleDesertOtc : CardDef :=
  fromOracle [
    "Red Desert OTC Test",
    "Land — Desert",
    "{T}: Add {R}."
  ]

private def testCommanderOtc : CardDef :=
  fromOracle [
    "Captain OTC Test",
    "{2}{W}",
    "Legendary Creature — Human Soldier",
    "2/2"
  ]

private def testDestroyArtifactOtc : CardDef :=
  fromOracle [
    "Shatter OTC Test",
    "{1}{R}",
    "Instant",
    "Destroy target artifact."
  ]

/-! ### 1. Cipher (CR 702.99a: 10931, 10938, 10943, 10959, 11021, 11025, 11040, 11069, 11072, 11074) — Arcane Heist -/

#guard
  -- Cast Arcane Heist targeting Shock in opponent's GY, cast Shock free (exiled on resolve),
  -- encode Arcane Heist onto Grizzly Bears (non-targeting), attack unblocked -> combat damage
  -- triggers Cipher -> cast copy of Arcane Heist targeting Lightning Bolt in opponent's GY ->
  -- copy resolves and ceases to exist (does NOT re-encode), original stays encoded on Bear!
  let g0 := readyBfOtc (addPermanent otcMain grizzlyBears ⟨0⟩ ⟨0⟩)
  let g0 := addToGraveyard (addToGraveyard g0 shock ⟨1⟩) lightningBolt ⟨1⟩
  let g0 := withBlueMana (addToHand (g0.addMana ⟨0⟩ .colorless 2) arcaneHeist ⟨0⟩) ⟨0⟩ 2
  let heist := handCardNamed g0 ⟨0⟩ "Arcane Heist"
  let gyShock := namedGraveyardCard g0 ⟨1⟩ "Shock"
  let gyBolt := namedGraveyardCard g0 ⟨1⟩ "Lightning Bolt"
  let bear := namedPermanent g0 "Grizzly Bears"
  let p1Life0 := (g0.player ⟨1⟩).life
  let g1 := passBoth (mustApply (mustApply (mustApply g0 ⟨0⟩ (.cast heist.id)) ⟨0⟩ (.target (.card gyShock.id))) ⟨0⟩ .pay)
  -- Step 1: accept casting Shock from opponent's GY and target P1
  let g2 := mustApply (mustApply g1 ⟨0⟩ (.cast gyShock.id)) ⟨0⟩ (.target (.player ⟨1⟩))
  -- Step 2: Cipher prompt before Shock resolves -> encode Arcane Heist on Bear!
  let cipherPromptOk := match g2.pending with
    | .resolutionChoice ⟨0⟩ (.chooseObjects spec) =>
      match spec.action with | .cipherEncode .. => true | _ => false
    | _ => false
  let g3 := Idle.settle (mustApply g2 ⟨0⟩ (.choosePermanents #[bear.id])) 40
  let heistExiledEncoded := g3.objects.any fun o =>
    o.zone == .exile && g3.name o == "Arcane Heist" && o.encodedOn? == some bear.id
  let shockExiled := g3.objects.any fun o => o.zone == .exile && g3.name o == "Shock"
  let lifeAfterShock := (g3.player ⟨1⟩).life == p1Life0 - 2
  -- Attack unblocked with Bear -> combat damage triggers Cipher!
  let gAtk := mustApply (skipToPending g3 .declareAttackers 40) ⟨0⟩ (.declareAttackers #[bear.id] (defender := some ⟨1⟩))
  let gBlk := mustApply (skipToPending gAtk .declareBlockers 20) ⟨1⟩ (.declareBlockers #[])
  -- Resolve combat damage & Cipher trigger -> casts copy of Arcane Heist from exile
  let gTrig := passBoth (passBoth gBlk)
  -- Accept casting copy of Arcane Heist, target gyBolt, then accept casting gyBolt targeting P1
  let gCopy1 :=
    match gTrig.pending with
    | .resolutionChoice ⟨0⟩ (.castDuringResolution spec) =>
      match spec.eligible[0]? with
      | some cid => mustApply gTrig ⟨0⟩ (.cast cid)
      | none => gTrig
    | .resolutionChoice ⟨0⟩ (.chooseObjects spec) =>
      let copyIds := spec.candidates
      mustApply gTrig ⟨0⟩ (.choosePermanents copyIds)
    | .resolutionChoice ⟨0⟩ (.chooseBool ..) =>
      mustApply gTrig ⟨0⟩ .accept
    | _ => gTrig
  let gCopy2 := mustApply gCopy1 ⟨0⟩ (.target (.card gyBolt.id))
  let gCopy3 := passBoth gCopy2
  let gCopy4 :=
    match gCopy3.pending with
    | .resolutionChoice ⟨0⟩ (.castDuringResolution ..) =>
      mustApply gCopy3 ⟨0⟩ (.cast gyBolt.id)
    | .resolutionChoice ⟨0⟩ (.chooseObjects _) =>
      mustApply gCopy3 ⟨0⟩ (.choosePermanents #[gyBolt.id])
    | _ => gCopy3
  let gCopy5 := mustApply gCopy4 ⟨0⟩ (.target (.player ⟨1⟩))
  -- Copy of Arcane Heist must NOT prompt to encode (CR 702.99a / 10943)
  let noCopyEncodePrompt := match gCopy5.pending with
    | .resolutionChoice _ (.chooseObjects spec) =>
      match spec.action with | .cipherEncode .. => false | _ => true
    | _ => true
  let gDone := Idle.settle gCopy5 40
  let boltExiled := gDone.objects.any fun o => o.zone == .exile && gDone.name o == "Lightning Bolt"
  let totalDmgOk := (gDone.player ⟨1⟩).life == p1Life0 - 7
  let stillEncoded := gDone.objects.any fun o =>
    o.zone == .exile && gDone.name o == "Arcane Heist" && o.encodedOn? == some bear.id
  cipherPromptOk && heistExiledEncoded && shockExiled && lifeAfterShock &&
    noCopyEncodePrompt && boltExiled && totalDmgOk && stillEncoded

#guard
  -- 11025 & 11040: Declining cipher puts Arcane Heist into owner's graveyard; and if a creature
  -- with an encoded card loses all abilities in Layer 6, combat damage does NOT trigger Cipher
  -- while the card remains encoded in exile!
  let g0 := readyBfOtc (addPermanent otcMain grizzlyBears ⟨0⟩ ⟨0⟩)
  let g0 := addToGraveyard g0 shock ⟨1⟩
  let g0 := withBlueMana (addToHand (g0.addMana ⟨0⟩ .colorless 2) arcaneHeist ⟨0⟩) ⟨0⟩ 2
  let heist := handCardNamed g0 ⟨0⟩ "Arcane Heist"
  let gyShock := namedGraveyardCard g0 ⟨1⟩ "Shock"
  let bear := namedPermanent g0 "Grizzly Bears"
  let g1 := passBoth (mustApply (mustApply (mustApply g0 ⟨0⟩ (.cast heist.id)) ⟨0⟩ (.target (.card gyShock.id))) ⟨0⟩ .pay)
  -- Decline casting Shock, then decline cipher encode -> Arcane Heist goes to P0's graveyard
  let gDecl1 := mustApply g1 ⟨0⟩ .decline
  let gDeclDone := Idle.settle (mustApply gDecl1 ⟨0⟩ .decline) 40
  let declinedToGy := gDeclDone.objects.any fun o =>
    o.zone == .graveyard ⟨0⟩ && gDeclDone.name o == "Arcane Heist"
  -- Now encode Arcane Heist on Bear, then apply Layer 6 removeAllAbilities to Bear!
  let gEnc := Idle.settle (mustApply gDecl1 ⟨0⟩ (.choosePermanents #[bear.id])) 40
  let gNoAb := gEnc.createEffect (.layered (.objects #[bear.id]) (.abilities {} .all) .indefinite)
  let gAtk := mustApply (skipToPending gNoAb .declareAttackers 40) ⟨0⟩ (.declareAttackers #[bear.id] (defender := some ⟨1⟩))
  let gBlk := mustApply (skipToPending gAtk .declareBlockers 20) ⟨1⟩ (.declareBlockers #[])
  let gPost := skipTo gBlk .postcombatMain 40
  let noCipherTrigger := (gPost.player ⟨1⟩).graveyard.any (fun oid => (gPost.findObject? oid).any (fun o => gPost.name o == "Shock"))
  let remainsEncoded := gPost.objects.any fun o =>
    o.zone == .exile && gPost.name o == "Arcane Heist" && o.encodedOn? == some bear.id
  declinedToGy && noCipherTrigger && remainsEncoded

/-! ### 2. Will of the council (CR 701.38: 10881, 10893, 10986, 10996, 11003) — Council's Judgment -/

#guard
  -- 10996 & tie exile: P1 controls Hexproof+Pro-White Giant and Grizzly Bears.
  -- P0 votes for Giant, P1 votes for Bears -> 1-1 tie exiles BOTH simultaneously (no targeting)!
  let g0 := addPermanent (addPermanent otcMain testHexproofGiantOtc ⟨1⟩ ⟨1⟩) grizzlyBears ⟨1⟩ ⟨1⟩
  let g0 := withWhiteMana (addToHand (g0.addMana ⟨0⟩ .colorless 1) councilsJudgment ⟨0⟩) ⟨0⟩ 2
  let cj := handCardNamed g0 ⟨0⟩ "Council's Judgment"
  let giant := namedPermanent g0 "Hexproof Giant OTC Test"
  let bear := namedPermanent g0 "Grizzly Bears"
  let g1 := passBoth (mustApply (mustApply g0 ⟨0⟩ (.cast cj.id)) ⟨0⟩ .pay)
  -- P0 votes for Giant (bypasses hexproof & protection from white)
  let g2 := mustApply g1 ⟨0⟩ (.choosePermanents #[giant.id])
  -- P1 votes for Bear -> tie -> both exiled!
  let gTie := Idle.settle (mustApply g2 ⟨1⟩ (.choosePermanents #[bear.id])) 40
  let tieBothExiled := !hasPermanentOtc gTie ⟨1⟩ "Hexproof Giant OTC Test" &&
    !hasPermanentOtc gTie ⟨1⟩ "Grizzly Bears" &&
    gTie.objects.any (fun o => o.zone == .exile && gTie.name o == "Hexproof Giant OTC Test") &&
    gTie.objects.any (fun o => o.zone == .exile && gTie.name o == "Grizzly Bears")
  -- Unanimous vote: P1 also votes for Giant -> only Giant is exiled, Bear survives!
  let gUnan := Idle.settle (mustApply g2 ⟨1⟩ (.choosePermanents #[giant.id])) 40
  let unanOk := !hasPermanentOtc gUnan ⟨1⟩ "Hexproof Giant OTC Test" &&
    hasPermanentOtc gUnan ⟨1⟩ "Grizzly Bears"
  -- 10986: When opponent controls no nonland permanents, Council's Judgment resolves cleanly exiling nothing
  let gEmpty := withWhiteMana (addToHand (otcMain.addMana ⟨0⟩ .colorless 1) councilsJudgment ⟨0⟩) ⟨0⟩ 2
  let cjE := handCardNamed gEmpty ⟨0⟩ "Council's Judgment"
  let gEmptyDone := Idle.settle (mustApply (mustApply gEmpty ⟨0⟩ (.cast cjE.id)) ⟨0⟩ .pay) 40
  let emptyOk := gEmptyDone.pending == .none && gEmptyDone.stack.isEmpty
  tieBothExiled && unanOk && emptyOk

/-! ### 3. The Mimeoplasm (11013, 11042, 11048, 11065, 11076) -/

#guard
  -- 11042 & 11076: Exile Hill Giant (3/3, P0 GY) as copy target and Craw Wurm (6/4, P1 GY)
  -- for +1/+1 counters -> enters as Hill Giant with 6 +1/+1 counters (9/9)!
  let g0 := addToGraveyard (addToGraveyard otcMain hillGiant ⟨0⟩) crawWurm ⟨1⟩
  let g0 := withBlackMana (withGreenMana (withBlueMana (addToHand (g0.addMana ⟨0⟩ .colorless 2) theMimeoplasm ⟨0⟩) ⟨0⟩ 1) ⟨0⟩ 1) ⟨0⟩ 1
  let mimeo := handCardNamed g0 ⟨0⟩ "The Mimeoplasm"
  let gyGiant := namedGraveyardCard g0 ⟨0⟩ "Hill Giant"
  let gyWurm := namedGraveyardCard g0 ⟨1⟩ "Craw Wurm"
  let g1 := passBoth (mustApply (mustApply g0 ⟨0⟩ (.cast mimeo.id)) ⟨0⟩ .pay)
  let gDone := Idle.settle (mustApply g1 ⟨0⟩ (.choosePermanents #[gyGiant.id, gyWurm.id])) 40
  let copyOk := match (gDone.permanentsOf ⟨0⟩).find? (fun o => gDone.name o == "Hill Giant") with
    | some o =>
      o.status.counterCount .plusOnePlusOne == 6 &&
        gDone.power o == 9 && gDone.toughness o == 9
    | none => false
  let bothExiled := gDone.objects.any (fun o => o.zone == .exile && gDone.name o == "Hill Giant") &&
    gDone.objects.any (fun o => o.zone == .exile && gDone.name o == "Craw Wurm")
  copyOk && bothExiled

#guard
  -- 11013 & 11048 & 11065: Copying a creature that enters with 2 +1/+1 counters plus Craw Wurm (power 6)
  -- gives 2 + 6 = 8 +1/+1 counters! And with only 1 creature card in graveyards, Mimeoplasm cannot exile
  -- just one card (11065), so it enters as 0/0 and dies to SBA!
  let g0 := addToGraveyard (addToGraveyard otcMain testCounterCreatureOtc ⟨0⟩) crawWurm ⟨1⟩
  let g0 := withBlackMana (withGreenMana (withBlueMana (addToHand (g0.addMana ⟨0⟩ .colorless 2) theMimeoplasm ⟨0⟩) ⟨0⟩ 1) ⟨0⟩ 1) ⟨0⟩ 1
  let mimeo := handCardNamed g0 ⟨0⟩ "The Mimeoplasm"
  let gyOoze := namedGraveyardCard g0 ⟨0⟩ "Clockwork Ooze OTC Test"
  let gyWurm := namedGraveyardCard g0 ⟨1⟩ "Craw Wurm"
  let g1 := passBoth (mustApply (mustApply g0 ⟨0⟩ (.cast mimeo.id)) ⟨0⟩ .pay)
  let gDone := Idle.settle (mustApply g1 ⟨0⟩ (.choosePermanents #[gyOoze.id, gyWurm.id])) 40
  let stackedOk := match (gDone.permanentsOf ⟨0⟩).find? (fun o => gDone.name o == "Clockwork Ooze OTC Test") with
    | some o => o.status.counterCount .plusOnePlusOne == 8 && gDone.power o == 8
    | none => false
  -- Only 1 creature in graveyards -> no replacement offered, enters as 0/0 and dies
  let gOne := addToGraveyard otcMain hillGiant ⟨0⟩
  let gOne := withBlackMana (withGreenMana (withBlueMana (addToHand (gOne.addMana ⟨0⟩ .colorless 2) theMimeoplasm ⟨0⟩) ⟨0⟩ 1) ⟨0⟩ 1) ⟨0⟩ 1
  let mimeo1 := handCardNamed gOne ⟨0⟩ "The Mimeoplasm"
  let gOneDone := Idle.settle (mustApply (mustApply gOne ⟨0⟩ (.cast mimeo1.id)) ⟨0⟩ .pay) 40
  let oneRefused := !hasPermanentOtc gOneDone ⟨0⟩ "The Mimeoplasm" &&
    gOneDone.objects.any (fun o => o.zone == .graveyard ⟨0⟩ && gOneDone.name o == "Hill Giant")
  stackedOk && oneRefused

/-! ### 4. Baleful Mastery (10925, 10961, 10964, 11029) -/

#guard
  -- Normal cost {3}{B}: exiles creature, opponent does NOT draw.
  -- Alternative cost {1}{B}: MV stays 4 on stack (11029), exiles creature, opponent draws 1!
  let g0 := addPermanent otcMain grizzlyBears ⟨1⟩ ⟨1⟩
  let g0 := withBlackMana (addToHand (g0.addMana ⟨0⟩ .colorless 3) balefulMastery ⟨0⟩) ⟨0⟩ 1
  let bm := handCardNamed g0 ⟨0⟩ "Baleful Mastery"
  let bear := namedPermanent g0 "Grizzly Bears"
  let p1Hand0 := (g0.player ⟨1⟩).hand.size
  let gProp := mustApply g0 ⟨0⟩ (.cast bm.id)
  let offered := gProp.pending == .chooseAlternativeCast ⟨0⟩ .costSpec
  -- Branch A: decline alt cost (pay {3}{B})
  let gNorm := Idle.settle (mustApply (mustApply (mustApply gProp ⟨0⟩ (.announceAlternativeCast false)) ⟨0⟩ (.target (.permanent bear.id))) ⟨0⟩ .pay) 40
  let normOk := !hasPermanentOtc gNorm ⟨1⟩ "Grizzly Bears" && (gNorm.player ⟨1⟩).hand.size == p1Hand0
  -- Branch B: pay alt cost {1}{B} -> stack MV is 4, opponent draws 1!
  let gAltPaid := mustApply (mustApply (mustApply gProp ⟨0⟩ (.announceAlternativeCast true)) ⟨0⟩ (.target (.permanent bear.id))) ⟨0⟩ .pay
  let mvIs4 := match gAltPaid.stack[0]?.bind (fun se => gAltPaid.findObject? se.objectId) with
    | some so => gAltPaid.objectManaValue so == 4 && GameEvent.wasSelfAltCostPaid gAltPaid.events so.id
    | none => false
  let gAltDone := Idle.settle gAltPaid 40
  let altOk := !hasPermanentOtc gAltDone ⟨1⟩ "Grizzly Bears" && (gAltDone.player ⟨1⟩).hand.size == p1Hand0 + 1
  offered && normOk && mvIs4 && altOk

/-! ### 5. Forger's Foundry (11023, 11027, 11052, 11071, 11077) -/

#guard
  -- 11023 & 11052 & 11071: Tap Foundry for {U}, spend it on Opt (MV 1 ≤ 3) -> accept exile ->
  -- Opt is exiled linked to Foundry -> activate {3}{U}{U}, {T} to cast Opt free!
  -- Also: X spell with X = 3 (stack MV = 4 > 3) does NOT trigger exile rider (11052)!
  -- Also: Destroying Foundry while Opt is on stack still exiles Opt as it resolves (11023)!
  let g0 := readyBfOtc (addPermanent otcMain forgersFoundry ⟨0⟩ ⟨0⟩)
  let g0 := addToHand g0 opt ⟨0⟩
  let foundry := namedPermanent g0 "Forger's Foundry"
  let optCard := handCardNamed g0 ⟨0⟩ "Opt"
  let g1 := mustApply g0 ⟨0⟩ (.activate foundry.id 0)
  let g2 := mustApply (mustApply g1 ⟨0⟩ (.cast optCard.id)) ⟨0⟩ .pay
  -- Delayed trigger resolves -> accept exiling Opt on resolve!
  let g3 := passBoth g2
  let g4 := match g3.pending with
    | .resolutionChoice ⟨0⟩ (.chooseBool ..) => mustApply g3 ⟨0⟩ .accept
    | _ => g3
  -- Resolve Opt (scry 1 + draw 1 -> exiled linked to Foundry!)
  let g5 := passBoth g4
  let g6 := match g5.pending with
    | .scry .. => keepScry g5
    | _ => g5
  let gAfterOpt := Idle.settle g6 40
  let exiledLinked := gAfterOpt.objects.any fun o =>
    o.zone == .exile && gAfterOpt.name o == "Opt" && o.exiledBy == some foundry.id
  -- Next turn: untap Foundry, pay {3}{U}{U}, {T} -> cast exiled Opt without paying its mana cost!
  let gNext := withBlueMana (advanceToNextOwnMainOtc gAfterOpt ⟨0⟩) ⟨0⟩ 5
  let fNext := namedPermanent gNext "Forger's Foundry"
  let exOpt := (gNext.objects.find? (fun o => o.zone == .exile && gNext.name o == "Opt")).get!
  let handBeforeFree := (gNext.player ⟨0⟩).hand.size
  let gAct := passBoth (mustApply (mustApply gNext ⟨0⟩ (.activate fNext.id 1)) ⟨0⟩ .pay)
  let gCastFree := match gAct.pending with
    | .resolutionChoice ⟨0⟩ (.chooseObjects _) => mustApply gAct ⟨0⟩ (.choosePermanents #[exOpt.id])
    | _ => gAct
  let gCastFree2 := passBoth gCastFree
  let gCastFree3 := match gCastFree2.pending with
    | .scry .. => keepScry gCastFree2
    | _ => gCastFree2
  let gFreeDone := Idle.settle gCastFree3 40
  let freeCastWorked := (gFreeDone.player ⟨0⟩).hand.size == handBeforeFree + 1
  -- 11052: X = 3 on {X}{U} spell (stack MV = 4 > 3) does NOT trigger exile rider!
  let gX0 := readyBfOtc (addPermanent otcMain forgersFoundry ⟨0⟩ ⟨0⟩)
  let gX0 := addToHand (gX0.addMana ⟨0⟩ .colorless 3) testXBlueSpellOtc ⟨0⟩
  let fX := namedPermanent gX0 "Forger's Foundry"
  let xSp := handCardNamed gX0 ⟨0⟩ "Blue X Draw OTC Test"
  let gX1 := mustApply gX0 ⟨0⟩ (.activate fX.id 0)
  let gX2 := Idle.settle (mustApply (mustApply (mustApply gX1 ⟨0⟩ (.cast xSp.id)) ⟨0⟩ (.chooseX 3)) ⟨0⟩ .pay) 40
  let xWentToGy := gX2.objects.any fun o =>
    o.zone == .graveyard ⟨0⟩ && gX2.name o == "Blue X Draw OTC Test"
  -- 11023: Foundry leaves battlefield while Opt is on stack -> Opt is STILL exiled on resolve!
  let gL0 := readyBfOtc (addPermanent otcMain forgersFoundry ⟨0⟩ ⟨0⟩)
  let gL0 := withRedMana (addToHand (addToHand (gL0.addMana ⟨0⟩ .colorless 1) opt ⟨0⟩) testDestroyArtifactOtc ⟨0⟩) ⟨0⟩ 1
  let fL := namedPermanent gL0 "Forger's Foundry"
  let optL := handCardNamed gL0 ⟨0⟩ "Opt"
  let shatL := handCardNamed gL0 ⟨0⟩ "Shatter OTC Test"
  let gL1 := mustApply gL0 ⟨0⟩ (.activate fL.id 0)
  let gL2 := mustApply (mustApply gL1 ⟨0⟩ (.cast optL.id)) ⟨0⟩ .pay
  let gL3 := passBoth gL2
  let gL4 := match gL3.pending with
    | .resolutionChoice ⟨0⟩ (.chooseBool ..) => mustApply gL3 ⟨0⟩ .accept
    | _ => gL3
  let gL5 := passBoth (mustApply (mustApply (mustApply gL4 ⟨0⟩ (.cast shatL.id)) ⟨0⟩ (.target (.permanent fL.id))) ⟨0⟩ .pay)
  let gL6 := passBoth gL5
  let gL7 := match gL6.pending with
    | .scry .. => keepScry gL6
    | _ => gL6
  let gLDone := Idle.settle gL7 40
  let exiledAfterLeave := !hasPermanentOtc gLDone ⟨0⟩ "Forger's Foundry" &&
    gLDone.objects.any (fun o => o.zone == .exile && gLDone.name o == "Opt")
  exiledLinked && freeCastWorked && xWentToGy && exiledAfterLeave

/-! ### 6. Marshland Bloodcaster (10896, 10940, 10957, 10990) -/

#guard
  -- Activate {1}{B}, {T} -> next spell (Hill Giant, MV 4) can be cast by paying 4 life!
  -- And if declined on Shock (paying {R} instead), the permission is consumed (10896)!
  let g0 := readyBfOtc (addPermanent otcMain marshlandBloodcaster ⟨0⟩ ⟨0⟩)
  let g0 := withBlackMana (addToHand (addToHand (g0.addMana ⟨0⟩ .colorless 1) hillGiant ⟨0⟩) shock ⟨0⟩) ⟨0⟩ 1
  let mb := namedPermanent g0 "Marshland Bloodcaster"
  let giant := handCardNamed g0 ⟨0⟩ "Hill Giant"
  let shk := handCardNamed g0 ⟨0⟩ "Shock"
  let g1 := Idle.settle (mustApply (mustApply g0 ⟨0⟩ (.activate mb.id 0)) ⟨0⟩ .pay) 40
  let life0 := (g1.player ⟨0⟩).life
  -- Branch A: cast Hill Giant paying 4 life instead of {3}{R}
  let gPayLife := Idle.settle (mustApply (mustApply (mustApply g1 ⟨0⟩ (.cast giant.id)) ⟨0⟩ (.announceAlternativeCast true)) ⟨0⟩ .pay) 40
  let paidLifeOk := hasPermanentOtc gPayLife ⟨0⟩ "Hill Giant" && (gPayLife.player ⟨0⟩).life == life0 - 4
  -- Branch B: cast Shock declining life payment (paying {R}), then Hill Giant gets NO life-payment option!
  let g1r := withRedMana g1 ⟨0⟩ 1
  let gDecl := Idle.settle (mustApply (mustApply (mustApply (mustApply g1r ⟨0⟩ (.cast shk.id)) ⟨0⟩ (.announceAlternativeCast false)) ⟨0⟩ (.target (.player ⟨1⟩))) ⟨0⟩ .pay) 40
  let consumedOk := match gDecl.apply ⟨0⟩ (.cast giant.id) with
    | .ok gTry => gTry.pending != .chooseAlternativeCast ⟨0⟩ .costSpec
    | .error _ => true
  paidLifeOk && consumedOk

/-! ### 7. Bloodthirsty Adversary (10874, 10888, 11054) -/

#guard
  -- Pay {2}{R} twice on ETB -> reflexive trigger puts 2 +1/+1 counters on Adversary,
  -- exiles Shock & Lightning Bolt from GY, creates copies and casts them dealing 5 total damage!
  let g0 := addToGraveyard (addToGraveyard otcMain shock ⟨0⟩) lightningBolt ⟨0⟩
  let g0 := withRedMana (addToHand (g0.addMana ⟨0⟩ .colorless 5) bloodthirstyAdversary ⟨0⟩) ⟨0⟩ 3
  let adv := handCardNamed g0 ⟨0⟩ "Bloodthirsty Adversary"
  let gyShock := namedGraveyardCard g0 ⟨0⟩ "Shock"
  let gyBolt := namedGraveyardCard g0 ⟨0⟩ "Lightning Bolt"
  let p1Life0 := (g0.player ⟨1⟩).life
  let g1 := passBoth (mustApply (mustApply g0 ⟨0⟩ (.cast adv.id)) ⟨0⟩ .pay)
  -- ETB trigger resolves: pay {2}{R} twice via .chooseMode 2!
  let g2 := passBoth g1
  let g4 := mustApply g2 ⟨0⟩ (.chooseMode 2)
  -- Reflexive trigger asks for targets (up to 2 instant/sorcery cards with MV ≤ 3 in GY)
  let g5 := passBoth (mustApply g4 ⟨0⟩ (.targets #[.card gyShock.id, .card gyBolt.id]))
  -- Copies are offered to cast one at a time -> target P1 for each!
  let rec castCopiesOtc (cur : Game) (fuel : Nat) : Game :=
    match fuel with
    | 0 => cur
    | k + 1 =>
      match cur.pending with
      | .resolutionChoice ⟨0⟩ (.castDuringResolution spec) =>
        match spec.eligible[0]? with
        | some cid => castCopiesOtc (mustApply cur ⟨0⟩ (.cast cid)) k
        | none => castCopiesOtc (mustApply cur ⟨0⟩ .decline) k
      | .resolutionChoice ⟨0⟩ (.chooseObjects spec) =>
        match spec.candidates[0]? with
        | some cid => castCopiesOtc (mustApply cur ⟨0⟩ (.choosePermanents #[cid])) k
        | none => castCopiesOtc (mustApply cur ⟨0⟩ .decline) k
      | .chooseTargets ⟨0⟩ =>
        castCopiesOtc (mustApply cur ⟨0⟩ (.target (.player ⟨1⟩))) k
      | .none =>
        if cur.stack.isEmpty then cur else castCopiesOtc (passBoth cur) k
      | _ => Idle.settle cur 20
  let gDone := castCopiesOtc g5 30
  let advPerm := namedPermanent gDone "Bloodthirsty Adversary"
  let countersOk := advPerm.status.counterCount .plusOnePlusOne == 2 && gDone.power advPerm == 4
  let originalsExiled := gDone.objects.any (fun o => o.zone == .exile && gDone.name o == "Shock") &&
    gDone.objects.any (fun o => o.zone == .exile && gDone.name o == "Lightning Bolt")
  let dmgOk := (gDone.player ⟨1⟩).life == p1Life0 - 5
  countersOk && originalsExiled && dmgOk

/-! ### 8. Felix Five-Boots (10899, 10900) -/

#guard
  -- 10899: Felix Five-Boots doubles combat-damage-to-player triggers (Saboteur draws 2 cards),
  -- but does NOT double lifelink -> "Whenever you gain life" (Pridemate gets only 1 counter)!
  let g0 := readyBfOtc (addPermanent (addPermanent (addPermanent (addPermanent otcMain felixFiveBoots ⟨0⟩ ⟨0⟩) testCombatDrawOtc ⟨0⟩ ⟨0⟩) testLifelinkCreatureOtc ⟨0⟩ ⟨0⟩) testPridemateOtc ⟨0⟩ ⟨0⟩)
  let sab := namedPermanent g0 "Saboteur OTC Test"
  let ll := namedPermanent g0 "Lifelink Scout OTC Test"
  let hand0 := (g0.player ⟨0⟩).hand.size
  let gAtk := mustApply (skipToPending g0 .declareAttackers 40) ⟨0⟩ (.declareAttackers #[sab.id, ll.id] (defender := some ⟨1⟩))
  let gBlk := mustApply (skipToPending gAtk .declareBlockers 20) ⟨1⟩ (.declareBlockers #[])
  let gPost := skipTo gBlk .postcombatMain 40
  let pride := namedPermanent gPost "Pridemate OTC Test"
  (gPost.player ⟨0⟩).hand.size == hand0 + 2 &&
    pride.status.counterCount .plusOnePlusOne == 1

/-! ### 9. Dune Chanter & Yuma, Proud Protector (11102) -/

#guard
  -- Dune Chanter makes land cards you own off-battlefield Deserts; milling Forest into GY
  -- triggers Yuma to create a 4/2 green Plant Warrior token with reach!
  let g0 := readyBfOtc (addPermanent (addPermanent otcMain duneChanter ⟨0⟩ ⟨0⟩) yumaProudProtector ⟨0⟩ ⟨0⟩)
  let g0 := addToLibraryTop (addToLibraryTop g0 forest ⟨0⟩) mountain ⟨0⟩
  let dc := namedPermanent g0 "Dune Chanter"
  let life0 := (g0.player ⟨0⟩).life
  let gDone := Idle.settle (mustApply g0 ⟨0⟩ (.activate dc.id 0)) 60
  let plants := (gDone.permanentsOf ⟨0⟩).filter (fun o => o.printed.isToken && gDone.hasSubtype o .plant && gDone.power o == 4 && gDone.toughness o == 2)
  plants.size == 2 && (gDone.player ⟨0⟩).life == life0 + 2

#guard
  -- Dune Chanter Layer 4 control-vs-ownership check:
  -- Battlefield lands follow controller ("Lands you control"), while off-battlefield land cards
  -- follow owner ("land cards you own that aren't on the battlefield").
  let g0 := addPermanent otcMain duneChanter ⟨0⟩ ⟨0⟩
  let (g0, p0OwnP0Ctrl) := g0.allocObject forest ⟨0⟩ .battlefield (some ⟨0⟩)
  let (g0, p1OwnP0Ctrl) := g0.allocObject forest ⟨1⟩ .battlefield (some ⟨0⟩)
  let (g0, p0OwnP1Ctrl) := g0.allocObject forest ⟨0⟩ .battlefield (some ⟨1⟩)
  let (g0, p1OwnP1Ctrl) := g0.allocObject forest ⟨1⟩ .battlefield (some ⟨1⟩)
  let (g0, p0GyForest) := g0.allocObject forest ⟨0⟩ (.graveyard ⟨0⟩) none
  let (g0, p0HandForest) := g0.allocObject forest ⟨0⟩ (.hand ⟨0⟩) none
  let (g0, p0ExForest) := g0.allocObject forest ⟨0⟩ .exile none
  let (g0, p1GyForest) := g0.allocObject forest ⟨1⟩ (.graveyard ⟨1⟩) none
  let (g0, p1ExForest) := g0.allocObject forest ⟨1⟩ .exile none
  let bfCheck :=
    g0.hasSubtype (g0.object! p0OwnP0Ctrl.id) .desert &&
    g0.hasSubtype (g0.object! p1OwnP0Ctrl.id) .desert &&
    !g0.hasSubtype (g0.object! p0OwnP1Ctrl.id) .desert &&
    !g0.hasSubtype (g0.object! p1OwnP1Ctrl.id) .desert
  let offBfCheck :=
    g0.hasSubtype (g0.object! p0GyForest.id) .desert &&
    g0.hasSubtype (g0.object! p0HandForest.id) .desert &&
    g0.hasSubtype (g0.object! p0ExForest.id) .desert &&
    !g0.hasSubtype (g0.object! p1GyForest.id) .desert &&
    !g0.hasSubtype (g0.object! p1ExForest.id) .desert
  -- If Dune Chanter is owned by P0 but controlled by P1, P1's controlled battlefield lands and
  -- P1's owned off-battlefield land cards become Deserts (not P0's).
  let g1 := addPermanent otcMain duneChanter ⟨0⟩ ⟨1⟩
  let (g1, p0Land) := g1.allocObject forest ⟨0⟩ .battlefield (some ⟨0⟩)
  let (g1, stolenLand) := g1.allocObject forest ⟨0⟩ .battlefield (some ⟨1⟩)
  let (g1, p0Gy) := g1.allocObject forest ⟨0⟩ (.graveyard ⟨0⟩) none
  let (g1, p1Gy) := g1.allocObject forest ⟨1⟩ (.graveyard ⟨1⟩) none
  let ctrlChangeCheck :=
    !g1.hasSubtype (g1.object! p0Land.id) .desert &&
    g1.hasSubtype (g1.object! stolenLand.id) .desert &&
    !g1.hasSubtype (g1.object! p0Gy.id) .desert &&
    g1.hasSubtype (g1.object! p1Gy.id) .desert
  bfCheck && offBfCheck && ctrlChangeCheck

#guard
  -- Dune Chanter + land cards with NO printed subtypes (Darkslick Shores, Krosan Verge):
  -- 1) `hasSubtype .desert` must agree with `subtypes` off the battlefield (graveyard, library,
  --    hand, exile) and on the battlefield (respecting control vs. ownership).
  -- 2) Milling Darkslick Shores + Krosan Verge triggers Yuma to create 2 Plant Warrior tokens.
  -- 3) Sand Scout's Desert library search includes Darkslick Shores and puts it onto the battlefield tapped.
  let g0 := readyBfOtc (addPermanent (addPermanent otcMain duneChanter ⟨0⟩ ⟨0⟩) yumaProudProtector ⟨0⟩ ⟨0⟩)
  let (g0, dsGy0) := g0.allocObject darkslickShores ⟨0⟩ (.graveyard ⟨0⟩) none
  let (g0, dsLib0) := g0.allocObject darkslickShores ⟨0⟩ (.library ⟨0⟩) none
  let (g0, kvLib0) := g0.allocObject krosanVerge ⟨0⟩ (.library ⟨0⟩) none
  let (g0, dsOppGy) := g0.allocObject darkslickShores ⟨1⟩ (.graveyard ⟨1⟩) none
  let (g0, dsOppBfCtrl0) := g0.allocObject darkslickShores ⟨1⟩ .battlefield (some ⟨0⟩)
  let (g0, dsOwnBfCtrl1) := g0.allocObject darkslickShores ⟨0⟩ .battlefield (some ⟨1⟩)
  let subtypeQueryOk :=
    g0.hasSubtype (g0.object! dsGy0.id) .desert &&
    g0.hasSubtype (g0.object! dsLib0.id) .desert &&
    g0.hasSubtype (g0.object! kvLib0.id) .desert &&
    !g0.hasSubtype (g0.object! dsOppGy.id) .desert &&
    g0.hasSubtype (g0.object! dsOppBfCtrl0.id) .desert &&
    !g0.hasSubtype (g0.object! dsOwnBfCtrl1.id) .desert
  -- Yuma mill test with subtype-less lands (Darkslick Shores + Krosan Verge on top of library):
  let gMill0 := readyBfOtc (addPermanent (addPermanent otcMain duneChanter ⟨0⟩ ⟨0⟩) yumaProudProtector ⟨0⟩ ⟨0⟩)
  let gMill0 := addToLibraryTop (addToLibraryTop gMill0 darkslickShores ⟨0⟩) krosanVerge ⟨0⟩
  let dc := namedPermanent gMill0 "Dune Chanter"
  let life0 := (gMill0.player ⟨0⟩).life
  let gMillDone := Idle.settle (mustApply gMill0 ⟨0⟩ (.activate dc.id 0)) 60
  let yumaPlants := (gMillDone.permanentsOf ⟨0⟩).filter fun o =>
    o.printed.isToken && gMillDone.hasSubtype o .plant && gMillDone.power o == 4 && gMillDone.toughness o == 2
  let yumaOk := yumaPlants.size == 2 && (gMillDone.player ⟨0⟩).life == life0 + 2
  -- Sand Scout library search with Dune Chanter: opponent controls 1 land, P0 controls 0 lands,
  -- Darkslick Shores is in P0's library -> Sand Scout search offers Darkslick Shores and puts it
  -- onto the battlefield tapped!
  let gSc0 := addPermanent (addPermanent otcMain duneChanter ⟨0⟩ ⟨0⟩) forest ⟨1⟩ ⟨1⟩
  let gSc0 := addToLibraryTop gSc0 darkslickShores ⟨0⟩
  let dsInLib := (gSc0.objects.find? fun o => o.zone == .library ⟨0⟩ && gSc0.name o == "Darkslick Shores").get!
  let gSc0 := withWhiteMana (addToHand (gSc0.addMana ⟨0⟩ .colorless 1) sandScout ⟨0⟩) ⟨0⟩ 1
  let scCard := handCardNamed gSc0 ⟨0⟩ "Sand Scout"
  let gSc1 := passBoth (passBoth (mustApply (mustApply gSc0 ⟨0⟩ (.cast scCard.id)) ⟨0⟩ .pay))
  let searchOffersDs := match gSc1.pending with
    | .resolutionChoice ⟨0⟩ (.chooseObjects spec) => spec.candidates.contains dsInLib.id
    | _ => false
  let gScDone := Idle.settle (mustApply gSc1 ⟨0⟩ (.choosePermanents #[dsInLib.id])) 40
  let dsEnteredTapped := (gScDone.permanentsOf ⟨0⟩).any fun o =>
    gScDone.name o == "Darkslick Shores" && o.status.tapped && gScDone.hasSubtype o .desert
  subtypeQueryOk && yumaOk && searchOffersDs && dsEnteredTapped

/-! ### 10. Graywater's Fixer (10907) -/

#guard
  -- Graywater's Fixer grants encore {X} (X = MV) to outlaw creature cards in your GY (Slither Blade, MV 1),
  -- while Fixer itself in GY does NOT have encore (10907)!
  let g0 := addPermanent (addToGraveyard otcMain slitherBlade ⟨0⟩) graywatersFixer ⟨0⟩ ⟨0⟩
  let g0 := g0.addMana ⟨0⟩ .colorless 1
  let sbGy := namedGraveyardCard g0 ⟨0⟩ "Slither Blade"
  let canEncore := (g0.effectiveKeywords sbGy).any (fun | .encore _ => true | _ => false)
  let gDone := Idle.settle (mustApply (mustApply g0 ⟨0⟩ (.activate sbGy.id 0)) ⟨0⟩ .pay) 40
  let tokenMade := (gDone.permanentsOf ⟨0⟩).any (fun o => o.printed.isToken && gDone.name o == "Slither Blade")
  -- 10907: Graywater's Fixer in graveyard by itself does not have encore
  let gGy := addToGraveyard otcMain graywatersFixer ⟨0⟩
  let fixerGy := namedGraveyardCard gGy ⟨0⟩ "Graywater's Fixer"
  let fixerNoEncore := !((gGy.effectiveKeywords fixerGy).any (fun | .encore _ => true | _ => false))
  canEncore && tokenMade && fixerNoEncore

/-! ### 11. Thieving Skydiver (10935, 11018, 11044) -/

#guard
  -- Kicker {X}. X can't be 0: choosing X = 0 is rejected; choosing X = 1 steals opponent's MV-1
  -- Equipment and attaches it to Thieving Skydiver!
  let g0 := addPermanent otcMain testEquipOtc ⟨1⟩ ⟨1⟩
  let g0 := withBlueMana (addToHand (g0.addMana ⟨0⟩ .colorless 2) thievingSkydiver ⟨0⟩) ⟨0⟩ 1
  let sd := handCardNamed g0 ⟨0⟩ "Thieving Skydiver"
  let eq := namedPermanent g0 "Short Sword OTC Test"
  let g1 := mustApply (mustApply g0 ⟨0⟩ (.cast sd.id)) ⟨0⟩ (.announceKicker true)
  let zeroRejected := match g1.apply ⟨0⟩ (.chooseX 0) with | .error _ => true | .ok _ => false
  let g2 := passBoth (mustApply (mustApply g1 ⟨0⟩ (.chooseX 1)) ⟨0⟩ .pay)
  let gDone := Idle.settle (mustApply g2 ⟨0⟩ (.target (.permanent eq.id))) 40
  let sdPerm := namedPermanent gDone "Thieving Skydiver"
  let eqPerm := namedPermanent gDone "Short Sword OTC Test"
  zeroRejected &&
    gDone.controlledBy eqPerm ⟨0⟩ &&
    eqPerm.attachedTo == some sdPerm.id &&
    gDone.power sdPerm == 3

/-! ### 12. Winding Way & Aetherborn Marauder (10917, 11075, 11080, 11084) -/

#guard
  -- Winding Way: choose Creature (index 0) -> reveals 4 cards (2 creatures, 2 lands), puts creatures
  -- into hand and lands into graveyard!
  let g0 := addToLibraryTop (addToLibraryTop (addToLibraryTop (addToLibraryTop otcMain forest ⟨0⟩) grizzlyBears ⟨0⟩) mountain ⟨0⟩) hillGiant ⟨0⟩
  let g0 := withGreenMana (addToHand (g0.addMana ⟨0⟩ .colorless 1) windingWay ⟨0⟩) ⟨0⟩ 1
  let ww := handCardNamed g0 ⟨0⟩ "Winding Way"
  let g1 := passBoth (mustApply (mustApply g0 ⟨0⟩ (.cast ww.id)) ⟨0⟩ .pay)
  -- Choose Creature (mode 0)
  let gDone := Idle.settle (mustApply g1 ⟨0⟩ (.chooseMode 0)) 40
  let gotCreatures := (gDone.handObjects ⟨0⟩).any (fun o => gDone.name o == "Grizzly Bears") &&
    (gDone.handObjects ⟨0⟩).any (fun o => gDone.name o == "Hill Giant")
  let milledLands := gDone.objects.any (fun o => o.zone == .graveyard ⟨0⟩ && gDone.name o == "Forest") &&
    gDone.objects.any (fun o => o.zone == .graveyard ⟨0⟩ && gDone.name o == "Mountain")
  gotCreatures && milledLands

#guard
  -- 11084: Aetherborn Marauder moves +1/+1 counters from MULTIPLE other permanents you control!
  let g0 := addPermanent (addPermanent otcMain grizzlyBears ⟨0⟩ ⟨0⟩) hillGiant ⟨0⟩ ⟨0⟩
  let bear := namedPermanent g0 "Grizzly Bears"
  let giant := namedPermanent g0 "Hill Giant"
  let g0 := g0.addPlusOnePlusOneTo (g0.object! bear.id) 2
  let g0 := g0.addPlusOnePlusOneTo (g0.object! giant.id) 3
  let g0 := withBlackMana (addToHand (g0.addMana ⟨0⟩ .colorless 3) aetherbornMarauder ⟨0⟩) ⟨0⟩ 1
  let am := handCardNamed g0 ⟨0⟩ "Aetherborn Marauder"
  let g1 := passBoth (passBoth (mustApply (mustApply g0 ⟨0⟩ (.cast am.id)) ⟨0⟩ .pay))
  -- Move 1 counter from first source, 2 counters from second source -> Marauder gets 3 +1/+1 counters (5/5)!
  let g2 := mustApply g1 ⟨0⟩ (.chooseMode 1)
  let gDone := Idle.settle (mustApply g2 ⟨0⟩ (.chooseMode 2)) 40
  let amPerm := namedPermanent gDone "Aetherborn Marauder"
  amPerm.status.counterCount .plusOnePlusOne == 3 && gDone.power amPerm == 5

/-! ### 13. Void Attendant (10998) & Bladegriff Prototype (10897) -/

#guard
  -- 10998: Void Attendant puts an opponent's exiled card into opponent's GY as a cost and creates a 1/1 Scion!
  let (g0, _) := otcMain.allocObject shock ⟨1⟩ .exile none
  let g0 := withGreenMana (addPermanent (g0.addMana ⟨0⟩ .colorless 1) voidAttendant ⟨0⟩ ⟨0⟩) ⟨0⟩ 1
  let va := namedPermanent g0 "Void Attendant"
  let g1 := mustApply g0 ⟨0⟩ (.activate va.id 0)
  let gDone := Idle.settle (mustApply g1 ⟨0⟩ .pay) 40
  let returnedToGy := gDone.objects.any (fun o => o.zone == .graveyard ⟨1⟩ && gDone.name o == "Shock")
  let scionMade := (gDone.permanentsOf ⟨0⟩).any (fun o => o.printed.isToken && gDone.hasSubtype o .eldrazi)
  returnedToGy && scionMade

#guard
  -- 10897: Bladegriff Prototype deals combat damage to P1 -> P1 (NOT P0!) chooses the target nonland permanent!
  let g0 := readyBfOtc (addPermanent (addPermanent (addPermanent otcMain bladegriffPrototype ⟨0⟩ ⟨0⟩) grizzlyBears ⟨1⟩ ⟨1⟩) hillGiant ⟨1⟩ ⟨1⟩)
  let bp := namedPermanent g0 "Bladegriff Prototype"
  let bear := namedPermanent g0 "Grizzly Bears"
  let gAtk := mustApply (skipToPending g0 .declareAttackers 40) ⟨0⟩ (.declareAttackers #[bp.id] (defender := some ⟨1⟩))
  let gBlk := mustApply (skipToPending gAtk .declareBlockers 20) ⟨1⟩ (.declareBlockers #[])
  let gTrig := passBoth gBlk
  let p1Chooses := match gTrig.pending with
    | .chooseTargets ⟨1⟩ => true
    | _ => false
  let gDone := Idle.settle (mustApply gTrig ⟨1⟩ (.target (.permanent bear.id))) 40
  p1Chooses && !hasPermanentOtc gDone ⟨1⟩ "Grizzly Bears" && hasPermanentOtc gDone ⟨1⟩ "Hill Giant"

/-! ### 14. Cataclysmic Prospecting, Thieving Varmint (11088), & Stolen Goods (11092) -/

#guard
  -- Cataclysmic Prospecting creates a tapped Treasure for each mana from a Desert spent to cast it!
  let g0 := readyBfOtc (addPermanent (addPermanent (addPermanent otcMain testSimpleDesertOtc ⟨0⟩ ⟨0⟩) testSimpleDesertOtc ⟨0⟩ ⟨0⟩) mountain ⟨0⟩ ⟨0⟩)
  let g0 := addToHand g0 cataclysmicProspecting ⟨0⟩
  let cp := handCardNamed g0 ⟨0⟩ "Cataclysmic Prospecting"
  let deserts := (g0.permanentsOf ⟨0⟩).filter (fun o => g0.name o == "Red Desert OTC Test")
  let mtn := namedPermanent g0 "Mountain"
  let g1 := mustApply (mustApply (mustApply g0 ⟨0⟩ (.activate deserts[0]!.id 0)) ⟨0⟩ (.activate deserts[1]!.id 0)) ⟨0⟩ (.activate mtn.id 0)
  let gDone := Idle.settle (mustApply (mustApply (mustApply g1 ⟨0⟩ (.cast cp.id)) ⟨0⟩ (.chooseX 1)) ⟨0⟩ .pay) 40
  let treasures := (gDone.permanentsOf ⟨0⟩).filter (fun o => o.printed.isToken && gDone.hasSubtype o .treasure && o.status.tapped)
  treasures.size == 2

#guard
  -- 11088: Thieving Varmint mana can ONLY be spent on spells you don't own!
  let g0 := readyBfOtc (addPermanent otcMain thievingVarmint ⟨0⟩ ⟨0⟩)
  let g0 := addToHand g0 grizzlyBears ⟨0⟩
  let tv := namedPermanent g0 "Thieving Varmint"
  let ownBear := handCardNamed g0 ⟨0⟩ "Grizzly Bears"
  let g2 := mustApply g0 ⟨0⟩ (.activateManaAbility tv.id 0 #[.colored .green, .colored .green] #[])
  -- Cannot spend Varmint's green mana on own Grizzly Bears (CR 601.2 / 734.1 reverses the casting)!
  let cantCastOwn := match g2.apply ⟨0⟩ (.cast ownBear.id) with
    | .ok gTry =>
      match gTry.apply ⟨0⟩ .pay with
      | .error _ => true
      | .ok gRev => gRev.stack.isEmpty && (gRev.player ⟨0⟩).manaPool.units.size == 2 &&
          (gRev.handObjects ⟨0⟩).any (fun o => gRev.name o == "Grizzly Bears")
    | .error _ => true
  -- CAN spend Varmint's green mana on opponent's exiled Grizzly Bears with play permission!
  let (g3, oppBear) := g2.allocObject grizzlyBears ⟨1⟩ .exile none
  let g3 := g3.createEffect (.playPermission oppBear.id { player := ⟨0⟩, landsAllowed := false, whileExiled := true } 0 (.whileInZone oppBear.id .exile))
  let gDone := Idle.settle (mustApply (mustApply g3 ⟨0⟩ (.cast oppBear.id)) ⟨0⟩ .pay) 40
  cantCastOwn && hasPermanentOtc gDone ⟨0⟩ "Grizzly Bears"

#guard
  -- 10948 & 11066 & 11092: Stolen Goods exiles until a nonland card (leaving exiled lands in exile),
  -- and respects normal sorcery timing (cannot cast an exiled sorcery during opponent's turn)!
  let g0 := addToLibraryTop (addToLibraryTop otcMain testSorceryDrawOtc ⟨1⟩) mountain ⟨1⟩
  let g0 := withBlueMana (addToHand (g0.addMana ⟨0⟩ .colorless 3) stolenGoods ⟨0⟩) ⟨0⟩ 1
  let sg := handCardNamed g0 ⟨0⟩ "Stolen Goods"
  let g1 := Idle.settle (mustApply (mustApply (mustApply g0 ⟨0⟩ (.cast sg.id)) ⟨0⟩ (.target (.player ⟨1⟩))) ⟨0⟩ .pay) 40
  let mtnExiled := g1.objects.any fun o => o.zone == .exile && g1.name o == "Mountain"
  let sorcEx := (g1.objects.find? (fun o => o.zone == .exile && g1.name o == "Divination OTC Test")).get!
  -- Pass to opponent's main phase -> P0 gets priority after P1 passes, cannot cast exiled sorcery!
  let gOpp := mustApply (advanceToNextOwnMainOtc g1 ⟨1⟩) ⟨1⟩ .pass
  let blockedOnOppTurn := match gOpp.apply ⟨0⟩ (.cast sorcEx.id) with | .error _ => true | .ok _ => false
  -- On P0's own main phase, P0 CAN cast it without paying its mana cost!
  let handBefore := (g1.player ⟨0⟩).hand.size
  let gOwnCast := Idle.settle (mustApply g1 ⟨0⟩ (.cast sorcEx.id)) 40
  mtnExiled && blockedOnOppTurn && (gOwnCast.player ⟨0⟩).hand.size == handBefore + 2

/-! ### 15. Seize the Spotlight, We Ride at Dawn (10963), Mistmeadow Skulk (11036, 11055) -/

#guard
  -- Seize the Spotlight: only opponents choose Fame (0) or Fortune (1); active player does NOT vote!
  let g0 := withRedMana (addToHand (otcMain.addMana ⟨0⟩ .colorless 2) seizeTheSpotlight ⟨0⟩) ⟨0⟩ 1
  let sts := handCardNamed g0 ⟨0⟩ "Seize the Spotlight"
  let hand0 := (g0.player ⟨0⟩).hand.size - 1
  let g1 := passBoth (mustApply (mustApply g0 ⟨0⟩ (.cast sts.id)) ⟨0⟩ .pay)
  let oppVotesOnly := match g1.pending with
    | .resolutionChoice ⟨1⟩ (.chooseOption (.mode ..)) => true
    | _ => false
  -- P1 chooses Fortune (mode 1) -> P0 draws a card and creates a Treasure token!
  let gDone := Idle.settle (mustApply g1 ⟨1⟩ (.chooseMode 1)) 40
  oppVotesOnly && (gDone.player ⟨0⟩).hand.size == hand0 + 1 &&
    (gDone.permanentsOf ⟨0⟩).any (fun o => o.printed.isToken && gDone.hasSubtype o .treasure)

#guard
  -- 10963: We Ride at Dawn triggers when YOUR commander attacks even if opponent controls it,
  -- and does NOT trigger when opponent's commander attacks under your control!
  let g0 := addPermanent otcMain weRideAtDawn ⟨0⟩ ⟨0⟩
  let (g0, p1Cmd) := g0.allocObject testCommanderOtc ⟨1⟩ .battlefield (some ⟨0⟩) (status := { summoningSick := false })
  let g0 : Game := { g0 with objects := g0.objects.map fun (o : GameObject) => if o.id == p1Cmd.id then { o with isCommander := true } else o }
  let gAtkA := mustApply (skipToPending g0 .declareAttackers 40) ⟨0⟩ (.declareAttackers #[p1Cmd.id] (defender := some ⟨1⟩))
  let gAfterA := Idle.settle gAtkA 40
  let noMercForOppCmd := !(gAfterA.permanentsOf ⟨0⟩).any (fun o => o.printed.isToken && gAfterA.hasSubtype o .mercenary)
  -- Now P0's commander controlled by P1 attacks P0 -> P0 DOES create a Mercenary!
  let gB0 := addPermanent otcMain weRideAtDawn ⟨0⟩ ⟨0⟩
  let (gB0, p0Cmd) := gB0.allocObject testCommanderOtc ⟨0⟩ .battlefield (some ⟨1⟩) (status := { summoningSick := false })
  let gB0 : Game := { gB0 with objects := gB0.objects.map fun (o : GameObject) => if o.id == p0Cmd.id then { o with isCommander := true } else o }
  let gB1 := advanceToNextOwnMainOtc gB0 ⟨1⟩
  let gAtkB := mustApply (skipToPending gB1 .declareAttackers 40) ⟨1⟩ (.declareAttackers #[p0Cmd.id] (defender := some ⟨0⟩))
  let gAfterB := Idle.settle gAtkB 40
  let mercForOwnCmd := (gAfterB.permanentsOf ⟨0⟩).any (fun o => o.printed.isToken && gAfterB.hasSubtype o .mercenary)
  noMercForOppCmd && mercForOwnCmd

#guard
  -- 11036 & 11055: Mistmeadow Skulk (protection from MV 3+) can be targeted by Blaze (X=1, MV=2),
  -- but CANNOT be targeted by Blaze (X=2, MV=3)!
  let g0 := addPermanent otcMain mistmeadowSkulk ⟨1⟩ ⟨1⟩
  let g0 := withRedMana (addToHand (g0.addMana ⟨0⟩ .colorless 3) testXRedBurnOtc ⟨0⟩) ⟨0⟩ 1
  let skulk := namedPermanent g0 "Mistmeadow Skulk"
  let blaze := handCardNamed g0 ⟨0⟩ "Blaze OTC Test"
  let gX1 := mustApply (mustApply g0 ⟨0⟩ (.cast blaze.id)) ⟨0⟩ (.chooseX 1)
  let x1Legal := match gX1.apply ⟨0⟩ (.target (.permanent skulk.id)) with | .ok _ => true | .error _ => false
  let gX2 := mustApply (mustApply g0 ⟨0⟩ (.cast blaze.id)) ⟨0⟩ (.chooseX 2)
  let x2Blocked := match gX2.apply ⟨0⟩ (.target (.permanent skulk.id)) with | .error _ => true | .ok _ => false
  x1Legal && x2Blocked

/-! ### 16. Arcane Bombardment (10911, 10976), Finale of Promise (10877, 11020), Dire Fleet Ravager (10902), & Nantuko Cultivator (10927, 11078) -/

#guard
  -- Arcane Bombardment triggers on first instant/sorcery each turn, exiles Lightning Bolt from GY,
  -- and casts a copy dealing 3 damage; if an instant/sorcery was already cast this turn before
  -- Bombardment entered, it does NOT trigger (10976)!
  let g0 := addPermanent (addToGraveyard otcMain lightningBolt ⟨0⟩) arcaneBombardment ⟨0⟩ ⟨0⟩
  let g0 := withRedMana (addToHand g0 shock ⟨0⟩) ⟨0⟩ 1
  let shk := handCardNamed g0 ⟨0⟩ "Shock"
  let p1Life0 := (g0.player ⟨1⟩).life
  let g1 := passBoth (mustApply (mustApply (mustApply g0 ⟨0⟩ (.cast shk.id)) ⟨0⟩ (.target (.player ⟨1⟩))) ⟨0⟩ .pay)
  let rec finishBombOtc (cur : Game) (fuel : Nat) : Game :=
    match fuel with
    | 0 => cur
    | k + 1 =>
      match cur.pending with
      | .resolutionChoice ⟨0⟩ (.castDuringResolution spec) =>
        match spec.eligible[0]? with
        | some cid => finishBombOtc (mustApply cur ⟨0⟩ (.cast cid)) k
        | none => finishBombOtc (mustApply cur ⟨0⟩ .decline) k
      | .resolutionChoice ⟨0⟩ (.chooseObjects spec) =>
        match spec.candidates[0]? with
        | some cid => finishBombOtc (mustApply cur ⟨0⟩ (.choosePermanents #[cid])) k
        | none => finishBombOtc (mustApply cur ⟨0⟩ .decline) k
      | .chooseTargets ⟨0⟩ => finishBombOtc (mustApply cur ⟨0⟩ (.target (.player ⟨1⟩))) k
      | .none => if cur.stack.isEmpty then cur else finishBombOtc (passBoth cur) k
      | _ => Idle.settle cur 20
  let gDone := finishBombOtc g1 30
  let triggeredOk := (gDone.player ⟨1⟩).life == p1Life0 - 5 &&
    gDone.objects.any (fun o => o.zone == .exile && gDone.name o == "Lightning Bolt")
  -- 10976: Already cast Shock before Bombardment entered -> second spell does not trigger Bombardment!
  let gPrior := withRedMana (addToHand (addToHand (addToGraveyard otcMain lightningBolt ⟨0⟩) shock ⟨0⟩) shock ⟨0⟩) ⟨0⟩ 2
  let s1 := handCardNamed gPrior ⟨0⟩ "Shock"
  let gPrior1 := Idle.settle (mustApply (mustApply (mustApply gPrior ⟨0⟩ (.cast s1.id)) ⟨0⟩ (.target (.player ⟨1⟩))) ⟨0⟩ .pay) 40
  let gPrior2 := addPermanent gPrior1 arcaneBombardment ⟨0⟩ ⟨0⟩
  let s2 := handCardNamed gPrior2 ⟨0⟩ "Shock"
  let gPriorDone := Idle.settle (mustApply (mustApply (mustApply gPrior2 ⟨0⟩ (.cast s2.id)) ⟨0⟩ (.target (.player ⟨1⟩))) ⟨0⟩ .pay) 40
  let noSecondTrigger := gPriorDone.objects.any (fun o => o.zone == .graveyard ⟨0⟩ && gPriorDone.name o == "Lightning Bolt")
  triggeredOk && noSecondTrigger

#guard
  -- 10877 & 11020: Finale of Promise with X = 10 targeting Shock in GY casts Shock + creates 2 copies
  -- on the stack -> deals 6 total damage!
  let g0 := addToGraveyard otcMain shock ⟨0⟩
  let g0 := withRedMana (addToHand (g0.addMana ⟨0⟩ .colorless 10) finaleOfPromise ⟨0⟩) ⟨0⟩ 2
  let fop := handCardNamed g0 ⟨0⟩ "Finale of Promise"
  let gyShock := namedGraveyardCard g0 ⟨0⟩ "Shock"
  let p1Life0 := (g0.player ⟨1⟩).life
  let g1 := mustApply (mustApply (mustApply (mustApply (mustApply g0 ⟨0⟩ (.cast fop.id)) ⟨0⟩ (.chooseX 10)) ⟨0⟩ (.targets #[.card gyShock.id])) ⟨0⟩ (.targets #[])) ⟨0⟩ .pay
  let g2 := passBoth g1
  let rec resolveFinaleOtc (cur : Game) (fuel : Nat) : Game :=
    match fuel with
    | 0 => cur
    | k + 1 =>
      match cur.pending with
      | .resolutionChoice ⟨0⟩ (.castDuringResolution spec) =>
        match spec.eligible[0]? with
        | some cid => resolveFinaleOtc (mustApply cur ⟨0⟩ (.cast cid)) k
        | none => resolveFinaleOtc (mustApply cur ⟨0⟩ .decline) k
      | .resolutionChoice ⟨0⟩ (.chooseObjects spec) =>
        match spec.candidates[0]? with
        | some cid => resolveFinaleOtc (mustApply cur ⟨0⟩ (.choosePermanents #[cid])) k
        | none => resolveFinaleOtc (mustApply cur ⟨0⟩ .decline) k
      | .resolutionChoice ⟨0⟩ (.chooseBool ..) =>
        resolveFinaleOtc (mustApply cur ⟨0⟩ .decline) k
      | .chooseTargets ⟨0⟩ =>
        resolveFinaleOtc (mustApply cur ⟨0⟩ (.target (.player ⟨1⟩))) k
      | .none => if cur.stack.isEmpty then cur else resolveFinaleOtc (passBoth cur) k
      | _ => Idle.settle cur 20
  let gDone := resolveFinaleOtc g2 40
  (gDone.player ⟨1⟩).life == p1Life0 - 6

#guard
  -- 10902: Dire Fleet Ravager causes a player with 13 life to lose a third rounded up = 5 life (to 8)!
  let g0 := otcMain.setLife ⟨1⟩ 13 "setup"
  let g0 := withBlackMana (addToHand (g0.addMana ⟨0⟩ .colorless 3) direFleetRavager ⟨0⟩) ⟨0⟩ 2
  let dfr := handCardNamed g0 ⟨0⟩ "Dire Fleet Ravager"
  let gDone := Idle.settle (mustApply (mustApply g0 ⟨0⟩ (.cast dfr.id)) ⟨0⟩ .pay) 40
  (gDone.player ⟨1⟩).life == 8

#guard
  -- 10927 & 11078: Nantuko Cultivator discards 2 land cards on ETB, gets two +1/+1 counters (4/4), and draws 2!
  let g0 := addToHand (addToHand (addToHand otcMain forest ⟨0⟩) mountain ⟨0⟩) nantukoCultivator ⟨0⟩
  let g0 := withGreenMana (g0.addMana ⟨0⟩ .colorless 3) ⟨0⟩ 1
  let nc := handCardNamed g0 ⟨0⟩ "Nantuko Cultivator"
  let fCard := handCardNamed g0 ⟨0⟩ "Forest"
  let mCard := handCardNamed g0 ⟨0⟩ "Mountain"
  let g1 := passBoth (passBoth (mustApply (mustApply g0 ⟨0⟩ (.cast nc.id)) ⟨0⟩ .pay))
  let gDone := Idle.settle (mustApply g1 ⟨0⟩ (.choosePermanents #[fCard.id, mCard.id])) 40
  let ncPerm := namedPermanent gDone "Nantuko Cultivator"
  ncPerm.status.counterCount .plusOnePlusOne == 2 &&
    gDone.power ncPerm == 4 &&
    (gDone.player ⟨0⟩).hand.size == 2

/-! ### 17. Mari, the Killing Quill (10899, 11068, 11099) & Baleful Mastery Multiplayer (10984) -/

#guard
  -- 10899 & 11068: Mari, the Killing Quill exiles a dying opponent's creature with a hit counter;
  -- when an Assassin you control deals combat damage to a player, removing a hit counter from a
  -- card that player owns in exile draws a card and creates two Treasure tokens!
  let g0 := readyBfOtc (addPermanent (addPermanent otcMain mariTheKillingQuill ⟨0⟩ ⟨0⟩) grizzlyBears ⟨1⟩ ⟨1⟩)
  let g0 := withRedMana (addToHand g0 shock ⟨0⟩) ⟨0⟩ 1
  let bear := namedPermanent g0 "Grizzly Bears"
  let shk := handCardNamed g0 ⟨0⟩ "Shock"
  let g1 := Idle.settle (mustApply (mustApply (mustApply g0 ⟨0⟩ (.cast shk.id)) ⟨0⟩ (.target (.permanent bear.id))) ⟨0⟩ .pay) 40
  let exiledWithHit := g1.objects.any fun o =>
    o.zone == .exile && o.owner == ⟨1⟩ && g1.name o == "Grizzly Bears" && o.status.counterCount .hit == 1
  let mari := namedPermanent g1 "Mari, the Killing Quill"
  let handBefore := (g1.player ⟨0⟩).hand.size
  let gAtk := mustApply (skipToPending g1 .declareAttackers 40) ⟨0⟩ (.declareAttackers #[mari.id] (defender := some ⟨1⟩))
  let gBlk := mustApply (skipToPending gAtk .declareBlockers 20) ⟨1⟩ (.declareBlockers #[])
  let gTrig := passBoth (passBoth gBlk)
  let gDone :=
    match gTrig.pending with
    | .resolutionChoice ⟨0⟩ (.chooseBool ..) => Idle.settle (mustApply gTrig ⟨0⟩ .accept) 40
    | .resolutionChoice ⟨0⟩ (.chooseObjects spec) =>
      match spec.candidates[0]? with
      | some cid => Idle.settle (mustApply gTrig ⟨0⟩ (.choosePermanents #[cid])) 40
      | none => Idle.settle gTrig 40
    | _ => Idle.settle gTrig 40
  let hitRemoved := gDone.objects.any fun o =>
    o.zone == .exile && o.owner == ⟨1⟩ && gDone.name o == "Grizzly Bears" && o.status.counterCount .hit == 0
  let treasures := (gDone.permanentsOf ⟨0⟩).filter fun o => o.printed.isToken && gDone.hasSubtype o .treasure
  exiledWithHit && hitRemoved && (gDone.player ⟨0⟩).hand.size == handBefore + 1 && treasures.size == 2

#guard
  -- 10984: In a 3-player game, Baleful Mastery cast for {1}{B} prompts P0 to choose WHICH opponent
  -- draws a card (Cara/P2 instead of Bob/P1) while exiling Bob's creature!
  let g3Start :=
    match Start.start {
      seats := #[
        { name := "Alice", deck := testRedDeck },
        { name := "Bob", deck := testGreenDeck },
        { name := "Cara", deck := testRedDeck }
      ]
      format := .constructed
      seed := 1
      startingPlayer := some 0
    } with
    | .ok g => keepOpeningHands g 12
    | .error e => panic! e
  let g3p :=
    emptyHand (emptyHand (emptyHand (skipTo g3Start .precombatMain 60) ⟨0⟩) ⟨1⟩) ⟨2⟩
  let g3p := addPermanent g3p grizzlyBears ⟨1⟩ ⟨1⟩
  let g3p := withBlackMana (addToHand (g3p.addMana ⟨0⟩ .colorless 1) balefulMastery ⟨0⟩) ⟨0⟩ 1
  let bm := handCardNamed g3p ⟨0⟩ "Baleful Mastery"
  let bear := namedPermanent g3p "Grizzly Bears"
  let g1 := mustApply (mustApply (mustApply (mustApply g3p ⟨0⟩ (.cast bm.id)) ⟨0⟩ (.announceAlternativeCast true)) ⟨0⟩ (.target (.permanent bear.id))) ⟨0⟩ .pay
  let g2 := mustApply (mustApply (mustApply g1 ⟨0⟩ .pass) ⟨1⟩ .pass) ⟨2⟩ .pass
  let promptsPlayer := match g2.pending with
    | .resolutionChoice ⟨0⟩ (.chooseOption (.player ..)) => true
    | _ => false
  -- Choose index 1 (Cara = P2) from opponents #[P1, P2] to draw the card!
  let gDone := Idle.settle (mustApply g2 ⟨0⟩ (.chooseMode 1)) 40
  promptsPlayer &&
    !hasPermanentOtc gDone ⟨1⟩ "Grizzly Bears" &&
    (gDone.player ⟨1⟩).hand.size == 0 &&
    (gDone.player ⟨2⟩).hand.size == 1

end Mtg.Engine.OtcRulingTests.Part2
