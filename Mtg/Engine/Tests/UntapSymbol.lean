import Mtg.Engine.Catalog
import Mtg.Engine.Catalog.MysteryBooster2
import Mtg.Engine.Catalog.DuskmournCommander
import Mtg.Engine.Catalog.SpecialGuests
import Mtg.Engine.Game
import Mtg.Engine.Agent
import Mtg.Engine.Tests.Common

/-!
# Untap Symbol `{Q}` (CR 107.6 / 302.6 / 602.5a / 605.3 / 701.26b / 702.10c)

End-to-end parser, canonical `ToOracle` round-trip, and runtime gameplay tests
covering **CR 107.6** (the untap symbol `{Q}`) and related rules interactions
(**CR 101.2**, **CR 106.12**, **CR 113.6**, **CR 118.3**, **CR 118.11**,
**CR 122.1b**, **CR 122.1d**, **CR 302.6**, **CR 601.2g–h**, **CR 602.2b**,
**CR 602.5a**, **CR 603.2e**, **CR 605.1a**, **CR 605.3**, **CR 609.4**,
**CR 612.2**, **CR 613.1f**, **CR 616.1**, **CR 701.26b**, **CR 701.35a**,
**CR 701.43**, **CR 702.10c**, **CR 702.61b**, **CR 734.1**, **CR 805.4a**,
**CR 810.2**, and *Fear of Sleep Paralysis* ruling 9202):

1. **Parser, AST, `HasTextChange`, & Canonical `ToOracle` Round-Trips**:
   - All 18 official black-bordered Gatherer `{Q}` cards verbatim (*Crackleburr*,
     *Duergar Mine-Captain*, *Farmstead Gleaner*, *Gilder Bairn*, *Hateflayer*,
     *Knacksaw Clique*, *Leech Bonder*, *Merrow Grimeblotter*, *Merrow Wavebreakers*,
     *Order of Whiteclay*, *Pale Wayfarer*, *Patrol Signaler*, *Pili-Pala*,
     *Puresight Merrow*, *Safehold Sentry*, *Silkbind Faerie*, *Umbral Mantle*,
     and *Vikya, Scorching Stalwart*)
   - `CostItem.untapSelf`, `CostItem.untapObjects`, `CostSpec.untap`,
     `ActivatedAbility.needsBattlefieldSource`, `ManaAbilityDef.untap`,
     `!ManaAbilityDef.isPlainTap`, and Layer-3 `HasTextChange` (including *Crackleburr*'s
     `Untap two tapped blue creatures you control` cost)
2. **Core CR 107.6 / 701.26b Lifecycle, Triggers, Expiry, & Combat**:
   - Untapping immediately as a cost before priority passes (counterable via *Stifle*)
   - Official Gatherer card replays (*Farmstead Gleaner*, *Patrol Signaler*,
     *Silkbind Faerie*, *Hateflayer*, *Order of Whiteclay*, *Leech Bonder*,
     *Puresight Merrow*)
   - Already-untapped rejection (CR 107.6 / 701.26b), duplicate `{Q}` rejection
     (CR 118.3), and non-battlefield zone rejection (CR 113.6)
   - `"becomes untapped"` triggers (CR 603.2e), `.whileTapped` continuous-effect
     expiry, attacking creature staying in combat after untapping via `{Q}`,
     `hostSkipsUntapStep` & Exert still allowing `{Q}`, and `hostCantBecomeUntapped`
     blocking `{Q}` (CR 101.2)
3. **Summoning Sickness & Haste (CR 302.6 / 602.5a / 702.10c / 609.4 / 122.1b)**:
   - Summoning sickness blocking both regular `{Q}` and `{Q}` mana abilities
   - Printed Haste, Layer-6 static Haste grant, Haste counter (CR 122.1b), and
     *Thousand-Year Elixir* (`activatesAsThoughHaste`, CR 609.4) bypassing it
   - Losing Haste (*Dress Down*) re-imposing summoning sickness
   - Noncreature artifact with `{Q}` unaffected by summoning sickness
   - Layer-2 control theft re-applying summoning sickness (unless granted Haste)
   - Turn-start untap clearing summoning sickness
4. **Stun Counters (CR 122.1d / 118.11) & *Fear of Sleep Paralysis* (Ruling 9202)**:
   - Paying `{Q}` on a tapped permanent with a stun counter removes a stun counter
     instead of untapping (regular & *Pili-Pala* mana ability), leaves the permanent
     tapped without firing `"becomes untapped"` triggers, still pays the cost
     (CR 118.11), and allows untapping on the subsequent activation
   - *Fear of Sleep Paralysis* (`cantRemoveCounterFrom o .stun`) blocking both
     regular and mana `{Q}` until removed
   - Competing CR 616.1 `.stunCounterUntap` replacement effects pausing cleanly on
     `Pending.chooseReplacement` and resuming for both regular and mana `{Q}`
5. **`{Q}` Mana Abilities (*Pili-Pala*, CR 605.1a / 605.3 / 106.12) & Proposals**:
   - Stackless immediate mana production at priority, during CR 601.2g spell-payment
     windows, and under Split Second (CR 702.61b)
   - CR 106.12 non-tap-for-mana: unaffected by `tappedManaMultiplier` and
     `"Whenever a permanent is tapped for mana"` triggers
   - Detain (CR 701.35a) locking `{Q}` regular & mana abilities
   - CR 601.2g–h *Umbral Mantle* + *Pili-Pala* `{Q}` reservation: blocked with 0
     stun counters, allowed with 1 stun counter (removing stun counter then untapping)
   - CR 734.1 illegal-action reversal unwinding `{Q}` activations and *Pili-Pala*
   - `hasUsableNonPlainManaAbility` visibility
6. **Compound Costs (CR 601.2h), Layer 6 (*Umbral Mantle* + *Dress Down*),
   Multiplayer (3-Player FFA & 2HG), `Agent.choose`, & Replay Determinism**:
   - *Umbral Mantle* Equipment grant and *Dress Down* removal
   - `{Q}` + self-sacrifice & `{Q}` + `"Sacrifice a creature"` choosing self
   - Combined `{T}, {Q}:` across all four `(tapped × stun)` combinations
   - 3-player FFA turn-cycle clearing & Two-Headed Giant shared-turn clearing
     (CR 805.4a / 810.2)
   - `Agent.choose` & `Game.replayEvents` determinism
-/

namespace Mtg.Engine.Tests.UntapSymbol
open Mtg.Engine.Tests
open Mtg.Engine
open Mtg.Engine.Catalog

/-! ### Official Verbatim Gatherer `{Q}` Card Fixtures -/

private def qPiliPala : CardDef :=
  fromOracle [
    "Pili-Pala",
    "{2}",
    "Artifact Creature — Scarecrow",
    "1/1",
    "Flying",
    "{2}, {Q}: Add one mana of any color. ({Q} is the untap symbol.)"
  ]

private def qFarmsteadGleaner : CardDef :=
  fromOracle [
    "Farmstead Gleaner",
    "{3}",
    "Artifact Creature — Scarecrow",
    "2/2",
    "This creature doesn't untap during your untap step.",
    "{2}, {Q}: Put a +1/+1 counter on this creature. ({Q} is the untap symbol.)"
  ]

private def qPatrolSignaler : CardDef :=
  fromOracle [
    "Patrol Signaler",
    "{1}{W}",
    "Creature — Kithkin Soldier",
    "1/1",
    "{1}{W}, {Q}: Create a 1/1 white Kithkin Soldier creature token. ({Q} is the untap symbol.)"
  ]

private def qSilkbindFaerie : CardDef :=
  fromOracle [
    "Silkbind Faerie",
    "{2}{W/U}",
    "Creature — Faerie Rogue",
    "1/3",
    "Flying",
    "{1}{W/U}, {Q}: Tap target creature. ({Q} is the untap symbol.)"
  ]

private def qHateflayer : CardDef :=
  fromOracle [
    "Hateflayer",
    "{5}{R}{R}",
    "Creature — Elemental",
    "5/5",
    "Wither (This deals damage to creatures in the form of -1/-1 counters.)",
    "{2}{R}, {Q}: This creature deals damage equal to its power to any target. ({Q} is the untap symbol.)"
  ]

private def qOrderOfWhiteclay : CardDef :=
  fromOracle [
    "Order of Whiteclay",
    "{1}{W}{W}",
    "Creature — Kithkin Cleric",
    "1/4",
    "{1}{W}{W}, {Q}: Return target creature card with mana value 3 or less from your graveyard to the battlefield. ({Q} is the untap symbol.)"
  ]

private def qLeechBonder : CardDef :=
  fromOracle [
    "Leech Bonder",
    "{2}{U}",
    "Creature — Merfolk Soldier",
    "3/3",
    "This creature enters with two -1/-1 counters on it.",
    "{U}, {Q}: Move a counter from target creature onto a second target creature. ({Q} is the untap symbol.)"
  ]

private def qPuresightMerrow : CardDef :=
  fromOracle [
    "Puresight Merrow",
    "{W/U}{W/U}",
    "Creature — Merfolk Wizard",
    "2/2",
    "{W/U}, {Q}: Look at the top card of your library. You may exile that card. ({Q} is the untap symbol.)"
  ]

private def qCrackleburr : CardDef :=
  fromOracle [
    "Crackleburr",
    "{1}{U/R}{U/R}",
    "Creature — Elemental",
    "2/2",
    "{U/R}{U/R}, {T}, Tap two untapped red creatures you control: This creature deals 3 damage to any target.",
    "{U/R}{U/R}, {Q}, Untap two tapped blue creatures you control: Return target creature to its owner's hand. ({Q} is the untap symbol.)"
  ]

private def qPaleWayfarer : CardDef :=
  fromOracle [
    "Pale Wayfarer",
    "{5}{W}{W}",
    "Creature — Spirit Giant",
    "4/4",
    "{2}{W}{W}, {Q}: Target creature gains protection from the color of its controller's choice until end of turn. ({Q} is the untap symbol.)"
  ]

private def qDuergarMineCaptain : CardDef :=
  fromOracle [
    "Duergar Mine-Captain",
    "{2}{R/W}",
    "Creature — Dwarf Soldier",
    "2/1",
    "{1}{R/W}, {Q}: Attacking creatures get +1/+0 until end of turn. ({Q} is the untap symbol.)"
  ]

private def qGilderBairn : CardDef :=
  fromOracle [
    "Gilder Bairn",
    "{1}{G/U}{G/U}",
    "Creature — Ouphe",
    "1/3",
    "{2}{G/U}, {Q}: Double the number of each kind of counter on target permanent. ({Q} is the untap symbol.)"
  ]

private def qKnacksawClique : CardDef :=
  fromOracle [
    "Knacksaw Clique",
    "{3}{U}",
    "Creature — Faerie Rogue",
    "1/4",
    "Flying",
    "{1}{U}, {Q}: Target opponent exiles the top card of their library. Until end of turn, you may play that card. ({Q} is the untap symbol.)"
  ]

private def qMerrowGrimeblotter : CardDef :=
  fromOracle [
    "Merrow Grimeblotter",
    "{3}{U/B}",
    "Creature — Merfolk Wizard",
    "2/2",
    "{1}{U/B}, {Q}: Target creature gets -2/-0 until end of turn. ({Q} is the untap symbol.)"
  ]

private def qMerrowWavebreakers : CardDef :=
  fromOracle [
    "Merrow Wavebreakers",
    "{4}{U}",
    "Creature — Merfolk Soldier",
    "3/3",
    "{1}{U}, {Q}: This creature gains flying until end of turn. ({Q} is the untap symbol.)"
  ]

private def qSafeholdSentry : CardDef :=
  fromOracle [
    "Safehold Sentry",
    "{1}{W}",
    "Creature — Elf Warrior",
    "2/2",
    "{2}{W}, {Q}: This creature gets +0/+2 until end of turn. ({Q} is the untap symbol.)"
  ]

private def qVikyaScorchingStalwart : CardDef :=
  fromOracle [
    "Vikya, Scorching Stalwart",
    "{2}{W}",
    "Legendary Creature — Human Warrior",
    "2/4",
    "Training (Whenever this creature attacks with another creature with greater power, put a +1/+1 counter on this creature.)",
    "{4}{R}, {Q}, Discard a card: Vikya, Scorching Stalwart deals damage equal to its power to any target. If excess damage was dealt to a creature this way, draw a card. ({Q} is the untap symbol.)"
  ]

private def qBlueCreature : CardDef :=
  fromOracle [
    "Blue Watcher",
    "{1}{U}",
    "Creature — Merfolk",
    "1/2"
  ]

private def qRedBolt : CardDef :=
  fromOracle [
    "Red Spark",
    "{R}",
    "Instant",
    "Red Spark deals 2 damage to target creature."
  ]

private def qBlackDoom : CardDef :=
  fromOracle [
    "Black Doom",
    "{1}{B}",
    "Instant",
    "Destroy target creature."
  ]

/-! ### Synthetic Rule-Probe Fixtures -/

private def qFreeUntapDrawer : CardDef :=
  fromOracle [
    "Free Untap Drawer",
    "{1}{U}",
    "Creature — Wizard",
    "1/2",
    "{Q}: Draw a card."
  ]

private def qHasteUntapDrawer : CardDef :=
  fromOracle [
    "Haste Untap Drawer",
    "{1}{R}",
    "Creature — Wizard",
    "2/1",
    "Haste",
    "{Q}: Draw a card."
  ]

private def qNoncreatureRelic : CardDef :=
  fromOracle [
    "Untap Relic",
    "{2}",
    "Artifact",
    "{Q}: Draw a card."
  ]

private def qDoubleUntapCard : CardDef :=
  fromOracle [
    "Double Untap Test",
    "{1}{U}",
    "Creature — Wizard",
    "1/2",
    "{Q}, {Q}: Draw a card."
  ]

private def qTapAndUntapCard : CardDef :=
  fromOracle [
    "Tap And Untap Test",
    "{1}{U}",
    "Creature — Wizard",
    "2/2",
    "{T}, {Q}: Draw a card."
  ]

private def qUntapSacSelf : CardDef :=
  fromOracle [
    "Untap Sac Self Test",
    "{1}{B}",
    "Creature — Wizard",
    "1/1",
    "{Q}, Sacrifice this creature: Draw a card."
  ]

private def qUntapSacACreature : CardDef :=
  fromOracle [
    "Untap Sac Any Test",
    "{1}{B}",
    "Creature — Wizard",
    "1/1",
    "{Q}, Sacrifice a creature: Draw a card."
  ]

private def qHandUntapBad : CardDef :=
  fromOracle [
    "Hand Untap Bad Test",
    "{1}{U}",
    "Creature — Wizard",
    "1/1",
    "{Q}: Draw a card. Activate only if this card is in your hand."
  ]

private def qGyUntapBad : CardDef :=
  fromOracle [
    "Graveyard Untap Bad Test",
    "{1}{U}",
    "Creature — Wizard",
    "1/1",
    "{Q}: Draw a card. Activate only if this card is in your graveyard."
  ]

private def qUntapTriggerWatcher : CardDef :=
  fromOracle [
    "Untap Watcher",
    "{2}",
    "Artifact",
    "Whenever a creature you control becomes untapped, you gain 3 life."
  ]

private def qWhileTappedLock : CardDef :=
  fromOracle [
    "While Tapped Pump",
    "{2}{U}",
    "Creature — Wizard",
    "2/2",
    "{T}: Target creature gets -2/-0 for as long as this creature remains tapped.",
    "{Q}: You gain 1 life."
  ]

private def qCantUntapAura : CardDef :=
  fromOracle [
    "Frozen Lock Aura",
    "{1}{U}",
    "Enchantment — Aura",
    "Enchant creature",
    "Enchanted creature can't become untapped."
  ]

private def qExertAttacker : CardDef :=
  fromOracle [
    "Exert Untapper",
    "{2}{W}",
    "Creature — Human Warrior",
    "2/2",
    "You may exert this creature as it attacks. When you do, you gain 2 life.",
    "{Q}: Draw a card."
  ]

private def qHasteLord : CardDef :=
  fromOracle [
    "Fervor Test",
    "{2}{R}",
    "Enchantment",
    "Creatures you control have haste."
  ]

private def qDressDown : CardDef :=
  fromOracle [
    "Dress Down Test",
    "{1}{U}",
    "Enchantment",
    "Creatures lose all abilities."
  ]

private def qStifle : CardDef :=
  fromOracle [
    "Stifle Test",
    "{U}",
    "Instant",
    "Counter target activated or triggered ability."
  ]

private def qSplitSecondSpell : CardDef :=
  fromOracle [
    "Sudden Shock Test",
    "{1}{R}",
    "Instant",
    "Split second",
    "This spell deals 2 damage to any target."
  ]

private def qManaDoubler : CardDef :=
  fromOracle [
    "Mana Reflection Test",
    "{4}{G}{G}",
    "Enchantment",
    "If you tap a permanent for mana, it produces twice as much of that mana instead."
  ]

private def qTapManaTrigger : CardDef :=
  fromOracle [
    "Tap Mana Watcher",
    "{2}{G}",
    "Enchantment",
    "Whenever a permanent you control is tapped for mana, you gain 4 life."
  ]

private def qControlMagic : CardDef :=
  fromOracle [
    "Control Magic Test",
    "{2}{U}{U}",
    "Sorcery",
    "Gain control of target creature."
  ]

private def qDetainSpell : CardDef :=
  fromOracle [
    "Inaction Injunction",
    "{1}{U}",
    "Sorcery",
    "Detain target creature an opponent controls. (Until your next turn, that creature can't attack or block and its activated abilities can't be activated.)",
    "Draw a card."
  ]

private def qBear : CardDef :=
  fromOracle [
    "Untap Test Bear",
    "{1}{G}",
    "Creature — Bear",
    "2/2"
  ]

private def qBlueSpell : CardDef :=
  fromOracle [
    "Blue Probe",
    "{U}",
    "Instant",
    "Draw a card."
  ]

private def qColorWordUntap : CardDef :=
  fromOracle [
    "Color Word Untapper",
    "{1}{U}",
    "Creature — Wizard",
    "2/2",
    "{U}, {Q}: Tap target white creature."
  ]

/-! ### Shared Test Helpers -/

private def qEveryColor (g : Game) (p : PlayerId := ⟨0⟩) (n : Nat := 4) : Game :=
  Color.all.foldl (fun g c => withMana g p c n) g

private def qHandSize (g : Game) (p : PlayerId) : Nat :=
  (g.player p).hand.size

private def qInGraveyard (g : Game) (p : PlayerId) (name : String) : Bool :=
  (g.player p).graveyard.any fun id => (g.object! id).name == name

private def qInExile (g : Game) (name : String) : Bool :=
  (g.zoneObjects .exile).any fun o => o.name == name

private def qHasSubstr (hay needle : String) : Bool :=
  (hay.splitOn needle).length > 1

private def qMain : Game :=
  let g := skipTo miniAfterDraw .precombatMain 40
  let g := emptyHand (emptyHand g ⟨0⟩) ⟨1⟩
  let g := addToLibraryTop (addToLibraryTop (addToLibraryTop g qBear ⟨0⟩) qBear ⟨0⟩) qBear ⟨0⟩
  addToLibraryTop (addToLibraryTop g qBear ⟨1⟩) qBear ⟨1⟩

private def qAddPerm (g : Game) (c : CardDef) (ctrl : PlayerId := ⟨0⟩)
    (tapped : Bool := true) (sick : Bool := false) (stun : Nat := 0)
    (hasteCtr : Nat := 0) : Game × ObjectId :=
  let ctrs := (({} : CounterBag).add .stun stun).add .haste hasteCtr
  let g1 := insertObject g c ctrl .battlefield (some ctrl)
    { tapped, summoningSick := sick, counters := ctrs }
  (g1, g1.battlefield.back!.id)

private def qUntapAbIdx? (g : Game) (o : GameObject) : Option Nat :=
  (g.activatedAbilitiesOf o).findIdx? (·.cost.untap)

private def qPassAll (g : Game) : Game :=
  Idle.settle g 30

private def qEquip (g : Game) (gear host : String) (p : PlayerId := ⟨0⟩) : Game :=
  let eqObj := namedPermanent g gear
  let hostObj := namedPermanent g host
  let eqIdx := ((g.activatedAbilitiesOf eqObj).findIdx? (·.isEquip)).get!
  let g := mustApply g p (.activate eqObj.id eqIdx)
  let g := mustApply g p (.target (.permanent hostObj.id))
  let g := match g.pending with | .activateManaAbilities _ => mustApply g p .pay | _ => g
  qPassAll g

private def qPassToPlayer (g : Game) (target : PlayerId) : Nat → Game
  | 0 => g
  | n + 1 =>
    if g.hasPriority target then g
    else if g.pending == .none then qPassToPlayer (mustApply g g.priority .pass) target n
    else g

private def qAdvanceToMainOf (g : Game) (target : PlayerId) : Nat → Game
  | 0 => g
  | n + 1 =>
    let g1 := skipTo (skipTo g .end 80) .precombatMain 80
    if g1.activePlayer == target then g1
    else qAdvanceToMainOf g1 target n

private def qRoundtripOk (c : CardDef) : Bool :=
  parseOracleCard! (renderFullOracle c) == c

private def qStunReplacementSpec (id : ObjectId) (tag : Nat) (ctrl : PlayerId) : ReplacementSpec := {
  id := { kind := .stunCounterUntap, object := some id, effectId := some ⟨tag⟩ }
  source := some id
  controller := some ctrl
  affectedPlayer := ctrl
  kind := .stunCounterUntap id
}

private def qStart3P : Game :=
  let g := skipTo miniThreePlayer .precombatMain 60
  let g := emptyHand (emptyHand (emptyHand g ⟨0⟩) ⟨1⟩) ⟨2⟩
  addToLibraryTop (addToLibraryTop (addToLibraryTop g qBear ⟨0⟩) qBear ⟨1⟩) qBear ⟨2⟩

private def qStart2HG : Game :=
  let g := skipTo miniTwoHeadedGiant .precombatMain 60
  let g := emptyHand (emptyHand (emptyHand (emptyHand g ⟨0⟩) ⟨1⟩) ⟨2⟩) ⟨3⟩
  addToLibraryTop (addToLibraryTop g qBear ⟨0⟩) qBear ⟨1⟩

/-! ### 1. Parser, AST, `HasTextChange`, & Canonical `ToOracle` Round-Trips -/

-- All 18 official black-bordered Gatherer `{Q}` cards parse with `.untapSelf` and round-trip canonically.
#guard
  let official : Array CardDef := #[
    umbralMantle, qCrackleburr, qDuergarMineCaptain, qFarmsteadGleaner, qGilderBairn,
    qHateflayer, qKnacksawClique, qLeechBonder, qMerrowGrimeblotter, qMerrowWavebreakers,
    qOrderOfWhiteclay, qPaleWayfarer, qPatrolSignaler, qPiliPala, qPuresightMerrow,
    qSafeholdSentry, qSilkbindFaerie, qVikyaScorchingStalwart
  ]
  let allRt := official.all qRoundtripOk
  let directUntap : Array CardDef := #[
    qCrackleburr, qDuergarMineCaptain, qFarmsteadGleaner, qGilderBairn,
    qHateflayer, qKnacksawClique, qLeechBonder, qMerrowGrimeblotter, qMerrowWavebreakers,
    qOrderOfWhiteclay, qPaleWayfarer, qPatrolSignaler, qPiliPala, qPuresightMerrow,
    qSafeholdSentry, qSilkbindFaerie, qVikyaScorchingStalwart
  ]
  let allHaveUntap := directUntap.all fun c =>
    c.activatedAbilities.any (fun ab => ab.cost.untap && ab.needsBattlefieldSource)
  let (gP, pId) := qAddPerm qMain qPiliPala ⟨0⟩ (tapped := true) (sick := false)
  let pDefs := gP.manaAbilityDefs (gP.object! pId)
  let piliManaOk :=
    pDefs.size == 1 &&
    pDefs[0]!.untap &&
    !pDefs[0]!.tap &&
    !pDefs[0]!.isPlainTap &&
    !pDefs[0]!.hasUnmodeledCostItem
  let mantleRt := qRoundtripOk umbralMantle
  -- Layer-3 `HasTextChange` changes color words while preserving `{Q}` and `CostItem.untapObjects`.
  let tc : Array TextChange := #[.replaceColorWord .white .black]
  let ab0 := qColorWordUntap.activatedAbilities[0]!
  let abChanged := HasTextChange.applyTextChanges tc ab0
  let abStr := ToOracle.toOracle {} abChanged
  let tcBlueGreen : Array TextChange := #[.replaceColorWord .blue .green]
  let cbUntapAb := (qCrackleburr.activatedAbilities.find? (·.cost.untap)).get!
  let cbChanged := HasTextChange.applyTextChanges tcBlueGreen cbUntapAb
  let cbChangedStr := ToOracle.toOracle {} cbChanged
  let tcOk :=
    HasTextChange.applyTextChanges tc CostItem.untapSelf == CostItem.untapSelf &&
    abChanged.cost.untap &&
    qHasSubstr abStr "black creature" &&
    qHasSubstr abStr "{Q}" &&
    cbChanged.cost.untap &&
    qHasSubstr cbChangedStr "green creatures" &&
    qHasSubstr cbChangedStr "{Q}"
  allRt && allHaveUntap && piliManaOk && mantleRt && tcOk

/-! ### 2. Core CR 107.6 / 701.26b Lifecycle, Triggers, Expiry, & Combat -/

-- Paying `{Q}` untaps immediately as a cost before priority passes; *Stifle* counters the
-- ability while leaving the permanent untapped.
#guard
  let (g0, id) := qAddPerm (qEveryColor qMain ⟨0⟩ 4) qFarmsteadGleaner ⟨0⟩ (tapped := true) (sick := false)
  let g0 := addToHand (qEveryColor g0 ⟨1⟩ 2) qStifle ⟨1⟩
  let idx := (qUntapAbIdx? g0 (g0.object! id)).get!
  let gAct := mustApply (mustApply g0 ⟨0⟩ (.activate id idx)) ⟨0⟩ .pay
  let untappedBeforePriority :=
    !(gAct.object! id).status.tapped &&
    gAct.stack.size == 1 &&
    (gAct.object! id).status.plusOnePlusOne == 0
  -- Normal resolution puts +1/+1 counter on Farmstead Gleaner.
  let gRes := qPassAll gAct
  let resolvedOk :=
    !(gRes.object! id).status.tapped &&
    (gRes.object! id).status.plusOnePlusOne == 1
  -- Countering with *Stifle* leaves Farmstead Gleaner untapped with 0 counters.
  let gP1 := mustApply gAct ⟨0⟩ .pass
  let stifleId := (handCardNamed gP1 ⟨1⟩ "Stifle Test").id
  let stackAbId := gP1.stack.back!.objectId
  let gStifled := qPassAll (mustApply (proposeTargeted gP1 ⟨1⟩ stifleId (.card stackAbId)) ⟨1⟩ .pay)
  let stifledOk :=
    !(gStifled.object! id).status.tapped &&
    (gStifled.object! id).status.plusOnePlusOne == 0
  untappedBeforePriority && resolvedOk && stifledOk

-- Official Gatherer card replays: *Patrol Signaler*, *Silkbind Faerie*, *Hateflayer*,
-- *Order of Whiteclay*, *Leech Bonder*, and *Puresight Merrow*.
#guard
  -- (i) Patrol Signaler creates a 1/1 white Kithkin Soldier token.
  let (gPs0, psId) := qAddPerm (qEveryColor qMain ⟨0⟩ 4) qPatrolSignaler ⟨0⟩ (tapped := true)
  let gPs := qPassAll (mustApply (mustApply gPs0 ⟨0⟩ (.activate psId (qUntapAbIdx? gPs0 (gPs0.object! psId)).get!)) ⟨0⟩ .pay)
  let psOk :=
    !(gPs.object! psId).status.tapped &&
    gPs.battlefield.any (fun o => o.printed.isToken && o.name == "Kithkin Soldier")
  -- (ii) Silkbind Faerie taps target creature.
  let (gSf0, sfId) := qAddPerm (qEveryColor qMain ⟨0⟩ 4) qSilkbindFaerie ⟨0⟩ (tapped := true)
  let (gSf0, bearId) := qAddPerm gSf0 qBear ⟨1⟩ (tapped := false)
  let gSf1 := mustApply gSf0 ⟨0⟩ (.activate sfId (qUntapAbIdx? gSf0 (gSf0.object! sfId)).get!)
  let gSf := qPassAll (mustApply (mustApply gSf1 ⟨0⟩ (.target (.permanent bearId))) ⟨0⟩ .pay)
  let sfOk := !(gSf.object! sfId).status.tapped && (gSf.object! bearId).status.tapped
  -- (iii) Hateflayer deals 5 damage (its power) to opponent.
  let (gHf0, hfId) := qAddPerm (qEveryColor qMain ⟨0⟩ 5) qHateflayer ⟨0⟩ (tapped := true)
  let gHf1 := mustApply gHf0 ⟨0⟩ (.activate hfId (qUntapAbIdx? gHf0 (gHf0.object! hfId)).get!)
  let gHf := qPassAll (mustApply (mustApply gHf1 ⟨0⟩ (.target (.player ⟨1⟩))) ⟨0⟩ .pay)
  let hfOk := !(gHf.object! hfId).status.tapped && (gHf.player ⟨1⟩).life == 15
  -- (iv) Order of Whiteclay returns a creature card with MV ≤ 3 from graveyard to battlefield.
  let (gOw0, owId) := qAddPerm (addToGraveyard (qEveryColor qMain ⟨0⟩ 5) qBear ⟨0⟩) qOrderOfWhiteclay ⟨0⟩ (tapped := true)
  let gyBearId := (namedGraveyardCard gOw0 ⟨0⟩ "Untap Test Bear").id
  let gOw1 := mustApply gOw0 ⟨0⟩ (.activate owId (qUntapAbIdx? gOw0 (gOw0.object! owId)).get!)
  let gOw := qPassAll (mustApply (mustApply gOw1 ⟨0⟩ (.target (.card gyBearId))) ⟨0⟩ .pay)
  let owOk := !(gOw.object! owId).status.tapped && onBattlefield gOw "Untap Test Bear"
  -- (v) Leech Bonder moves a -1/-1 counter onto another creature.
  let gLb0 := insertObject (qEveryColor qMain ⟨0⟩ 4) qLeechBonder ⟨0⟩ .battlefield (some ⟨0⟩)
    { tapped := true, summoningSick := false, counters := ({} : CounterBag).add .minusOneMinusOne 2 }
  let lbId := gLb0.battlefield.back!.id
  let (gLb0, tgtBearId) := qAddPerm gLb0 qBear ⟨1⟩ (tapped := false)
  let gLb1 := mustApply gLb0 ⟨0⟩ (.activate lbId (qUntapAbIdx? gLb0 (gLb0.object! lbId)).get!)
  let gLb2 := mustApply (mustApply gLb1 ⟨0⟩ (.target (.permanent lbId))) ⟨0⟩ (.target (.permanent tgtBearId))
  let gLb := qPassAll (mustApply gLb2 ⟨0⟩ .pay)
  let lbOk :=
    !(gLb.object! lbId).status.tapped &&
    (gLb.object! lbId).status.minusOneMinusOne == 1 &&
    (gLb.object! tgtBearId).status.minusOneMinusOne == 1
  -- (vi) Puresight Merrow looks at the top card of library and exiles it when accepted.
  let (gPm0, pmId) := qAddPerm (qEveryColor qMain ⟨0⟩ 3) qPuresightMerrow ⟨0⟩ (tapped := true)
  let gPm1 := mustApply (mustApply gPm0 ⟨0⟩ (.activate pmId (qUntapAbIdx? gPm0 (gPm0.object! pmId)).get!)) ⟨0⟩ .pay
  let gPm2 := mustApply (mustApply gPm1 ⟨0⟩ .pass) ⟨1⟩ .pass
  let gPm := qPassAll (mustApply gPm2 ⟨0⟩ .accept)
  let pmOk := !(gPm.object! pmId).status.tapped && qInExile gPm "Untap Test Bear"
  psOk && sfOk && hfOk && owOk && lbOk && pmOk

-- CR 107.6 / 701.26b / 118.3 / 113.6 guards: already-untapped rejected, duplicate `{Q}` rejected,
-- and non-battlefield `{Q}` (hand / graveyard) rejected.
#guard
  let (gUnt, uId) := qAddPerm qMain qFreeUntapDrawer ⟨0⟩ (tapped := false) (sick := false)
  let uIdx := (qUntapAbIdx? gUnt (gUnt.object! uId)).get!
  let (gDup, dId) := qAddPerm qMain qDoubleUntapCard ⟨0⟩ (tapped := true) (sick := false)
  let dIdx := (qUntapAbIdx? gDup (gDup.object! dId)).get!
  let gHand := addToHand qMain qHandUntapBad ⟨0⟩
  let hObj := handCardNamed gHand ⟨0⟩ "Hand Untap Bad Test"
  let hIdx := (qUntapAbIdx? gHand hObj).get!
  let gGy := addToGraveyard qMain qGyUntapBad ⟨0⟩
  let gyObj := namedGraveyardCard gGy ⟨0⟩ "Graveyard Untap Bad Test"
  let gyIdx := (qUntapAbIdx? gGy gyObj).get!
  !(gUnt.activateAbility ⟨0⟩ uId uIdx).isOk &&
  !gUnt.canActivate ⟨0⟩ (gUnt.object! uId) (gUnt.activatedAbilitiesOf (gUnt.object! uId))[uIdx]! (some uIdx) &&
  !(gDup.activateAbility ⟨0⟩ dId dIdx).isOk &&
  !(gHand.activateAbility ⟨0⟩ hObj.id hIdx).isOk &&
  !(gGy.activateAbility ⟨0⟩ gyObj.id gyIdx).isOk

-- CR 603.2e `"becomes untapped"` triggers, `.whileTapped` expiry, attacking creature staying in
-- combat after `{Q}`, `hostSkipsUntapStep` & Exert allowing `{Q}`, and `hostCantBecomeUntapped`
-- blocking `{Q}`.
#guard
  -- (i) "becomes untapped" trigger fires on `{Q}` payment.
  let (gTr0, drId) := qAddPerm (addPermanent qMain qUntapTriggerWatcher ⟨0⟩ ⟨0⟩) qFreeUntapDrawer ⟨0⟩ (tapped := true)
  let gTr := qPassAll (mustApply gTr0 ⟨0⟩ (.activate drId (qUntapAbIdx? gTr0 (gTr0.object! drId)).get!))
  let triggerOk := (gTr.player ⟨0⟩).life == 23 && qHandSize gTr ⟨0⟩ == 1
  -- (ii) `.whileTapped` effect expires immediately when `{Q}` untaps the source.
  let (gWt0, wtId) := qAddPerm qMain qWhileTappedLock ⟨0⟩ (tapped := false)
  let (gWt0, oppBearId) := qAddPerm gWt0 qBear ⟨1⟩ (tapped := false)
  let tapIdx := ((gWt0.activatedAbilitiesOf (gWt0.object! wtId)).findIdx? (·.cost.tap)).get!
  let gWt1 := qPassAll (mustApply (mustApply gWt0 ⟨0⟩ (.activate wtId tapIdx)) ⟨0⟩ (.target (.permanent oppBearId)))
  let debuffedWhileTapped := gWt1.power (gWt1.object! oppBearId) == 0 && (gWt1.object! wtId).status.tapped
  let qIdx := (qUntapAbIdx? gWt1 (gWt1.object! wtId)).get!
  let gWt2 := mustApply gWt1 ⟨0⟩ (.activate wtId qIdx)
  let expiredOnCostUntap := gWt2.power (gWt2.object! oppBearId) == 2 && !(gWt2.object! wtId).status.tapped
  -- (iii) Attacking creature tapped from declaring attackers can pay `{Q}` and stays attacking!
  let (gAtk0, atkId) := qAddPerm qMain qHasteUntapDrawer ⟨0⟩ (tapped := false) (sick := false)
  let gAtk1 := skipToPending gAtk0 .declareAttackers 40
  let gAtk2 := mustApply gAtk1 ⟨0⟩ (.declareAttackers #[atkId])
  let atkQIdx := (qUntapAbIdx? gAtk2 (gAtk2.object! atkId)).get!
  let gAtk3 := qPassAll (mustApply gAtk2 ⟨0⟩ (.activate atkId atkQIdx))
  let stillAttacking :=
    !(gAtk3.object! atkId).status.tapped &&
    (gAtk3.object! atkId).status.attacking &&
    qHandSize gAtk3 ⟨0⟩ == 1
  let gAtkDmg := skipTo gAtk3 .postcombatMain 40
  let dealtCombatDmg := (gAtkDmg.player ⟨1⟩).life == 18
  -- (iv) Exerted creature can still untap via `{Q}` (exert only restricts controller's next untap step).
  let gEx0 := insertObject qMain qExertAttacker ⟨0⟩ .battlefield (some ⟨0⟩)
    { tapped := true, summoningSick := false, exertedUntilNextUntapOf := #[⟨0⟩] }
  let exId := gEx0.battlefield.back!.id
  let exQIdx := (qUntapAbIdx? gEx0 (gEx0.object! exId)).get!
  let gEx := qPassAll (mustApply gEx0 ⟨0⟩ (.activate exId exQIdx))
  let exertAllowsQ := !(gEx.object! exId).status.tapped && qHandSize gEx ⟨0⟩ == 1
  -- (v) `hostCantBecomeUntapped` blocks `{Q}` (CR 101.2).
  let (gLock0, lockId) := qAddPerm qMain qFreeUntapDrawer ⟨0⟩ (tapped := true)
  let gLock0 := addAttachedAura gLock0 qCantUntapAura (gLock0.object! lockId) ⟨1⟩ ⟨1⟩
  let lockIdx := (qUntapAbIdx? gLock0 (gLock0.object! lockId)).get!
  let cantUntapBlocks := !(gLock0.activateAbility ⟨0⟩ lockId lockIdx).isOk
  triggerOk && debuffedWhileTapped && expiredOnCostUntap &&
    stillAttacking && dealtCombatDmg && exertAllowsQ && cantUntapBlocks

/-! ### 3. Summoning Sickness & Haste (CR 302.6 / 602.5a / 702.10c / 609.4 / 122.1b) -/

-- Summoning sickness blocks regular `{Q}` and *Pili-Pala* `{Q}` mana ability; printed Haste,
-- Layer-6 Haste, Haste counter (CR 122.1b), and *Thousand-Year Elixir* (CR 609.4) bypass it;
-- losing Haste (*Dress Down*) re-imposes it; noncreature artifacts are unaffected; Layer-2
-- control theft re-applies it; turn start clears it.
#guard
  -- (i) Sick regular `{Q}` and sick *Pili-Pala* `{Q}` mana ability both rejected.
  let (gSickReg, srId) := qAddPerm qMain qFreeUntapDrawer ⟨0⟩ (tapped := true) (sick := true)
  let srIdx := (qUntapAbIdx? gSickReg (gSickReg.object! srId)).get!
  let (gSickPili, spId) := qAddPerm (qEveryColor qMain ⟨0⟩ 2) qPiliPala ⟨0⟩ (tapped := true) (sick := true)
  let sickBlocked :=
    !(gSickReg.activateAbility ⟨0⟩ srId srIdx).isOk &&
    !(gSickPili.activateManaAbility ⟨0⟩ spId 0 #[.colored .blue]).isOk
  -- (ii) Printed Haste bypasses summoning sickness for `{Q}`.
  let (gPrintedH, phId) := qAddPerm qMain qHasteUntapDrawer ⟨0⟩ (tapped := true) (sick := true)
  let gPrintedHRes := qPassAll (mustApply gPrintedH ⟨0⟩ (.activate phId (qUntapAbIdx? gPrintedH (gPrintedH.object! phId)).get!))
  let printedHasteOk := !(gPrintedHRes.object! phId).status.tapped && qHandSize gPrintedHRes ⟨0⟩ == 1
  -- (iii) Layer-6 static Haste grant bypasses summoning sickness for both regular `{Q}` and *Pili-Pala*.
  let gL6Reg := addPermanent gSickReg qHasteLord ⟨0⟩ ⟨0⟩
  let gL6RegRes := qPassAll (mustApply gL6Reg ⟨0⟩ (.activate srId srIdx))
  let gL6Pili := addPermanent gSickPili qHasteLord ⟨0⟩ ⟨0⟩
  let gL6PiliRes := mustApply gL6Pili ⟨0⟩ (.activateManaAbility spId 0 #[.colored .blue])
  let l6HasteOk :=
    !(gL6RegRes.object! srId).status.tapped &&
    !(gL6PiliRes.object! spId).status.tapped &&
    (gL6PiliRes.player ⟨0⟩).manaPool.blue == 3
  -- (iv) Haste counter (CR 122.1b) bypasses summoning sickness for both regular `{Q}` and *Pili-Pala*.
  let (gCtrReg, crId) := qAddPerm qMain qFreeUntapDrawer ⟨0⟩ (tapped := true) (sick := true) (hasteCtr := 1)
  let gCtrRegRes := qPassAll (mustApply gCtrReg ⟨0⟩ (.activate crId (qUntapAbIdx? gCtrReg (gCtrReg.object! crId)).get!))
  let (gCtrPili, cpId) := qAddPerm (qEveryColor qMain ⟨0⟩ 2) qPiliPala ⟨0⟩ (tapped := true) (sick := true) (hasteCtr := 1)
  let gCtrPiliRes := mustApply gCtrPili ⟨0⟩ (.activateManaAbility cpId 0 #[.colored .red])
  let hasteCounterOk :=
    !(gCtrRegRes.object! crId).status.tapped &&
    !(gCtrPiliRes.object! cpId).status.tapped &&
    (gCtrPiliRes.player ⟨0⟩).manaPool.red == 3
  -- (v) *Thousand-Year Elixir* (`activatesAsThoughHaste`, CR 609.4) bypasses summoning sickness for both!
  let gElixReg := addPermanent gSickReg thousandYearElixir ⟨0⟩ ⟨0⟩
  let gElixRegRes := qPassAll (mustApply gElixReg ⟨0⟩ (.activate srId srIdx))
  let gElixPili := addPermanent gSickPili thousandYearElixir ⟨0⟩ ⟨0⟩
  let gElixPiliRes := mustApply gElixPili ⟨0⟩ (.activateManaAbility spId 0 #[.colored .green])
  let elixirOk :=
    !(gElixRegRes.object! srId).status.tapped &&
    !(gElixPiliRes.object! spId).status.tapped &&
    (gElixPiliRes.player ⟨0⟩).manaPool.green == 3
  -- (vi) Losing Haste (*Dress Down*) removes Haste and abilities.
  let gNoHaste := insertObject (addPermanent qMain qDressDown ⟨1⟩ ⟨1⟩) qHasteUntapDrawer ⟨0⟩ .battlefield (some ⟨0⟩)
    { tapped := true, summoningSick := true }
  let nhId := gNoHaste.battlefield.back!.id
  let lostHasteBlocked := (gNoHaste.activatedAbilitiesOf (gNoHaste.object! nhId)).isEmpty
  -- (vii) Noncreature artifact with `{Q}` ignores summoning sickness on entry turn (CR 302.6).
  let (gArt, artId) := qAddPerm qMain qNoncreatureRelic ⟨0⟩ (tapped := true) (sick := true)
  let gArtRes := qPassAll (mustApply gArt ⟨0⟩ (.activate artId (qUntapAbIdx? gArt (gArt.object! artId)).get!))
  let noncreatureOk := !(gArtRes.object! artId).status.tapped && qHandSize gArtRes ⟨0⟩ == 1
  -- (viii) Layer-2 control theft sets summoning sickness, blocking `{Q}` without Haste (and allowed with Haste).
  let (gStolen0, stId) := qAddPerm (qEveryColor qMain ⟨0⟩ 4) qFreeUntapDrawer ⟨1⟩ (tapped := true) (sick := false)
  let gStolen0 := addToHand gStolen0 qControlMagic ⟨0⟩
  let cmId := (handCardNamed gStolen0 ⟨0⟩ "Control Magic Test").id
  let gStolen1 := qPassAll (mustApply (proposeTargeted gStolen0 ⟨0⟩ cmId (.permanent stId)) ⟨0⟩ .pay)
  let stIdx := (qUntapAbIdx? gStolen1 (gStolen1.object! stId)).get!
  let gStolenHaste := addPermanent gStolen1 qHasteLord ⟨0⟩ ⟨0⟩
  let gStolenHasteRes := qPassAll (mustApply gStolenHaste ⟨0⟩ (.activate stId stIdx))
  let theftOk :=
    (gStolen1.object! stId).status.summoningSick &&
    !(gStolen1.activateAbility ⟨0⟩ stId stIdx).isOk &&
    !(gStolenHasteRes.object! stId).status.tapped &&
    qHandSize gStolenHasteRes ⟨0⟩ == 1
  -- (ix) Next controller's turn clears summoning sickness so `{Q}` works.
  let (gTurn0, tId) := qAddPerm (qEveryColor qMain ⟨0⟩ 4) qFarmsteadGleaner ⟨0⟩ (tapped := true) (sick := true)
  let gTurn1 := skipTo (skipTo gTurn0 .end 40) .precombatMain 60
  let gTurn2 := skipTo (skipTo gTurn1 .end 40) .precombatMain 60
  let gTurn2 := qEveryColor gTurn2 ⟨0⟩ 4
  let tIdx := (qUntapAbIdx? gTurn2 (gTurn2.object! tId)).get!
  let gTurn3 := qPassAll (mustApply (mustApply gTurn2 ⟨0⟩ (.activate tId tIdx)) ⟨0⟩ .pay)
  let nextTurnOk :=
    gTurn2.activePlayer == ⟨0⟩ &&
    !(gTurn3.object! tId).status.tapped &&
    (gTurn3.object! tId).status.plusOnePlusOne == 1
  sickBlocked && printedHasteOk && l6HasteOk && hasteCounterOk &&
    elixirOk && lostHasteBlocked && noncreatureOk && theftOk && nextTurnOk

/-! ### 4. Stun Counters (CR 122.1d / 118.11) & *Fear of Sleep Paralysis* (Ruling 9202) -/

-- Paying `{Q}` with a stun counter removes a stun counter instead of untapping (regular & mana),
-- keeps the permanent tapped, does NOT fire `"becomes untapped"` triggers, still pays the cost
-- (CR 118.11), and lets a second `{Q}` activation untap it.
#guard
  -- (i) Regular `{Q}` with 1 stun counter + `"becomes untapped"` watcher.
  let (gReg0, rId) := qAddPerm (addPermanent qMain qUntapTriggerWatcher ⟨0⟩ ⟨0⟩)
    qFreeUntapDrawer ⟨0⟩ (tapped := true) (sick := false) (stun := 1)
  let rIdx := (qUntapAbIdx? gReg0 (gReg0.object! rId)).get!
  let gReg1 := qPassAll (mustApply gReg0 ⟨0⟩ (.activate rId rIdx))
  let firstStunOk :=
    (gReg1.object! rId).status.tapped &&
    (gReg1.object! rId).status.stun == 0 &&
    qHandSize gReg1 ⟨0⟩ == 1 &&
    (gReg1.player ⟨0⟩).life == 20
  let gReg2 := qPassAll (mustApply gReg1 ⟨0⟩ (.activate rId rIdx))
  let secondUntapOk :=
    !(gReg2.object! rId).status.tapped &&
    qHandSize gReg2 ⟨0⟩ == 2 &&
    (gReg2.player ⟨0⟩).life == 23
  -- (ii) *Pili-Pala* `{2}, {Q}` mana ability with 1 stun counter removes stun counter, stays tapped,
  -- adds mana, and can be activated a second time to untap!
  let (gP0, pId) := qAddPerm (qEveryColor qMain ⟨0⟩ 4) qPiliPala ⟨0⟩ (tapped := true) (sick := false) (stun := 1)
  let gP1 := mustApply gP0 ⟨0⟩ (.activateManaAbility pId 0 #[.colored .blue])
  let piliFirstOk :=
    (gP1.object! pId).status.tapped &&
    (gP1.object! pId).status.stun == 0 &&
    (gP1.player ⟨0⟩).manaPool.blue == 5
  let gP2 := mustApply gP1 ⟨0⟩ (.activateManaAbility pId 0 #[.colored .red])
  let piliSecondOk :=
    !(gP2.object! pId).status.tapped &&
    (gP2.player ⟨0⟩).manaPool.red == 5
  firstStunOk && secondUntapOk && piliFirstOk && piliSecondOk

-- Ruling 9202 (*Fear of Sleep Paralysis*): while opponent controls *Fear of Sleep Paralysis*,
-- a tapped permanent with a stun counter CANNOT pay `{Q}` (regular or *Pili-Pala*); removing
-- *Fear of Sleep Paralysis* unlocks `{Q}` immediately.
#guard
  let gBase := addPermanent (qEveryColor qMain ⟨0⟩ 4) fearOfSleepParalysis ⟨1⟩ ⟨1⟩
  let (g0, drId) := qAddPerm gBase qFreeUntapDrawer ⟨0⟩ (tapped := true) (sick := false) (stun := 1)
  let (g0, pId) := qAddPerm g0 qPiliPala ⟨0⟩ (tapped := true) (sick := false) (stun := 1)
  let drIdx := (qUntapAbIdx? g0 (g0.object! drId)).get!
  let lockedBoth :=
    !(g0.activateAbility ⟨0⟩ drId drIdx).isOk &&
    !(g0.activateManaAbility ⟨0⟩ pId 0 #[.colored .blue]).isOk
  -- Remove Fear of Sleep Paralysis from the battlefield -> both `{Q}` abilities work again.
  let fearId := (namedPermanent g0 "Fear of Sleep Paralysis").id
  let gUn := g0.destroyPermanent (g0.object! fearId)
  let gUn1 := qPassAll (mustApply gUn ⟨0⟩ (.activate drId drIdx))
  let gUn2 := mustApply gUn1 ⟨0⟩ (.activateManaAbility pId 0 #[.colored .blue])
  let unlockedBoth :=
    (gUn2.object! drId).status.tapped &&
    (gUn2.object! drId).status.stun == 0 &&
    qHandSize gUn2 ⟨0⟩ == 1 &&
    (gUn2.object! pId).status.tapped &&
    (gUn2.object! pId).status.stun == 0 &&
    (gUn2.player ⟨0⟩).manaPool.blue == 5
  lockedBoth && unlockedBoth

-- Competing CR 616.1 `.stunCounterUntap` replacement effects pause on `Pending.chooseReplacement`
-- during `{Q}` cost payment and resume cleanly for BOTH regular `{Q}` and *Pili-Pala* mana `{Q}`!
#guard
  -- (i) Regular `{Q}` activation pauses on `Pending.chooseReplacement` and resumes to resolve!
  let (gReg0, drId) := qAddPerm qMain qFreeUntapDrawer ⟨0⟩ (tapped := true) (sick := false) (stun := 1)
  let gReg0 := gReg0.createEffect (.replacement (qStunReplacementSpec drId 9001 ⟨0⟩) .indefinite)
  let drIdx := (qUntapAbIdx? gReg0 (gReg0.object! drId)).get!
  let gRegPause := mustApply gReg0 ⟨0⟩ (.activate drId drIdx)
  let (regPaused, regPick) :=
    match gRegPause.pending with
    | .chooseReplacement ⟨0⟩ cs => (cs.size == 2, cs[0]!)
    | _ => (false, default)
  let gRegDone := qPassAll (mustApply gRegPause ⟨0⟩ (.chooseReplacement regPick))
  let regResumedOk :=
    gRegDone.hasPriority ⟨0⟩ &&
    gRegDone.stack.isEmpty &&
    (gRegDone.object! drId).status.tapped &&
    (gRegDone.object! drId).status.stun == 0 &&
    qHandSize gRegDone ⟨0⟩ == 1
  -- (ii) *Pili-Pala* `{2}, {Q}` mana ability pauses on `Pending.chooseReplacement` and resumes to add mana!
  let (gP0, pId) := qAddPerm (qEveryColor qMain ⟨0⟩ 4) qPiliPala ⟨0⟩ (tapped := true) (sick := false) (stun := 1)
  let gP0 := gP0.createEffect (.replacement (qStunReplacementSpec pId 9002 ⟨0⟩) .indefinite)
  let gPPause := mustApply gP0 ⟨0⟩ (.activateManaAbility pId 0 #[.colored .blue])
  let (pPaused, pPick) :=
    match gPPause.pending with
    | .chooseReplacement ⟨0⟩ cs => (cs.size == 2, cs[0]!)
    | _ => (false, default)
  let gPDone := mustApply gPPause ⟨0⟩ (.chooseReplacement pPick)
  let pResumedOk :=
    gPDone.hasPriority ⟨0⟩ &&
    gPDone.stack.isEmpty &&
    (gPDone.object! pId).status.tapped &&
    (gPDone.object! pId).status.stun == 0 &&
    (gPDone.player ⟨0⟩).manaPool.blue == 5
  regPaused && regResumedOk && pPaused && pResumedOk

/-! ### 5. `{Q}` Mana Abilities (*Pili-Pala*, CR 605.1a / 605.3 / 106.12) & Proposals -/

-- *Pili-Pala* resolves stacklessly at priority, during CR 601.2g spell-payment windows, and under
-- Split Second (CR 702.61b); CR 106.12 non-tap-for-mana (no doubler / no tap-for-mana trigger);
-- Detain (CR 701.35a) locks `{Q}`; `hasUsableNonPlainManaAbility` reflects *Pili-Pala*.
#guard
  -- (i) Stackless priority activation + `hasUsableNonPlainManaAbility` + CR 106.12 non-tap-for-mana.
  let gBase := addPermanent (addPermanent qMain qManaDoubler ⟨0⟩ ⟨0⟩) qTapManaTrigger ⟨0⟩ ⟨0⟩
  let gBase := addForests gBase ⟨0⟩ 2
  let (g0, pId) := qAddPerm gBase qPiliPala ⟨0⟩ (tapped := true) (sick := false)
  let usableTapped := g0.hasUsableNonPlainManaAbility ⟨0⟩
  let gTap2Raw := tapNextMana (tapNextMana g0 ⟨0⟩) ⟨0⟩
  let gTap2 := qPassAll gTap2Raw
  let lifeBeforePili := (gTap2.player ⟨0⟩).life
  let gAfterPili := mustApply gTap2 ⟨0⟩ (.activateManaAbility pId 0 #[.colored .blue])
  let stacklessAnd106_12Ok :=
    usableTapped &&
    gTap2Raw.stack.size == 2 && -- Tapping the 2 Forests DOES trigger Tap Mana Watcher (CR 106.12a / 605.1b)!
    lifeBeforePili == (g0.player ⟨0⟩).life + 8 &&
    gAfterPili.stack.isEmpty &&
    !(gAfterPili.object! pId).status.tapped &&
    (gAfterPili.player ⟨0⟩).manaPool.blue == 1 &&  -- NOT doubled by Mana Reflection (CR 106.12b)!
    (gAfterPili.player ⟨0⟩).life == lifeBeforePili && -- NOT triggering Tap Mana Watcher (CR 106.12a)!
    !gAfterPili.hasUsableNonPlainManaAbility ⟨0⟩
  -- (ii) CR 601.2g spell-payment window: cast `{U}` spell using 2 Forests + tapped *Pili-Pala*!
  let gCast0 := addToHand (addForests qMain ⟨0⟩ 2) qBlueSpell ⟨0⟩
  let (gCast0, cpId) := qAddPerm gCast0 qPiliPala ⟨0⟩ (tapped := true) (sick := false)
  let spellId := (handCardNamed gCast0 ⟨0⟩ "Blue Probe").id
  let gCast1 := mustApply gCast0 ⟨0⟩ (.cast spellId)
  let gCast2 := tapNextMana (tapNextMana gCast1 ⟨0⟩) ⟨0⟩
  let gCast3 := mustApply gCast2 ⟨0⟩ (.activateManaAbility cpId 0 #[.colored .blue])
  let gCastDone := qPassAll (mustApply gCast3 ⟨0⟩ .pay)
  let castWindowOk :=
    !(gCastDone.object! cpId).status.tapped &&
    qHandSize gCastDone ⟨0⟩ == 1 &&
    qInGraveyard gCastDone ⟨0⟩ "Blue Probe"
  -- (iii) Split Second (CR 702.61b): regular `{Q}` blocked, *Pili-Pala* `{Q}` mana ability allowed!
  let gSs0 := addToHand (qEveryColor qMain ⟨0⟩ 4) qSplitSecondSpell ⟨0⟩
  let (gSs0, ssDrId) := qAddPerm gSs0 qFreeUntapDrawer ⟨0⟩ (tapped := true) (sick := false)
  let (gSs0, ssPId) := qAddPerm gSs0 qPiliPala ⟨0⟩ (tapped := true) (sick := false)
  let ssSpellId := (handCardNamed gSs0 ⟨0⟩ "Sudden Shock Test").id
  let gSs1 := mustApply (proposeTargeted gSs0 ⟨0⟩ ssSpellId (.player ⟨1⟩)) ⟨0⟩ .pay
  let ssDrIdx := (qUntapAbIdx? gSs1 (gSs1.object! ssDrId)).get!
  let ssWhiteBefore := (gSs1.player ⟨0⟩).manaPool.white
  let gSs2 := mustApply gSs1 ⟨0⟩ (.activateManaAbility ssPId 0 #[.colored .white])
  let splitSecondOk :=
    !(gSs1.activateAbility ⟨0⟩ ssDrId ssDrIdx).isOk &&
    !(gSs2.object! ssPId).status.tapped &&
    gSs2.stack.size == gSs1.stack.size &&
    (gSs2.player ⟨0⟩).manaPool.total == (gSs1.player ⟨0⟩).manaPool.total - 1 &&
    ((gSs2.player ⟨0⟩).manaPool.white == ssWhiteBefore - 1 ||
      (gSs2.player ⟨0⟩).manaPool.white == ssWhiteBefore + 1)
  -- (iv) Detain (CR 701.35a) blocks *Pili-Pala* `{Q}` mana ability!
  let (gDet0, detPId) := qAddPerm (qEveryColor qMain ⟨1⟩ 4) qPiliPala ⟨1⟩ (tapped := true) (sick := false)
  let gDet0 := addToHand (qEveryColor gDet0 ⟨0⟩ 4) qDetainSpell ⟨0⟩
  let detSpellId := (handCardNamed gDet0 ⟨0⟩ "Inaction Injunction").id
  let gDet1 := qPassAll (mustApply (proposeTargeted gDet0 ⟨0⟩ detSpellId (.permanent detPId)) ⟨0⟩ .pay)
  let gDetP1 := mustApply gDet1 ⟨0⟩ .pass
  let detainBlocksQ := !(gDetP1.activateManaAbility ⟨1⟩ detPId 0 #[.colored .blue]).isOk
  stacklessAnd106_12Ok && castWindowOk && splitSecondOk && detainBlocksQ

-- CR 601.2g–h *Umbral Mantle* + *Pili-Pala* `{Q}` proposal reservation & CR 734.1 reversal:
-- - With 0 stun counters: activating *Pili-Pala*'s `{2}, {Q}` mana ability during *Umbral Mantle*'s
--   `{3}, {Q}` proposal is REJECTED (because *Pili-Pala* is reserved for `{Q}`).
-- - With 1 stun counter: activating *Pili-Pala*'s `{2}, {Q}` mana ability IS ALLOWED (removes the
--   stun counter, leaving *Pili-Pala* tapped to pay *Umbral Mantle*'s `{Q}` and get +2/+2!).
-- - Reversing an unpayable *Umbral Mantle* proposal cleanly unwinds *Pili-Pala*'s untap/stun state.
#guard
  let setupMantleOnPili (stun : Nat) (extraMana : Nat) : Game × ObjectId × Nat :=
    let g0 := addPermanent qMain umbralMantle ⟨0⟩ ⟨0⟩
    let (g0, pId) := qAddPerm g0 qPiliPala ⟨0⟩ (tapped := false) (sick := false) (stun := stun)
    let g0 := qEquip g0 "Umbral Mantle" "Pili-Pala"
    let g0 := g0.becomeTapped (g0.object! pId)
    let g0 := withMana g0 ⟨0⟩ .green extraMana
    let mantleQIdx :=
      ((g0.activatedAbilitiesOf (g0.object! pId)).findIdx? (fun ab =>
        ab.cost.untap && !Game.isManaActivation ab)).get!
    (g0, pId, mantleQIdx)
  -- (i) 0 stun counters: Pili-Pala's `{2}, {Q}` mana ability rejected during Umbral Mantle's `{3}, {Q}`!
  let (g0Stun, p0Id, m0Idx) := setupMantleOnPili 0 2
  let g0Prop := mustApply g0Stun ⟨0⟩ (.activate p0Id m0Idx)
  let reservedBlocked := !(g0Prop.activateManaAbility ⟨0⟩ p0Id 0 #[.colored .blue]).isOk
  -- CR 734.1 reversal on insufficient mana ({2} < {3}) leaves Pili-Pala tapped & stack empty!
  let g0Rev := mustApply g0Prop ⟨0⟩ .pay
  let reversalOk :=
    g0Rev.pending == .none &&
    g0Rev.stack.isEmpty &&
    (g0Rev.object! p0Id).status.tapped &&
    (g0Rev.player ⟨0⟩).manaPool.total == 2
  -- (ii) 1 stun counter + {4} green: pay {2} + remove stun via Pili-Pala -> +1 blue -> pay {3} + untap
  -- for Umbral Mantle -> Pili-Pala ends untapped, 0 stun counters, 3/3!
  let (g1Stun, p1Id, m1Idx) := setupMantleOnPili 1 4
  let g1Prop := mustApply g1Stun ⟨0⟩ (.activate p1Id m1Idx)
  let g1Mana := mustApply g1Prop ⟨0⟩ (.activateManaAbility p1Id 0 #[.colored .blue])
  let afterPiliStillTapped :=
    (g1Mana.object! p1Id).status.tapped &&
    (g1Mana.object! p1Id).status.stun == 0 &&
    (g1Mana.player ⟨0⟩).manaPool.blue == 1
  let g1Res := qPassAll (mustApply g1Mana ⟨0⟩ .pay)
  let stunReserveChainOk :=
    !(g1Res.object! p1Id).status.tapped &&
    g1Res.power (g1Res.object! p1Id) == 3 &&
    g1Res.toughness (g1Res.object! p1Id) == 3
  -- (iii) CR 734.1 reversal after activating Pili-Pala's stun-counter `{Q}` during an unpayable
  -- Umbral Mantle proposal restores Pili-Pala's stun counter & mana pool!
  let (gRevStun0, pRId, mRIdx) := setupMantleOnPili 1 2
  let gRevStun1 := mustApply gRevStun0 ⟨0⟩ (.activate pRId mRIdx)
  let gRevStun2 := mustApply gRevStun1 ⟨0⟩ (.activateManaAbility pRId 0 #[.colored .blue])
  let gRevStun3 := mustApply gRevStun2 ⟨0⟩ .pay -- only {1} in pool < {3} -> reverses!
  let stunReversalOk :=
    gRevStun3.pending == .none &&
    gRevStun3.stack.isEmpty &&
    (gRevStun3.object! pRId).status.tapped &&
    (gRevStun3.object! pRId).status.stun == 1 &&
    (gRevStun3.player ⟨0⟩).manaPool.total == 2
  reservedBlocked && reversalOk && afterPiliStillTapped && stunReserveChainOk && stunReversalOk

/-! ### 6. Compound Costs (CR 601.2h), Layer 6, Multiplayer (3P FFA & 2HG), `Agent.choose`, & Replay -/

-- *Umbral Mantle* Equipment grant + *Dress Down* Layer-6 removal, `{Q}` + self-sacrifice,
-- `{Q}` + `"Sacrifice a creature"` choosing self, and combined `{T}, {Q}:` across all 4
-- `(tapped × stun)` cases.
#guard
  -- (i) *Umbral Mantle* grants `{3}, {Q}: +2/+2`, removed by *Dress Down*.
  let gUm0 := addPermanent (qEveryColor qMain ⟨0⟩ 4) umbralMantle ⟨0⟩ ⟨0⟩
  let (gUm0, bId) := qAddPerm gUm0 qBear ⟨0⟩ (tapped := false) (sick := false)
  let gUm0 := qEquip gUm0 "Umbral Mantle" "Untap Test Bear"
  let gUm0 := gUm0.becomeTapped (gUm0.object! bId)
  let umIdx := (qUntapAbIdx? gUm0 (gUm0.object! bId)).get!
  let gUmRes := qPassAll (mustApply (mustApply gUm0 ⟨0⟩ (.activate bId umIdx)) ⟨0⟩ .pay)
  let gUmDd := addPermanent gUm0 qDressDown ⟨1⟩ ⟨1⟩
  let mantleAndDressDownOk :=
    !(gUmRes.object! bId).status.tapped &&
    gUmRes.power (gUmRes.object! bId) == 4 &&
    gUmRes.toughness (gUmRes.object! bId) == 4 &&
    (gUmDd.activatedAbilitiesOf (gUmDd.object! bId)).isEmpty
  -- (ii) `{Q}, Sacrifice this creature: Draw a card.` untaps before self-sacrifice (CR 601.2h)
  -- and fires `"becomes untapped"` trigger!
  let (gSacS0, ssId) := qAddPerm (addPermanent qMain qUntapTriggerWatcher ⟨0⟩ ⟨0⟩)
    qUntapSacSelf ⟨0⟩ (tapped := true) (sick := false)
  let gSacS := qPassAll (mustApply gSacS0 ⟨0⟩ (.activate ssId (qUntapAbIdx? gSacS0 (gSacS0.object! ssId)).get!))
  let sacSelfOk :=
    qInGraveyard gSacS ⟨0⟩ "Untap Sac Self Test" &&
    qHandSize gSacS ⟨0⟩ == 1 &&
    (gSacS.player ⟨0⟩).life == 23
  -- (iii) `{Q}, Sacrifice a creature: Draw a card.` choosing self untaps first then sacrifices self!
  let (gSacA0, saId) := qAddPerm (addPermanent qMain qUntapTriggerWatcher ⟨0⟩ ⟨0⟩)
    qUntapSacACreature ⟨0⟩ (tapped := true) (sick := false)
  let gSacA1 := mustApply gSacA0 ⟨0⟩ (.activate saId (qUntapAbIdx? gSacA0 (gSacA0.object! saId)).get!)
  let gSacA := qPassAll (mustApply gSacA1 ⟨0⟩ (.choosePermanents #[saId]))
  let sacAnySelfOk :=
    qInGraveyard gSacA ⟨0⟩ "Untap Sac Any Test" &&
    qHandSize gSacA ⟨0⟩ == 1 &&
    (gSacA.player ⟨0⟩).life == 23
  -- (iv) Combined `{T}, {Q}: Draw a card.` across all 4 `(tapped × stun)` combinations (CR 601.2h / 122.1d):
  -- (a) untapped, 0 stun -> pays `{T}` then `{Q}`, ends untapped, draws 1.
  let (gC1, c1Id) := qAddPerm qMain qTapAndUntapCard ⟨0⟩ (tapped := false) (sick := false) (stun := 0)
  let gC1Res := qPassAll (mustApply gC1 ⟨0⟩ (.activate c1Id (qUntapAbIdx? gC1 (gC1.object! c1Id)).get!))
  let c1Ok := !(gC1Res.object! c1Id).status.tapped && qHandSize gC1Res ⟨0⟩ == 1
  -- (b) untapped, 1 stun -> pays `{T}` then `{Q}` removes stun counter, ends tapped with 0 stun, draws 1.
  let (gC2, c2Id) := qAddPerm qMain qTapAndUntapCard ⟨0⟩ (tapped := false) (sick := false) (stun := 1)
  let gC2Res := qPassAll (mustApply gC2 ⟨0⟩ (.activate c2Id (qUntapAbIdx? gC2 (gC2.object! c2Id)).get!))
  let c2Ok :=
    (gC2Res.object! c2Id).status.tapped &&
    (gC2Res.object! c2Id).status.stun == 0 &&
    qHandSize gC2Res ⟨0⟩ == 1
  -- (c) tapped, 0 stun -> pays `{Q}` then `{T}`, ends tapped, draws 1.
  let (gC3, c3Id) := qAddPerm qMain qTapAndUntapCard ⟨0⟩ (tapped := true) (sick := false) (stun := 0)
  let gC3Res := qPassAll (mustApply gC3 ⟨0⟩ (.activate c3Id (qUntapAbIdx? gC3 (gC3.object! c3Id)).get!))
  let c3Ok := (gC3Res.object! c3Id).status.tapped && qHandSize gC3Res ⟨0⟩ == 1
  -- (d) tapped, 1 stun -> rejected (CR 122.1d / 118.3).
  let (gC4, c4Id) := qAddPerm qMain qTapAndUntapCard ⟨0⟩ (tapped := true) (sick := false) (stun := 1)
  let c4Blocked := !(gC4.activateAbility ⟨0⟩ c4Id (qUntapAbIdx? gC4 (gC4.object! c4Id)).get!).isOk
  mantleAndDressDownOk && sacSelfOk && sacAnySelfOk && c1Ok && c2Ok && c3Ok && c4Blocked

-- 3-player FFA turn-cycle clearing & Two-Headed Giant shared-turn clearing (CR 805.4a / 810.2) for `{Q}`.
#guard
  -- (i) 3-player FFA: Alice's sick creature stays sick on Bob's turn and clears on Alice's next turn.
  let p0 := qStart3P.activePlayer
  let (g3_0, aId) := qAddPerm qStart3P qFreeUntapDrawer p0 (tapped := true) (sick := true)
  let aIdx := (qUntapAbIdx? g3_0 (g3_0.object! aId)).get!
  let blockedT1 := !(g3_0.activateAbility p0 aId aIdx).isOk
  let g3_Next := skipTo (skipTo g3_0 .end 80) .precombatMain 80
  let g3_NextP0 := qPassToPlayer g3_Next p0 6
  let stillSickOnOpp :=
    g3_Next.activePlayer != p0 &&
    g3_NextP0.hasPriority p0 &&
    (g3_NextP0.object! aId).status.summoningSick &&
    !(g3_NextP0.activateAbility p0 aId aIdx).isOk
  let g3_Alice2 := qAdvanceToMainOf g3_Next p0 5
  let g3_Alice2Tap := g3_Alice2.becomeTapped (g3_Alice2.object! aId)
  let g3_Alice2Res := qPassAll (mustApply g3_Alice2Tap p0 (.activate aId aIdx))
  let ffaOk :=
    blockedT1 && stillSickOnOpp &&
    g3_Alice2.activePlayer == p0 &&
    !(g3_Alice2Res.object! aId).status.tapped
  -- (ii) Two-Headed Giant (CR 805.4a / 810.2): teammate clears summoning sickness at the start of
  -- their shared turn, allowing teammate to activate `{Q}` on their next shared turn!
  let thgP0 := qStart2HG.activePlayer
  let thgMate := (qStart2HG.players.find? fun pl => pl.id != thgP0 && qStart2HG.areTeammates thgP0 pl.id).get!.id
  let (g2_0, bId) := qAddPerm qStart2HG qFreeUntapDrawer thgMate (tapped := true) (sick := true)
  let bIdx := (qUntapAbIdx? g2_0 (g2_0.object! bId)).get!
  let g2_0Mate := qPassToPlayer g2_0 thgMate 6
  let thgBlockedT1 := !(g2_0Mate.activateAbility thgMate bId bIdx).isOk
  let g2_Opp := skipTo (skipTo g2_0 .end 80) .precombatMain 80
  let g2_Team2 := qAdvanceToMainOf g2_Opp thgP0 5
  let g2_Team2Tap := g2_Team2.becomeTapped (g2_Team2.object! bId)
  let g2_Team2Mate := qPassToPlayer g2_Team2Tap thgMate 6
  let g2_Team2Res := qPassAll (mustApply g2_Team2Mate thgMate (.activate bId bIdx))
  let thgOk :=
    thgBlockedT1 &&
    !(g2_Team2Tap.object! bId).status.summoningSick &&
    !(g2_Team2Res.object! bId).status.tapped
  ffaOk && thgOk

-- *Crackleburr* (`{U/R}{U/R}, {Q}, Untap two tapped blue creatures you control: Return target
-- creature to its owner's hand.`): official 2008-08-01 Gatherer ruling (requires Crackleburr +
-- two OTHER tapped blue creatures; the other two may be summoning sick), CR 101.2 / 122.1d
-- untap-objects guards (locked stun / `hostCantBecomeUntapped` rejected, removable stun accepted
-- including Crackleburr with 1 stun + 1 other blue creature), immediate cost payment, bounce
-- resolution, and `replayEvents` determinism.
#guard
  let gBase := qEveryColor qMain ⟨0⟩ 4
  let (gBase, tgtId) := qAddPerm gBase qBear ⟨1⟩ (tapped := false) (sick := false)
  -- (i) Only 1 other tapped blue creature + Crackleburr (0 stun): CANNOT activate (Crackleburr
  --     cannot pay both `{Q}` and one of the two untaps; Gatherer ruling 2008-08-01).
  let (gOne, cb1) := qAddPerm gBase qCrackleburr ⟨0⟩ (tapped := true) (sick := false)
  let (gOne, b1) := qAddPerm gOne qBlueCreature ⟨0⟩ (tapped := true) (sick := true)
  let (gOne, _) := qAddPerm gOne qBear ⟨0⟩ (tapped := true) (sick := false) -- green, not blue
  let (gOne, _) := qAddPerm gOne qBlueCreature ⟨0⟩ (tapped := false) (sick := false) -- untapped
  let cbIdx1 := (qUntapAbIdx? gOne (gOne.object! cb1)).get!
  let cbAb1 := (gOne.activatedAbilitiesOf (gOne.object! cb1))[cbIdx1]!
  let oneBlueBlocked :=
    !gOne.canActivate ⟨0⟩ (gOne.object! cb1) cbAb1 (some cbIdx1) &&
    !(gOne.activateAbility ⟨0⟩ cb1 cbIdx1).isOk
  -- (ii) Add a second tapped (even summoning-sick!) blue creature: CAN activate; untaps all 3
  --      as a cost before priority passes; bounces opponent's Bear on resolution.
  let (gTwo, b2) := qAddPerm gOne qBlueCreature ⟨0⟩ (tapped := true) (sick := true)
  let gTwoAct := mustApply gTwo ⟨0⟩ (.activate cb1 cbIdx1)
  let gTwoTgt := mustApply gTwoAct ⟨0⟩ (.target (.permanent tgtId))
  let gTwoPay := mustApply gTwoTgt ⟨0⟩ .pay
  -- Attempting to pick Crackleburr itself alongside b1 is rejected!
  let selfPickRejected := !(gTwoPay.apply ⟨0⟩ (.choosePermanents #[cb1, b1])).isOk
  -- (ii-b) Proposal payability & CR 734.1 reversal: while the untap-cost prompt is open,
  --        `proposalCostPromptStillPayable` is true; bouncing one of the two other tapped blue
  --        creatures makes `proposalCostPromptStillPayable` false (since Crackleburr with 0 stun
  --        counters cannot pay both `{Q}` and `untapObjects` per CR 107.6 / 701.26b), and both
  --        answering and declining reverse the proposal (and bouncing before `.pay` reverses in
  --        `beginActivationPaymentWith`).
  let gBounced := (gTwoPay.move b2 (.hand ⟨0⟩)).1
  let gRevDecl := mustApply gBounced ⟨0⟩ .decline
  let gRevPick := mustApply gBounced ⟨0⟩ (.choosePermanents #[cb1, b1])
  let gRevCont := (gBounced.continueCostPicks gBounced.proposedSpell.get! (costPicksOf cbAb1) true).toOption.get!
  let gBouncedPrePay := (gTwoTgt.move b2 (.hand ⟨0⟩)).1
  let gRevPrePay := mustApply gBouncedPrePay ⟨0⟩ .pay
  let baseManaTotal := (gTwo.player ⟨0⟩).manaPool.total
  let proposalReversalOk :=
    gTwoPay.proposalCostPromptStillPayable ⟨0⟩ gTwoPay.pending &&
    gBounced.pending == gTwoPay.pending && gBounced.proposedSpell.isSome &&
    !gBounced.proposalCostPromptStillPayable ⟨0⟩ gBounced.pending &&
    gRevDecl.proposedSpell.isNone && gRevDecl.pending == .none && gRevDecl.stack.isEmpty &&
    (gRevDecl.object! cb1).status.tapped && (gRevDecl.player ⟨0⟩).manaPool.total == baseManaTotal &&
    gRevPick.proposedSpell.isNone && gRevPick.pending == .none && gRevPick.stack.isEmpty &&
    (gRevPick.object! cb1).status.tapped && (gRevPick.player ⟨0⟩).manaPool.total == baseManaTotal &&
    gRevCont.proposedSpell.isNone && gRevCont.pending == .none && gRevCont.stack.isEmpty &&
    (gRevCont.object! cb1).status.tapped && (gRevCont.player ⟨0⟩).manaPool.total == baseManaTotal &&
    gRevPrePay.proposedSpell.isNone && gRevPrePay.pending == .none && gRevPrePay.stack.isEmpty &&
    (gRevPrePay.object! cb1).status.tapped && (gRevPrePay.player ⟨0⟩).manaPool.total == baseManaTotal
  let gTwoPaid := mustApply gTwoPay ⟨0⟩ (.choosePermanents #[b1, b2])
  let paidBeforePriority :=
    !(gTwoPaid.object! cb1).status.tapped &&
    !(gTwoPaid.object! b1).status.tapped &&
    !(gTwoPaid.object! b2).status.tapped &&
    gTwoPaid.stack.size == 1 &&
    (gTwoPaid.findObject? tgtId).any (·.isOnBattlefield)
  let gTwoRes := qPassAll gTwoPaid
  let bounceOk :=
    (gTwoRes.player ⟨1⟩).hand.any fun id => (gTwoRes.object! id).name == qBear.name
  -- (iii) Tapped blue creature with `hostCantBecomeUntapped` cannot pay the untap cost;
  --       tapped blue creature with 1 removable stun counter CAN pay (removes stun, stays tapped).
  let (gLock, bLock) := qAddPerm gOne qBlueCreature ⟨0⟩ (tapped := true) (sick := false)
  let gLock := addAttachedAura gLock qCantUntapAura (gLock.object! bLock) ⟨1⟩ ⟨1⟩
  let lockBlocked :=
    !gLock.canActivate ⟨0⟩ (gLock.object! cb1) cbAb1 (some cbIdx1) &&
    !(gLock.activateAbility ⟨0⟩ cb1 cbIdx1).isOk
  let (gStunB, bStun) := qAddPerm gOne qBlueCreature ⟨0⟩ (tapped := true) (sick := false) (stun := 1)
  let gStunBPaid :=
    mustApply (mustApply (mustApply (mustApply gStunB ⟨0⟩ (.activate cb1 cbIdx1))
      ⟨0⟩ (.target (.permanent tgtId))) ⟨0⟩ .pay) ⟨0⟩ (.choosePermanents #[b1, bStun])
  let stunBlueOk :=
    !(gStunBPaid.object! cb1).status.tapped &&
    !(gStunBPaid.object! b1).status.tapped &&
    (gStunBPaid.object! bStun).status.tapped &&
    (gStunBPaid.object! bStun).status.stun == 0
  -- (iv) Crackleburr itself with 1 removable stun counter + 1 other tapped blue creature:
  --      CR 601.2h / 122.1d allows Crackleburr to pay one untap (removing stun, staying tapped)
  --      and then pay `{Q}` (untapping Crackleburr)!
  let (gCbStun, cbS) := qAddPerm gBase qCrackleburr ⟨0⟩ (tapped := true) (sick := false) (stun := 1)
  let (gCbStun, bS1) := qAddPerm gCbStun qBlueCreature ⟨0⟩ (tapped := true) (sick := false)
  let cbSIdx := (qUntapAbIdx? gCbStun (gCbStun.object! cbS)).get!
  let gCbStunPay :=
    mustApply (mustApply (mustApply gCbStun ⟨0⟩ (.activate cbS cbSIdx))
      ⟨0⟩ (.target (.permanent tgtId))) ⟨0⟩ .pay
  let gCbStunPaid := mustApply gCbStunPay ⟨0⟩ (.choosePermanents #[cbS, bS1])
  let gCbStunRes := qPassAll gCbStunPaid
  let cbStunSelfOk :=
    gCbStunPay.proposalCostPromptStillPayable ⟨0⟩ gCbStunPay.pending &&
    !(gCbStunPaid.object! cbS).status.tapped &&
    (gCbStunPaid.object! cbS).status.stun == 0 &&
    !(gCbStunPaid.object! bS1).status.tapped &&
    (gCbStunRes.player ⟨1⟩).hand.any (fun id => (gCbStunRes.object! id).name == qBear.name)
  let cbReplayed := gBase.replayEvents (gTwoRes.events.extract gBase.events.size gTwoRes.events.size)
  let cbReplayOk :=
    cbReplayed.objects.map (fun o => (o.id, o.zone, o.status.tapped)) ==
      gTwoRes.objects.map (fun o => (o.id, o.zone, o.status.tapped))
  oneBlueBlocked && selfPickRejected && proposalReversalOk && paidBeforePriority && bounceOk &&
    lockBlocked && stunBlueOk && cbStunSelfOk && cbReplayOk

-- *Pale Wayfarer* (`{2}{W}{W}, {Q}: Target creature gains protection from the color of its
-- controller's choice until end of turn.`): tapped/summoning-sickness gates, targeting own
-- creature prompts controller `⟨0⟩`, targeting opponent's creature prompts opponent `⟨1⟩`
-- (rejecting `⟨0⟩`), mid-stack control steal prompts the new controller at resolution, and
-- granted protection blocks spells of the chosen color; `replayEvents` determinism.
#guard
  let gBase := qEveryColor qMain ⟨0⟩ 6
  let (gBase, myBear) := qAddPerm gBase qBear ⟨0⟩ (tapped := false) (sick := false)
  let (gBase, oppBear) := qAddPerm gBase qBear ⟨1⟩ (tapped := false) (sick := false)
  -- (i) Untapped or summoning-sick Pale Wayfarer cannot activate.
  let (gUntap, pwU) := qAddPerm gBase qPaleWayfarer ⟨0⟩ (tapped := false) (sick := false)
  let (gSick, pwS) := qAddPerm gBase qPaleWayfarer ⟨0⟩ (tapped := true) (sick := true)
  let gatesOk :=
    !(gUntap.activateAbility ⟨0⟩ pwU (qUntapAbIdx? gUntap (gUntap.object! pwU)).get!).isOk &&
    !(gSick.activateAbility ⟨0⟩ pwS (qUntapAbIdx? gSick (gSick.object! pwS)).get!).isOk
  -- (ii) Target YOUR own creature -> `⟨0⟩` chooses red (index 3), blocking a red spell!
  let (gOwn0, pw1) := qAddPerm gBase qPaleWayfarer ⟨0⟩ (tapped := true) (sick := false)
  let pwIdx := (qUntapAbIdx? gOwn0 (gOwn0.object! pw1)).get!
  let gOwn1 := mustApply (mustApply (mustApply gOwn0 ⟨0⟩ (.activate pw1 pwIdx))
    ⟨0⟩ (.target (.permanent myBear))) ⟨0⟩ .pay
  let untapImmediate := !(gOwn1.object! pw1).status.tapped && gOwn1.stack.size == 1
  -- Both players pass priority -> ability resolves and prompts `⟨0⟩` to choose a color.
  let gOwnPrompt := mustApply (mustApply gOwn1 ⟨0⟩ .pass) ⟨1⟩ .pass
  let oppWrongOwn := !(gOwnPrompt.apply ⟨1⟩ (.chooseMode 3)).isOk
  let gOwnDone := mustApply gOwnPrompt ⟨0⟩ (.chooseMode 3) -- 3 = red
  let gOwnBolt := addToHand (qEveryColor gOwnDone ⟨1⟩ 3) qRedBolt ⟨1⟩
  let gOwnBoltP1 := mustApply gOwnBolt ⟨0⟩ .pass
  let redBoltId := (handCardNamed gOwnBoltP1 ⟨1⟩ "Red Spark").id
  let ownProtOk :=
    untapImmediate && oppWrongOwn &&
    gOwnDone.hasKeyword (gOwnDone.object! myBear) (· == .protection (.color (.literal .red))) &&
    !(gOwnBoltP1.castSpell ⟨1⟩ redBoltId |>.bind (·.announceTarget ⟨1⟩ (.permanent myBear))).isOk
  -- (iii) Target OPPONENT's creature -> OPPONENT `⟨1⟩` (its controller!) chooses black (index 2)!
  let (gOpp0, pw2) := qAddPerm gBase qPaleWayfarer ⟨0⟩ (tapped := true) (sick := false)
  let gOpp1 := mustApply (mustApply (mustApply gOpp0 ⟨0⟩ (.activate pw2 pwIdx))
    ⟨0⟩ (.target (.permanent oppBear))) ⟨0⟩ .pay
  let gOppPrompt := mustApply (mustApply gOpp1 ⟨0⟩ .pass) ⟨1⟩ .pass
  let activatorWrongOpp := !(gOppPrompt.apply ⟨0⟩ (.chooseMode 2)).isOk
  let gOppDone := mustApply gOppPrompt ⟨1⟩ (.chooseMode 2) -- 2 = black
  let gOppDoom := addToHand gOppDone qBlackDoom ⟨0⟩
  let blackDoomId := (handCardNamed gOppDoom ⟨0⟩ "Black Doom").id
  let oppProtOk :=
    activatorWrongOpp &&
    gOppDone.hasKeyword (gOppDone.object! oppBear) (· == .protection (.color (.literal .black))) &&
    !(gOppDoom.castSpell ⟨0⟩ blackDoomId |>.bind (·.announceTarget ⟨0⟩ (.permanent oppBear))).isOk
  -- (iv) Mid-stack control change: if `⟨0⟩` gains control of `oppBear` before resolution,
  --      `⟨0⟩` (its new controller!) chooses the color!
  let gSteal := gOpp1.createEffect (.layered (.objects #[oppBear]) (.control ⟨0⟩) .indefinite)
  let gStealPrompt := mustApply (mustApply gSteal ⟨0⟩ .pass) ⟨1⟩ .pass
  let stealWrongP1 := !(gStealPrompt.apply ⟨1⟩ (.chooseMode 1)).isOk
  let gStealDone := mustApply gStealPrompt ⟨0⟩ (.chooseMode 1) -- 1 = blue
  let stealOk :=
    stealWrongP1 &&
    gStealDone.hasKeyword (gStealDone.object! oppBear) (· == .protection (.color (.literal .blue)))
  let pwReplayed := gBase.replayEvents (gOppDone.events.extract gBase.events.size gOppDone.events.size)
  let pwReplayOk :=
    pwReplayed.objects.map (fun o => (o.id, o.zone, o.status.tapped)) ==
      gOppDone.objects.map (fun o => (o.id, o.zone, o.status.tapped)) &&
    pwReplayed.hasKeyword (pwReplayed.object! oppBear) (· == .protection (.color (.literal .black)))
  gatesOk && ownProtOk && oppProtOk && stealOk && pwReplayOk

-- `Agent.choose` produces legal actions & `Game.replayEvents` deterministically reproduces regular
-- `{Q}`, *Pili-Pala* `{Q}` mana ability, and CR 122.1d stun-counter `{Q}` executions.
#guard
  let g0 := qEveryColor qMain ⟨0⟩ 4
  let (g1, drId) := qAddPerm g0 qFreeUntapDrawer ⟨0⟩ (tapped := true) (sick := false) (stun := 1)
  let (g1, pId) := qAddPerm g1 qPiliPala ⟨0⟩ (tapped := true) (sick := false) (stun := 0)
  let drIdx := (qUntapAbIdx? g1 (g1.object! drId)).get!
  let g2 := mustApply g1 ⟨0⟩ (.activateManaAbility pId 0 #[.colored .blue])
  let g3 := qPassAll (mustApply g2 ⟨0⟩ (.activate drId drIdx))
  let g4 := qPassAll (mustApply g3 ⟨0⟩ (.activate drId drIdx))
  let agentAct := (Agent.choose g4 ⟨0⟩).getD .pass
  let agentLegal := (g4.apply ⟨0⟩ agentAct).isOk
  let replayed := g0.replayEvents (g4.events.extract g0.events.size g4.events.size)
  let replayOk :=
    replayed.objects.map (fun o => (o.id, o.zone, o.status.tapped, o.status.stun)) ==
      g4.objects.map (fun o => (o.id, o.zone, o.status.tapped, o.status.stun)) &&
    replayed.players.map (fun pl => (pl.id, pl.hand.size, pl.manaPool.blue)) ==
      g4.players.map (fun pl => (pl.id, pl.hand.size, pl.manaPool.blue))
  agentLegal && replayOk

end Mtg.Engine.Tests.UntapSymbol
