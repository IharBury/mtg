import Mtg.Engine.Catalog
import Mtg.Engine.Game
import Mtg.Engine.Agent
import Mtg.Engine.Tests.Common

/-!
# Aura Swap (CR 702.65)

End-to-end parser, canonical `ToOracle` round-trip, and runtime gameplay tests
covering **CR 702.65** (*Aura Swap*, **CR 702.65a** and **CR 702.65b**), along
with related rules interactions (**CR 111.7**, **CR 113.6**, **CR 113.7a**,
**CR 115.10a**, **CR 122.1b**, **CR 303.4d,f,g,i**, **CR 304.4**, **CR 307.4**,
**CR 400.3**, **CR 400.7**, **CR 602.2**, **CR 605.1a**, **CR 612.2**,
**CR 613.1f**, **CR 614.1c**, **CR 614.6**, **CR 616.1**, **CR 701.12a,d,e**,
**CR 702.11b**, **CR 702.16c**, **CR 702.18a**, **CR 702.26b**, **CR 702.61b**,
**CR 702.103a**, **CR 702.178b**, **CR 704.5d,m**, **CR 707.2**, **CR 708.2a**,
**CR 712.8a**, **CR 734.1**, **CR 800.4a**, **CR 810.5**, and **CR 903.4**):

1. **Parser, AST, `ParamKeywordTag.auraSwap`, `ActivationMechanicTag.auraSwap`,
   `HasTextChange`, Commander Color Identity (CR 903.4), Negative Parse Guards,
   & Canonical `ToOracle` Round-Trips**:
   - Official Gatherer *Arcanum Wings* verbatim (with and without reminder text)
   - Explicit CR 702.65a wording, mana / `{0}` / `{X}` / hybrid / Phyrexian /
     non-mana / compound costs, `"loses aura swap"`, `"with"` / `"without aura swap"`,
     and multi-instance Aura swap
2. **Official 2007-05-01 *Arcanum Wings* Gatherer Rulings & Core Lifecycle**:
   - Simultaneous resolution-time exchange, optional decline, multi-card choice
   - Instant-speed activation (including Declare Blockers step & opponent's turn)
   - Not casting (no cast triggers, bypasses cast locks & *Counterspell*, countered by *Stifle*)
   - Simultaneous single-batch triggers (incoming ETB & outgoing LTB fire; outgoing
     `"whenever another enchantment enters"` does not fire)
   - Non-targeting Shroud/Hexproof bypass (CR 115.10a / 702.11b / 702.18a)
3. **CR 702.65b No-Effect Guarantees**:
   - Official Example 1: illegal host (`Enchant player` on creature, color/controller mismatch,
     Protection CR 702.16c, creature Aura CR 303.4d, Bestow creature CR 702.103a, back-face-only
     MDFC CR 712.8a, empty hand)
   - Official Example 2: Aura controlled by you but owned by another player (CR 400.3 / 701.12d)
   - Mid-stack steal after owner activates (owner still owns it → exchange succeeds)
   - Mid-stack destruction, bounce, phase-out (CR 702.26b), and double-activation
4. **Advanced Rules & Edge Cases**:
   - Host legality evaluated while outgoing Aura is still on the battlefield (flying/animation)
   - Token Aura owned & controlled by you (CR 111.7 / 704.5d ceases to exist in hand)
   - Player-attached Curse Aura swap (`attachedToPlayer`)
   - Unattached non-Aura permanent granted Aura swap (CR 303.4f–g: 0 / 1 / 2+ legal hosts)
   - Interactive ETB replacement pause (`As this Aura enters, choose a color` choosing blue
     while swapping out blue *Arcanum Wings* in the same simultaneous batch)
   - Leave-battlefield exile replacement (CR 614.6)
   - Layers 1a/3/6, Morph, *Pithing Needle*, Split Second, multi-instance, CR 734.1 reversal
   - 3-player FFA (CR 800.4a), Two-Headed Giant (CR 810.5), `Agent.choose`, and
     `Game.replayEvents` determinism.
-/

namespace Mtg.Engine.Tests.AuraSwap

open Mtg.Engine
open Mtg.Engine.Catalog
open Mtg.Engine.Tests

private def asMain : Game :=
  emptyHand (emptyHand (skipTo started .precombatMain 40) ⟨0⟩) ⟨1⟩

private def asRoundtripOk (c : CardDef) : Bool :=
  c.modellingError?.isNone &&
    match parseOracleCard c.renderFullOracle with
    | .ok c2 => c2 == c
    | .error _ => false

private def asIsErr {ε α : Type} : Except ε α → Bool
  | .error _ => true
  | .ok _ => false

private def asWithSpeed (g : Game) (p : PlayerId) (s : Nat) : Game :=
  { g with players := g.players.map fun pl => if pl.id == p then { pl with speed := some s } else pl }

private def asPassAll (g : Game) : Game := Id.run do
  let mut cur := g
  for _ in [0:40] do
    if cur.over then break
    match cur.pending with
    | .chooseTriggerToStack _ => cur := applyIdle cur
    | .none =>
      if cur.stack.isEmpty then break
      match cur.actor with
      | some p => cur := mustApply cur p .pass
      | none => break
    | _ => break
  return cur

private def asAddBlueMana (g : Game) (p : PlayerId) (n : Nat) : Game :=
  withMana g p .blue n

private def asAddAllMana (g : Game) (p : PlayerId) (n : Nat) : Game :=
  Color.all.foldl (fun acc c => withMana acc p c n) g

private def asActivate (g : Game) (p : PlayerId) (src : GameObject) (abIndex : Nat := 0) : Game :=
  let g := mustApply g p (.activate src.id abIndex)
  let g := match g.pending with
    | .activateManaAbilities _ => mustApply g p .pay
    | _ => g
  asPassAll g

private def asAttachPermanent (g : Game) (auraCard : CardDef) (owner ctrl : PlayerId)
    (hostId : ObjectId) : Game × ObjectId :=
  let g1 := addPermanent g auraCard owner ctrl
  let aObj := (g1.objects.find? (fun o => o.zone == .battlefield && o.name == auraCard.name && o.attachedTo.isNone)).get!
  let g2 := g1.record (GameEvent.attached g1.turnNumber (g1.snapshot aObj) hostId none (cause := .oneShotEffect))
  (g2, aObj.id)

private def asAttachPlayer (g : Game) (auraCard : CardDef) (owner ctrl : PlayerId)
    (hostP : PlayerId) : Game × ObjectId :=
  let g1 := addPermanent g auraCard owner ctrl
  let aObj := (g1.objects.find? (fun o => o.zone == .battlefield && o.name == auraCard.name && o.attachedToPlayer.isNone)).get!
  let g2 := g1.record (GameEvent.attachedToPlayer g1.turnNumber (g1.snapshot aObj) hostP none none (cause := .oneShotEffect))
  (g2, aObj.id)

private def asInHand (g : Game) (p : PlayerId) (name : String) : Bool :=
  g.objects.any fun o => o.zone == .hand p && o.name == name

private def asInGraveyard (g : Game) (p : PlayerId) (name : String) : Bool :=
  g.objects.any fun o => o.zone == .graveyard p && o.name == name

private def asInExile (g : Game) (name : String) : Bool :=
  g.objects.any fun o => o.zone == .exile && o.name == name

private def asOnBattlefield (g : Game) (name : String) : Option GameObject :=
  g.battlefield.find? (·.name == name)

/-! ### Fixture Cards -/

/-- Official Gatherer *Arcanum Wings* (Future Sight #48), verbatim with reminder text. -/
private def arcanumWings : CardDef :=
  fromOracle [
    "Arcanum Wings",
    "{1}{U}",
    "Enchantment — Aura",
    "Enchant creature",
    "Enchanted creature has flying.",
    "Aura swap {2}{U} ({2}{U}: Exchange this Aura with an Aura card in your hand.)"
  ]

/-- *Arcanum Wings* without reminder text. -/
private def arcanumWingsBare : CardDef :=
  fromOracle [
    "Arcanum Wings",
    "{1}{U}",
    "Enchantment — Aura",
    "Enchant creature",
    "Enchanted creature has flying.",
    "Aura swap {2}{U}"
  ]

private def grizzlyBear : CardDef :=
  fromOracle [
    "Grizzly Bear Test",
    "{1}{G}",
    "Creature — Bear",
    "2/2"
  ]

private def secondBear : CardDef :=
  fromOracle [
    "Second Bear Test",
    "{1}{G}",
    "Creature — Bear",
    "2/2"
  ]

private def shroudCreature : CardDef :=
  fromOracle [
    "Shroud Guard Test",
    "{2}{U}",
    "Creature — Illusion",
    "2/2",
    "Shroud"
  ]

private def hexproofCreature : CardDef :=
  fromOracle [
    "Hexproof Guard Test",
    "{2}{G}",
    "Creature — Troll",
    "3/3",
    "Hexproof"
  ]

private def proWhiteCreature : CardDef :=
  fromOracle [
    "Pro-White Knight Test",
    "{1}{B}",
    "Creature — Knight",
    "2/2",
    "Protection from white"
  ]

private def colossusAura : CardDef :=
  fromOracle [
    "Colossus Mantle Test",
    "{8}",
    "Enchantment — Aura",
    "Enchant creature",
    "Enchanted creature gets +10/+10 and has trample."
  ]

private def whiteBlessingAura : CardDef :=
  fromOracle [
    "White Blessing Test",
    "{1}{W}",
    "Enchantment — Aura",
    "Enchant creature",
    "Enchanted creature gets +2/+2."
  ]

private def redOnlyAura : CardDef :=
  fromOracle [
    "Red-Only Mantle Test",
    "{R}",
    "Enchantment — Aura",
    "Enchant red creature",
    "Enchanted creature gets +3/+0."
  ]

private def yourCreatureAura : CardDef :=
  fromOracle [
    "Own-Creature Mantle Test",
    "{1}{G}",
    "Enchantment — Aura",
    "Enchant creature you control",
    "Enchanted creature gets +3/+3."
  ]

private def flyingOnlyAura : CardDef :=
  fromOracle [
    "Skybound Mantle Test",
    "{1}{W}",
    "Enchantment — Aura",
    "Enchant creature with flying",
    "Enchanted creature gets +4/+4."
  ]

private def cursePlayerA : CardDef :=
  fromOracle [
    "Curse of Echoing Swap Test",
    "{1}{B}",
    "Enchantment — Aura Curse",
    "Enchant player",
    "Aura swap {1}{B}"
  ]

private def cursePlayerB : CardDef :=
  fromOracle [
    "Curse of Heavy Doom Test",
    "{4}{B}",
    "Enchantment — Aura Curse",
    "Enchant player",
    "At the beginning of enchanted player's upkeep, that player loses 2 life."
  ]

private def etbDrawAura : CardDef :=
  fromOracle [
    "Cartouche of Drawing Test",
    "{2}{U}",
    "Enchantment — Aura",
    "Enchant creature",
    "When this Aura enters, draw a card.",
    "Enchanted creature gets +1/+1."
  ]

private def ltbAndOtherEtbSwapAura : CardDef :=
  fromOracle [
    "Watcher Wings Test",
    "{1}{U}",
    "Enchantment — Aura",
    "Enchant creature",
    "Aura swap {1}{U}",
    "When this Aura leaves the battlefield, draw a card.",
    "Whenever another enchantment enters, you gain 5 life."
  ]

private def chooseColorProtAura : CardDef :=
  fromOracle [
    "Ward of Choice Test",
    "{W}",
    "Enchantment — Aura",
    "Enchant creature",
    "As this Aura enters, choose a color.",
    "Enchanted creature has protection from the chosen color. This effect doesn't remove this Aura."
  ]

private def enchantmentContainment : CardDef :=
  fromOracle [
    "Enchantment Containment Test",
    "{1}{W}",
    "Creature — Human Cleric",
    "2/2",
    "If a nontoken enchantment would enter and it wasn't cast, exile it instead."
  ]

private def landOnlyAura : CardDef :=
  fromOracle [
    "Wild Land Aura Test",
    "{G}",
    "Enchantment — Aura",
    "Enchant land",
    "Enchanted land has \"{T}: Add {G}.\""
  ]

private def cloneAura : CardDef :=
  fromOracle [
    "Mirage Aura Test",
    "{2}{U}",
    "Enchantment — Aura",
    "Enchant creature",
    "You may have this enchantment enter as a copy of any enchantment on the battlefield.",
    "Enchanted creature gets +1/+1."
  ]

private def basicForest : CardDef :=
  fromOracle [
    "Forest Test",
    "Basic Land — Forest"
  ]

private def boundSwapWings : CardDef :=
  { arcanumWings with
    name := "Bound Swap Wings Test"
    keywords := #[]
    activatedAbilities := #[{
      cost := CostSpec.ofMana { symbols := #[.generic 2, .colored .blue] }
      effect := {
        body := .bind ⟨0⟩ (.permanent (.swapAuraWithHand .this))
          (.ifCond (.stepSucceeded ⟨0⟩) (.life (.gain .you (.const 7))) .noop)
      }
      tag? := some .auraSwap
    }] }

private def bestowCreature : CardDef :=
  fromOracle [
    "Bestow Eidolon Test",
    "{1}{W}",
    "Enchantment Creature — Spirit",
    "2/2",
    "Bestow {3}{W}",
    "Enchanted creature gets +2/+2."
  ]

private def mdfcBackAura : CardDef :=
  fromOracle [
    "Front Creature Test",
    "{1}{U}",
    "Creature — Wizard",
    "2/1",
    "//",
    "Back Aura Test",
    "{2}{U}",
    "Enchantment — Aura",
    "Enchant creature",
    "Enchanted creature gets +2/+2."
  ]

private def castWatcher : CardDef :=
  fromOracle [
    "Enchantress Cast Watcher Test",
    "{1}{G}",
    "Creature — Druid",
    "0/2",
    "Whenever you cast an enchantment spell, draw a card."
  ]

private def etbWatcher : CardDef :=
  fromOracle [
    "Constellation Watcher Test",
    "{2}{G}",
    "Creature — Dryad",
    "2/2",
    "Whenever an enchantment enters under your control, you gain 3 life."
  ]

private def stifleSpell : CardDef :=
  fromOracle [
    "Stifle Test",
    "{U}",
    "Instant",
    "Counter target activated or triggered ability."
  ]

private def counterspellCard : CardDef :=
  fromOracle [
    "Counterspell Test",
    "{U}{U}",
    "Instant",
    "Counter target spell."
  ]

private def allEnchantmentsAreCreatures : CardDef :=
  fromOracle [
    "Global Aura Animator Test",
    "{3}{W}",
    "Artifact",
    "Each enchantment is a 2/2 creature in addition to its other types."
  ]

private def nonManaSwapAura : CardDef :=
  fromOracle [
    "Blood Swap Wings Test",
    "{1}{B}",
    "Enchantment — Aura",
    "Enchant creature",
    "Aura swap—Pay 2 life"
  ]

private def multiInstanceSwapAura : CardDef :=
  fromOracle [
    "Dual Swap Wings Test",
    "{1}{U}",
    "Enchantment — Aura",
    "Enchant creature",
    "Aura swap {2}{U}",
    "Aura swap {1}{W}"
  ]

private def fleetingSwapAura : CardDef :=
  fromOracle [
    "Fleeting Swap Wings Test",
    "{1}{U}",
    "Enchantment — Aura",
    "Enchant creature",
    "Aura swap {1}{U}"
  ]

/-! ### 1. Parser, AST, `HasTextChange`, Commander Color Identity, & Canonical Round-Trips -/

#guard
  arcanumWings == arcanumWingsBare &&
  ParamKeywordTag.auraSwap.oracleName == "aura swap" &&
  ParamKeywordTag.ofOracle? "aura swap" == some .auraSwap &&
  ParamKeywordTag.ofOracle? "Aura Swap" == some .auraSwap &&
  ParamKeywordTag.ofOracle? "AURA SWAP" == some .auraSwap &&
  arcanumWings.hasAuraSwap &&
  arcanumWings.auraSwapCosts == #[CostSpec.ofMana { symbols := #[.generic 2, .colored .blue] }] &&
  asRoundtripOk arcanumWings &&
  asRoundtripOk colossusAura &&
  asRoundtripOk cursePlayerA &&
  asRoundtripOk cursePlayerB &&
  asRoundtripOk etbDrawAura &&
  asRoundtripOk ltbAndOtherEtbSwapAura &&
  asRoundtripOk chooseColorProtAura &&
  asRoundtripOk nonManaSwapAura &&
  asRoundtripOk multiInstanceSwapAura &&
  asRoundtripOk fleetingSwapAura

#guard
  -- Explicit CR 702.65a activated ability wording, cost varieties, predicates, and removals round-trip.
  let explicitMay := fromOracle [
    "Explicit May Swap Test", "{1}{U}", "Enchantment — Aura",
    "Enchant creature",
    "{2}{U}: You may exchange this permanent with an Aura card in your hand."
  ]
  let explicitBare := fromOracle [
    "Explicit Bare Swap Test", "{1}{U}", "Enchantment — Aura",
    "Enchant creature",
    "{2}{U}: Exchange this Aura with an Aura card in your hand."
  ]
  let zeroCost := fromOracle [
    "Zero Swap Test", "{U}", "Enchantment — Aura", "Enchant creature", "Aura swap {0}"
  ]
  let hybridCost := fromOracle [
    "Hybrid Swap Test", "{1}", "Enchantment — Aura", "Enchant creature", "Aura swap {U/W}"
  ]
  let compoundCost := fromOracle [
    "Compound Swap Test", "{1}{U}", "Enchantment — Aura", "Enchant creature",
    "Aura swap—{1}{U}, Pay 2 life"
  ]
  let sacGoblinSwap := fromOracle [
    "Goblin Swap Test", "{1}{R}", "Enchantment — Aura", "Enchant creature",
    "Aura swap—Sacrifice a Goblin"
  ]
  let sacRedSwap := fromOracle [
    "Red Swap Test", "{1}{R}", "Enchantment — Aura", "Enchant creature",
    "Aura swap—Sacrifice a red creature"
  ]
  let loseWild := fromOracle [
    "Strip Aura Swap Test", "{1}{U}", "Enchantment",
    "Auras lose aura swap."
  ]
  let withPred := fromOracle [
    "Aura Swap Watcher Test", "{2}{W}", "Enchantment",
    "Auras you control with aura swap have hexproof."
  ]
  let grantSwap := fromOracle [
    "Grant Aura Swap Test", "{2}{U}", "Enchantment",
    "Auras you control have aura swap {1}{U}."
  ]
  -- Negative parse guard: bare `"Aura swap"` without a cost must not parse as a keyword ability.
  let bareNoCost := parseOracleCard "Bad Swap\n{1}{U}\nEnchantment — Aura\nEnchant creature\nAura swap"
  -- Layer-3 text changes: creature type and color word inside Aura swap costs transform functorially.
  let tcSub : Array TextChange := #[.replaceCreatureType .goblin .elf]
  let tcCol : Array TextChange := #[.replaceColorWord .red .blue]
  let shiftedSub := HasTextChange.applyTextChanges tcSub sacGoblinSwap.keywords
  let shiftedCol := HasTextChange.applyTextChanges tcCol sacRedSwap.keywords
  -- CR 903.4 Commander color identity includes colors in Aura swap costs.
  let ciHybrid := faceFullColorIdentity hybridCost
  let ciArcanum := faceFullColorIdentity arcanumWings
  asRoundtripOk explicitMay &&
  asRoundtripOk explicitBare &&
  asRoundtripOk zeroCost &&
  asRoundtripOk hybridCost &&
  asRoundtripOk compoundCost &&
  asRoundtripOk sacGoblinSwap &&
  asRoundtripOk sacRedSwap &&
  asRoundtripOk loseWild &&
  asRoundtripOk withPred &&
  asRoundtripOk grantSwap &&
  asIsErr bareNoCost &&
  shiftedSub != sacGoblinSwap.keywords &&
  shiftedCol != sacRedSwap.keywords &&
  ciHybrid.contains .blue && ciHybrid.contains .white && !ciHybrid.contains .red &&
  ciArcanum.contains .blue && !ciArcanum.contains .white &&
  multiInstanceSwapAura.auraSwapCosts.size == 2 &&
  multiInstanceSwapAura.allActivatedAbilities.size == 2

/-! ### 2. Core CR 702.65a Lifecycle & Official 2007-05-01 *Arcanum Wings* Rulings -/

#guard
  -- Basic swap: Arcanum Wings enchanting Grizzly Bear swaps with Colossus Mantle in hand.
  let g0 := asAddBlueMana (addPermanent asMain grizzlyBear ⟨0⟩ ⟨0⟩) ⟨0⟩ 4
  let bearId := (asOnBattlefield g0 "Grizzly Bear Test").get!.id
  let (g1, wingsId) := asAttachPermanent g0 arcanumWings ⟨0⟩ ⟨0⟩ bearId
  let g2 := addToHand g1 colossusAura ⟨0⟩
  let colId := (handCardNamed g2 ⟨0⟩ "Colossus Mantle Test").id
  let beforeFlying := g2.hasFlying (g2.object! bearId)
  let gPrompt := asActivate g2 ⟨0⟩ (g2.object! wingsId)
  let promptOk := match gPrompt.pending with
    | .resolutionChoice p (.chooseObjects spec) => p == ⟨0⟩ && spec.candidates == #[colId]
    | _ => false
  let gDone := asPassAll (mustApply gPrompt ⟨0⟩ (.choosePermanents #[colId]))
  let colBf? := asOnBattlefield gDone "Colossus Mantle Test"
  let bearAfter := gDone.object! bearId
  beforeFlying &&
  promptOk &&
  asInHand gDone ⟨0⟩ "Arcanum Wings" &&
  (asOnBattlefield gDone "Arcanum Wings").isNone &&
  colBf?.any (fun c => c.attachedTo == some bearId && gDone.controlledBy c ⟨0⟩) &&
  !gDone.hasFlying bearAfter &&
  gDone.hasTrample bearAfter &&
  gDone.power bearAfter == 12 &&
  gDone.toughness bearAfter == 12 &&
  -- Replay determinism
  let gReplayed := Game.replayEvents gDone.events
  asInHand gReplayed ⟨0⟩ "Arcanum Wings" &&
  (asOnBattlefield gReplayed "Colossus Mantle Test").any (·.attachedTo == some bearId)

#guard
  -- Optional decline (Action.decline and empty .choosePermanents #[]) leaves board & hand unchanged.
  let g0 := asAddBlueMana (addPermanent asMain grizzlyBear ⟨0⟩ ⟨0⟩) ⟨0⟩ 4
  let bearId := (asOnBattlefield g0 "Grizzly Bear Test").get!.id
  let (g1, wingsId) := asAttachPermanent g0 arcanumWings ⟨0⟩ ⟨0⟩ bearId
  let g2 := addToHand g1 colossusAura ⟨0⟩
  let gPrompt := asActivate g2 ⟨0⟩ (g2.object! wingsId)
  let gDec := asPassAll (mustApply gPrompt ⟨0⟩ .decline)
  let gEmpty := asPassAll (mustApply gPrompt ⟨0⟩ (.choosePermanents #[]))
  (asOnBattlefield gDec "Arcanum Wings").any (·.attachedTo == some bearId) &&
  asInHand gDec ⟨0⟩ "Colossus Mantle Test" &&
  (asOnBattlefield gEmpty "Arcanum Wings").any (·.attachedTo == some bearId) &&
  asInHand gEmpty ⟨0⟩ "Colossus Mantle Test"

#guard
  -- Multiple legal Aura cards in hand: choosing one swaps only that card.
  let g0 := asAddBlueMana (addPermanent asMain grizzlyBear ⟨0⟩ ⟨0⟩) ⟨0⟩ 4
  let bearId := (asOnBattlefield g0 "Grizzly Bear Test").get!.id
  let (g1, wingsId) := asAttachPermanent g0 arcanumWings ⟨0⟩ ⟨0⟩ bearId
  let g2 := addToHand (addToHand g1 colossusAura ⟨0⟩) whiteBlessingAura ⟨0⟩
  let whiteId := (handCardNamed g2 ⟨0⟩ "White Blessing Test").id
  let gPrompt := asActivate g2 ⟨0⟩ (g2.object! wingsId)
  let gDone := asPassAll (mustApply gPrompt ⟨0⟩ (.choosePermanents #[whiteId]))
  (asOnBattlefield gDone "White Blessing Test").any (·.attachedTo == some bearId) &&
  asInHand gDone ⟨0⟩ "Arcanum Wings" &&
  asInHand gDone ⟨0⟩ "Colossus Mantle Test" &&
  gDone.power (gDone.object! bearId) == 4

#guard
  -- Instant-speed activation on opponent's turn & during combat (Declare Blockers step).
  let g0 := asAddBlueMana (addPermanent asMain grizzlyBear ⟨0⟩ ⟨0⟩) ⟨0⟩ 6
  let bearId := (asOnBattlefield g0 "Grizzly Bear Test").get!.id
  let (g1, wingsId) := asAttachPermanent g0 arcanumWings ⟨0⟩ ⟨0⟩ bearId
  let g2 := addToHand g1 colossusAura ⟨0⟩
  let colId := (handCardNamed g2 ⟨0⟩ "Colossus Mantle Test").id
  -- Move to Declare Attackers, attack with Bear (flying), opponent declares no blockers,
  -- then Player 0 activates Aura swap in Declare Blockers step before combat damage!
  let gAtk := skipToPending g2 .declareAttackers 40
  let gAtk := mustApply gAtk ⟨0⟩ (.declareAttackers #[bearId])
  let gBlk := mustApply (mustApply (mustApply gAtk ⟨0⟩ .pass) ⟨1⟩ .pass) ⟨1⟩ (.declareBlockers #[])
  let gBlk := asAddBlueMana gBlk ⟨0⟩ 4
  let gPrompt := asActivate gBlk ⟨0⟩ (gBlk.object! wingsId)
  let gSwapped := asPassAll (mustApply gPrompt ⟨0⟩ (.choosePermanents #[colId]))
  let oppLifeBefore := (gSwapped.player ⟨1⟩).life
  let gPostDmg := skipTo gSwapped .postcombatMain 40
  let oppLifeAfter := (gPostDmg.player ⟨1⟩).life
  oppLifeBefore - oppLifeAfter == 12

#guard
  -- Not casting (CR 702.65a): no cast trigger, uncounterable by Counterspell, counterable by Stifle;
  -- simultaneous batch fires incoming ETB, Constellation, & outgoing LTB, but NOT outgoing
  -- `"Whenever another enchantment enters"`.
  let g0 := asAddAllMana (addPermanent (addPermanent (addPermanent asMain grizzlyBear ⟨0⟩ ⟨0⟩)
    castWatcher ⟨0⟩ ⟨0⟩) etbWatcher ⟨0⟩ ⟨0⟩) ⟨0⟩ 6
  let bearId := (asOnBattlefield g0 "Grizzly Bear Test").get!.id
  let (g1, watchWingsId) := asAttachPermanent g0 ltbAndOtherEtbSwapAura ⟨0⟩ ⟨0⟩ bearId
  let g2 := addToHand g1 etbDrawAura ⟨0⟩
  let etbAuraId := (handCardNamed g2 ⟨0⟩ "Cartouche of Drawing Test").id
  let life0 := (g2.player ⟨0⟩).life
  let handBefore := (g2.player ⟨0⟩).hand.size
  -- Activate Watcher Wings Aura swap; verify Counterspell cannot target it while Stifle can.
  let g3 := asAddAllMana (addToHand (addToHand g2 counterspellCard ⟨1⟩) stifleSpell ⟨1⟩) ⟨1⟩ 4
  let gAct := mustApply (mustApply g3 ⟨0⟩ (.activate watchWingsId 0)) ⟨0⟩ .pay
  let gOppPrio := mustApply gAct ⟨0⟩ .pass
  let csId := (handCardNamed gOppPrio ⟨1⟩ "Counterspell Test").id
  let stId := (handCardNamed gOppPrio ⟨1⟩ "Stifle Test").id
  let csCantTarget := !gOppPrio.canCastFrontFace ⟨1⟩ (gOppPrio.object! csId)
  let stifleCan := gOppPrio.canCastFrontFace ⟨1⟩ (gOppPrio.object! stId)
  -- Branch A: opponent counters with Stifle → no swap occurs.
  let abStackId := gOppPrio.stack.back!.objectId
  let gStifled := asPassAll (mustApply (mustApply (mustApply gOppPrio ⟨1⟩ (.cast stId)) ⟨1⟩ (.target (.card abStackId))) ⟨1⟩ .pay)
  let stifledOk := (asOnBattlefield gStifled "Watcher Wings Test").any (·.attachedTo == some bearId) &&
    asInHand gStifled ⟨0⟩ "Cartouche of Drawing Test"
  -- Branch B: opponent passes → swap resolves in one batch!
  let gPrompt := asPassAll (mustApply gOppPrio ⟨1⟩ .pass)
  let gDone := asPassAll (mustApply gPrompt ⟨0⟩ (.choosePermanents #[etbAuraId]))
  -- Player 0 should have drawn 2 cards (1 from Cartouche ETB + 1 from Watcher Wings LTB, 0 from
  -- castWatcher since Aura swap is not casting), returned Watcher Wings (+1 hand, -1 Cartouche),
  -- gained 3 life from Constellation etbWatcher, and NOT gained 5 life from Watcher Wings's own
  -- `"Whenever another enchantment enters"` (since Watcher Wings left simultaneously).
  csCantTarget &&
  stifleCan &&
  stifledOk &&
  (gDone.player ⟨0⟩).hand.size == handBefore + 2 &&
  (gDone.player ⟨0⟩).life == life0 + 3 &&
  asInHand gDone ⟨0⟩ "Watcher Wings Test" &&
  (asOnBattlefield gDone "Cartouche of Drawing Test").any (·.attachedTo == some bearId)

#guard
  -- Non-targeting (CR 115.10a / 702.11b / 702.18a): bypasses Shroud (own) and Hexproof (opponent).
  let g0 := asAddBlueMana (addPermanent (addPermanent asMain shroudCreature ⟨0⟩ ⟨0⟩) hexproofCreature ⟨1⟩ ⟨1⟩) ⟨0⟩ 8
  let shroudId := (asOnBattlefield g0 "Shroud Guard Test").get!.id
  let hexId := (asOnBattlefield g0 "Hexproof Guard Test").get!.id
  let (g1, wShroudId) := asAttachPermanent g0 arcanumWings ⟨0⟩ ⟨0⟩ shroudId
  let g2 := addToHand g1 colossusAura ⟨0⟩
  let col1 := (handCardNamed g2 ⟨0⟩ "Colossus Mantle Test").id
  let gShr := asPassAll (mustApply (asActivate g2 ⟨0⟩ (g2.object! wShroudId)) ⟨0⟩ (.choosePermanents #[col1]))
  let (g3, wHexId) := asAttachPermanent gShr arcanumWings ⟨0⟩ ⟨0⟩ hexId
  let g4 := addToHand g3 colossusAura ⟨0⟩
  let col2 := (handCardNamed g4 ⟨0⟩ "Colossus Mantle Test").id
  let gHex := asPassAll (mustApply (asActivate g4 ⟨0⟩ (g4.object! wHexId)) ⟨0⟩ (.choosePermanents #[col2]))
  (asOnBattlefield gShr "Colossus Mantle Test").any (·.attachedTo == some shroudId) &&
  gHex.battlefield.any (fun o => o.name == "Colossus Mantle Test" && o.attachedTo == some hexId)

/-! ### 3. CR 702.65b No-Effect Guarantees (Official Examples 1 & 2 + Edge Cases) -/

#guard
  -- CR 702.65b Example 1: illegal hand Auras (Curse / wrong color filter / wrong controller filter /
  -- Protection CR 702.16c / Bestow creature CR 702.103a / MDFC back-face-only Aura CR 712.8a /
  -- Creature-Aura CR 303.4d) all result in no prompt and no effect.
  let g0 := asAddBlueMana (addPermanent asMain grizzlyBear ⟨0⟩ ⟨0⟩) ⟨0⟩ 4
  let bearId := (asOnBattlefield g0 "Grizzly Bear Test").get!.id
  let (g1, wId) := asAttachPermanent g0 arcanumWings ⟨0⟩ ⟨0⟩ bearId
  -- Put Curse (Enchant player), Red-Only Aura (Bear is green), Bestow creature, and MDFC back Aura in hand.
  let g2 := addToHand (addToHand (addToHand (addToHand g1 cursePlayerB ⟨0⟩) redOnlyAura ⟨0⟩) bestowCreature ⟨0⟩) mdfcBackAura ⟨0⟩
  let gRes1 := asActivate g2 ⟨0⟩ (g2.object! wId)
  let case1Ok := gRes1.pending == .none &&
    (asOnBattlefield gRes1 "Arcanum Wings").any (·.attachedTo == some bearId) &&
    asInHand gRes1 ⟨0⟩ "Curse of Heavy Doom Test" &&
    asInHand gRes1 ⟨0⟩ "Red-Only Mantle Test"
  -- Protection from white (CR 702.16c) blocks White Blessing Test.
  let gp0 := asAddBlueMana (addPermanent asMain proWhiteCreature ⟨0⟩ ⟨0⟩) ⟨0⟩ 4
  let pwId := (asOnBattlefield gp0 "Pro-White Knight Test").get!.id
  let (gp1, wpId) := asAttachPermanent gp0 arcanumWings ⟨0⟩ ⟨0⟩ pwId
  let gp2 := addToHand gp1 whiteBlessingAura ⟨0⟩
  let gpRes := asActivate gp2 ⟨0⟩ (gp2.object! wpId)
  let protOk := gpRes.pending == .none &&
    (asOnBattlefield gpRes "Arcanum Wings").any (·.attachedTo == some pwId) &&
    asInHand gpRes ⟨0⟩ "White Blessing Test"
  -- `"Enchant creature you control"` fails when Arcanum Wings enchants opponent's creature.
  let go0 := asAddBlueMana (addPermanent asMain grizzlyBear ⟨1⟩ ⟨1⟩) ⟨0⟩ 4
  let oppBearId := (asOnBattlefield go0 "Grizzly Bear Test").get!.id
  let (go1, woId) := asAttachPermanent go0 arcanumWings ⟨0⟩ ⟨0⟩ oppBearId
  let go2 := addToHand go1 yourCreatureAura ⟨0⟩
  let goRes := asActivate go2 ⟨0⟩ (go2.object! woId)
  let ctrlFilterOk := goRes.pending == .none &&
    (asOnBattlefield goRes "Arcanum Wings").any (·.attachedTo == some oppBearId) &&
    asInHand goRes ⟨0⟩ "Own-Creature Mantle Test"
  -- CR 303.4d: global `"Each enchantment is a 2/2 creature"` prevents hand Aura from enchanting.
  let gc0 := asAddBlueMana (addPermanent (addPermanent asMain grizzlyBear ⟨0⟩ ⟨0⟩) allEnchantmentsAreCreatures ⟨0⟩ ⟨0⟩) ⟨0⟩ 4
  let cBearId := (asOnBattlefield gc0 "Grizzly Bear Test").get!.id
  let (gc1, wcId) := asAttachPermanent gc0 arcanumWings ⟨0⟩ ⟨0⟩ cBearId
  let gc2 := addToHand gc1 colossusAura ⟨0⟩
  let gcRes := asActivate gc2 ⟨0⟩ (gc2.object! wcId)
  let creatureAuraBlocked := gcRes.pending == .none && asInHand gcRes ⟨0⟩ "Colossus Mantle Test"
  case1Ok && protOk && ctrlFilterOk && creatureAuraBlocked

#guard
  -- CR 702.65b Example 2 / CR 400.3 / CR 701.12d: Aura controlled by Player 0 but owned by Player 1
  -- resolves with no effect even when Player 0 holds a legal Aura card in hand.
  let g0 := asAddBlueMana (addPermanent asMain grizzlyBear ⟨0⟩ ⟨0⟩) ⟨0⟩ 4
  let bearId := (asOnBattlefield g0 "Grizzly Bear Test").get!.id
  let (g1, stolenWingsId) := asAttachPermanent g0 arcanumWings ⟨1⟩ ⟨0⟩ bearId
  let g2 := addToHand g1 colossusAura ⟨0⟩
  let gRes := asActivate g2 ⟨0⟩ (g2.object! stolenWingsId)
  gRes.pending == .none &&
  (asOnBattlefield gRes "Arcanum Wings").any (fun o => o.attachedTo == some bearId && o.owner == ⟨1⟩ && gRes.controlledBy o ⟨0⟩) &&
  asInHand gRes ⟨0⟩ "Colossus Mantle Test"

#guard
  -- Owner activates Aura swap, then opponent steals the Aura in response (Layer 2):
  -- since the ability's controller STILL owns the Aura, both halves are legal and swap succeeds!
  let g0 := asAddBlueMana (addPermanent asMain grizzlyBear ⟨0⟩ ⟨0⟩) ⟨0⟩ 4
  let bearId := (asOnBattlefield g0 "Grizzly Bear Test").get!.id
  let (g1, wingsId) := asAttachPermanent g0 arcanumWings ⟨0⟩ ⟨0⟩ bearId
  let g2 := addToHand g1 colossusAura ⟨0⟩
  let colId := (handCardNamed g2 ⟨0⟩ "Colossus Mantle Test").id
  let gAct := mustApply (mustApply g2 ⟨0⟩ (.activate wingsId 0)) ⟨0⟩ .pay
  let gStolen := gAct.createEffect (.layered (.objects #[wingsId]) (.control ⟨1⟩) .indefinite)
  let gPrompt := asPassAll gStolen
  let gDone := asPassAll (mustApply gPrompt ⟨0⟩ (.choosePermanents #[colId]))
  asInHand gDone ⟨0⟩ "Arcanum Wings" &&
  (asOnBattlefield gDone "Colossus Mantle Test").any (fun c => c.attachedTo == some bearId && gDone.controlledBy c ⟨0⟩)

#guard
  -- Double activation in response to itself & mid-stack phase-out (CR 702.26b / 400.7 / 702.65b).
  let g0 := asAddBlueMana (addPermanent asMain grizzlyBear ⟨0⟩ ⟨0⟩) ⟨0⟩ 8
  let bearId := (asOnBattlefield g0 "Grizzly Bear Test").get!.id
  let (g1, wingsId) := asAttachPermanent g0 arcanumWings ⟨0⟩ ⟨0⟩ bearId
  let g2 := addToHand (addToHand g1 colossusAura ⟨0⟩) whiteBlessingAura ⟨0⟩
  let colId := (handCardNamed g2 ⟨0⟩ "Colossus Mantle Test").id
  -- Activate Aura swap twice before resolving either.
  let gAct1 := mustApply (mustApply g2 ⟨0⟩ (.activate wingsId 0)) ⟨0⟩ .pay
  let gAct2 := mustApply (mustApply gAct1 ⟨0⟩ (.activate wingsId 0)) ⟨0⟩ .pay
  let gP1 := asPassAll gAct2
  let gDone := asPassAll (mustApply gP1 ⟨0⟩ (.choosePermanents #[colId]))
  -- First resolution swapped Arcanum Wings → Colossus Mantle; second saw original ObjectId gone
  -- and had no effect (White Blessing stayed in hand, Colossus Mantle stayed on Bear).
  let doubleActOk := gDone.pending == .none &&
    asInHand gDone ⟨0⟩ "Arcanum Wings" &&
    asInHand gDone ⟨0⟩ "White Blessing Test" &&
    (asOnBattlefield gDone "Colossus Mantle Test").any (·.attachedTo == some bearId)
  -- Phase out Arcanum Wings while Aura swap is on the stack → no effect.
  let gPh := mustApply (mustApply g2 ⟨0⟩ (.activate wingsId 0)) ⟨0⟩ .pay
  let gPh := gPh.phaseOut (gPh.object! wingsId)
  let gPhDone := asPassAll gPh
  let phaseOutOk := gPhDone.pending == .none &&
    asInHand gPhDone ⟨0⟩ "Colossus Mantle Test" &&
    (asOnBattlefield gPhDone "Colossus Mantle Test").isNone
  doubleActOk && phaseOutOk

/-! ### 4. Advanced Rules & Edge Cases -/

#guard
  -- Host legality evaluated WHILE outgoing Aura is still on battlefield:
  -- Arcanum Wings gives Bear flying; Skybound Mantle ("Enchant creature with flying") swaps in
  -- legally, then CR 704.5m SBA puts Skybound Mantle into graveyard since Bear lost flying!
  let g0 := asAddBlueMana (addPermanent asMain grizzlyBear ⟨0⟩ ⟨0⟩) ⟨0⟩ 4
  let bearId := (asOnBattlefield g0 "Grizzly Bear Test").get!.id
  let (g1, wingsId) := asAttachPermanent g0 arcanumWings ⟨0⟩ ⟨0⟩ bearId
  let g2 := addToHand g1 flyingOnlyAura ⟨0⟩
  let skyId := (handCardNamed g2 ⟨0⟩ "Skybound Mantle Test").id
  let gPrompt := asActivate g2 ⟨0⟩ (g2.object! wingsId)
  let gDone := asPassAll (mustApply gPrompt ⟨0⟩ (.choosePermanents #[skyId]))
  asInHand gDone ⟨0⟩ "Arcanum Wings" &&
  asInGraveyard gDone ⟨0⟩ "Skybound Mantle Test" &&
  (asOnBattlefield gDone "Skybound Mantle Test").isNone

#guard
  -- Token copy of Arcanum Wings owned & controlled by Player 0 (CR 111.7 / 704.5d):
  -- swap succeeds, Colossus Mantle attaches to Bear, and the token in hand ceases to exist via SBA.
  let tokenWings : CardDef := { arcanumWings with isToken := true }
  let g0 := asAddBlueMana (addPermanent asMain grizzlyBear ⟨0⟩ ⟨0⟩) ⟨0⟩ 4
  let bearId := (asOnBattlefield g0 "Grizzly Bear Test").get!.id
  let (g1, tokId) := asAttachPermanent g0 tokenWings ⟨0⟩ ⟨0⟩ bearId
  let g2 := addToHand g1 colossusAura ⟨0⟩
  let colId := (handCardNamed g2 ⟨0⟩ "Colossus Mantle Test").id
  let gPrompt := asActivate g2 ⟨0⟩ (g2.object! tokId)
  let gDone := asPassAll (mustApply gPrompt ⟨0⟩ (.choosePermanents #[colId]))
  (asOnBattlefield gDone "Colossus Mantle Test").any (·.attachedTo == some bearId) &&
  !asInHand gDone ⟨0⟩ "Arcanum Wings" &&
  (asOnBattlefield gDone "Arcanum Wings").isNone

#guard
  -- Player-attached Curse Aura swap (CR 701.12e / 303.4):
  -- Curse enchanting Player 1 swaps with another Curse in hand, rejecting creature Auras.
  let g0 := asAddAllMana asMain ⟨0⟩ 4
  let (g1, curseAId) := asAttachPlayer g0 cursePlayerA ⟨0⟩ ⟨0⟩ ⟨1⟩
  let g2 := addToHand (addToHand g1 cursePlayerB ⟨0⟩) colossusAura ⟨0⟩
  let curseBId := (handCardNamed g2 ⟨0⟩ "Curse of Heavy Doom Test").id
  let gPrompt := asActivate g2 ⟨0⟩ (g2.object! curseAId)
  let onlyCurseOffered := match gPrompt.pending with
    | .resolutionChoice _ (.chooseObjects spec) => spec.candidates == #[curseBId]
    | _ => false
  let gDone := asPassAll (mustApply gPrompt ⟨0⟩ (.choosePermanents #[curseBId]))
  onlyCurseOffered &&
  asInHand gDone ⟨0⟩ "Curse of Echoing Swap Test" &&
  (asOnBattlefield gDone "Curse of Heavy Doom Test").any (·.attachedToPlayer == some ⟨1⟩)

#guard
  -- Unattached permanent granted Aura swap (CR 702.65a / CR 303.4f–g):
  -- (a) Sole creature on board → no other legal host (since src leaves simultaneously) → no effect.
  let g0 := asAddBlueMana (addPermanent asMain grizzlyBear ⟨0⟩ ⟨0⟩) ⟨0⟩ 6
  let bear1Id := (asOnBattlefield g0 "Grizzly Bear Test").get!.id
  let gGrant := g0.createEffect (.layered (.objects #[bear1Id]) (.abilities { keywords := #[Keyword.auraSwap (CostSpec.ofMana { symbols := #[.generic 2, .colored .blue] })] } .none) .indefinite)
  let gSolo := addToHand gGrant colossusAura ⟨0⟩
  let gSoloDone := asActivate gSolo ⟨0⟩ (gSolo.object! bear1Id)
  let soloOk := gSoloDone.pending == .none &&
    (asOnBattlefield gSoloDone "Grizzly Bear Test").isSome &&
    asInHand gSoloDone ⟨0⟩ "Colossus Mantle Test"
  -- (b) Second creature on board → auto-attaches to Second Bear and returns Grizzly Bear to hand.
  let gTwo := addPermanent gSolo secondBear ⟨0⟩ ⟨0⟩
  let bear2Id := (asOnBattlefield gTwo "Second Bear Test").get!.id
  let colId := (handCardNamed gTwo ⟨0⟩ "Colossus Mantle Test").id
  let gTwoDone := asPassAll (mustApply (asActivate gTwo ⟨0⟩ (gTwo.object! bear1Id)) ⟨0⟩ (.choosePermanents #[colId]))
  let twoOk := asInHand gTwoDone ⟨0⟩ "Grizzly Bear Test" &&
    (asOnBattlefield gTwoDone "Colossus Mantle Test").any (·.attachedTo == some bear2Id)
  -- (c) Third creature also on board → prompts controller to choose host between Bear 2 & Bear 3.
  let gThree := addPermanent gTwo shroudCreature ⟨0⟩ ⟨0⟩
  let shroudId := (asOnBattlefield gThree "Shroud Guard Test").get!.id
  let gHostPrompt := asPassAll (mustApply (asActivate gThree ⟨0⟩ (gThree.object! bear1Id)) ⟨0⟩ (.choosePermanents #[colId]))
  let hostPromptOk := match gHostPrompt.pending with
    | .resolutionChoice p (.chooseObjects spec) =>
      p == ⟨0⟩ && spec.candidates.contains bear2Id && spec.candidates.contains shroudId && !spec.candidates.contains bear1Id
    | _ => false
  let gThreeDone := asPassAll (mustApply gHostPrompt ⟨0⟩ (.choosePermanents #[shroudId]))
  soloOk && twoOk && hostPromptOk &&
  asInHand gThreeDone ⟨0⟩ "Grizzly Bear Test" &&
  (asOnBattlefield gThreeDone "Colossus Mantle Test").any (·.attachedTo == some shroudId)

#guard
  -- Interactive ETB replacement pause during Aura swap (CR 614.1c / 616.1):
  -- Swapping blue Arcanum Wings for Ward of Choice and choosing blue completes in one batch
  -- so Arcanum Wings cleanly returns to hand (instead of falling off to graveyard) and Bear has
  -- protection from blue while Ward of Choice stays attached.
  let g0 := asAddBlueMana (addPermanent asMain grizzlyBear ⟨0⟩ ⟨0⟩) ⟨0⟩ 4
  let bearId := (asOnBattlefield g0 "Grizzly Bear Test").get!.id
  let (g1, wingsId) := asAttachPermanent g0 arcanumWings ⟨0⟩ ⟨0⟩ bearId
  let g2 := addToHand g1 chooseColorProtAura ⟨0⟩
  let wardId := (handCardNamed g2 ⟨0⟩ "Ward of Choice Test").id
  let gPick := asPassAll (mustApply (asActivate g2 ⟨0⟩ (g2.object! wingsId)) ⟨0⟩ (.choosePermanents #[wardId]))
  let gDone := match gPick.pending with
    | .chooseReplacement p choices =>
      let blueChoice? := choices.find? fun rid =>
        match rid.kind with
        | .asEntersChooseColor .blue => true
        | _ => false
      match blueChoice? with
      | some rid => asPassAll (mustApply gPick p (.chooseReplacement rid))
      | none => gPick
    | _ => gPick
  let wingsInHand := handCardNamed gDone ⟨0⟩ "Arcanum Wings"
  asInHand gDone ⟨0⟩ "Arcanum Wings" &&
  !asInGraveyard gDone ⟨0⟩ "Arcanum Wings" &&
  (asOnBattlefield gDone "Ward of Choice Test").any (·.attachedTo == some bearId) &&
  gDone.protectedFrom (gDone.object! bearId) wingsInHand

#guard
  -- Leave-battlefield replacement (CR 614.6): outgoing Aura exiled instead of returning to hand,
  -- while incoming Aura still enters attached to the host.
  let g0 := asAddBlueMana (addPermanent asMain grizzlyBear ⟨0⟩ ⟨0⟩) ⟨0⟩ 4
  let bearId := (asOnBattlefield g0 "Grizzly Bear Test").get!.id
  let (g1, flId) := asAttachPermanent g0 fleetingSwapAura ⟨0⟩ ⟨0⟩ bearId
  let exileRepl : ReplacementSpec := {
    id := { kind := .exileIfLeavesBattlefield, object := some flId }
    source := some flId
    controller := some ⟨0⟩
    affectedPlayer := ⟨0⟩
    kind := .exileIfLeavesBattlefield flId
  }
  let g1 := g1.createEffect (.replacement exileRepl (.whileInZone flId .battlefield))
  let g2 := addToHand g1 colossusAura ⟨0⟩
  let colId := (handCardNamed g2 ⟨0⟩ "Colossus Mantle Test").id
  let gDone := asPassAll (mustApply (asActivate g2 ⟨0⟩ (g2.object! flId)) ⟨0⟩ (.choosePermanents #[colId]))
  asInExile gDone "Fleeting Swap Wings Test" &&
  !asInHand gDone ⟨0⟩ "Fleeting Swap Wings Test" &&
  (asOnBattlefield gDone "Colossus Mantle Test").any (·.attachedTo == some bearId)

#guard
  -- CR 702.65b / CR 701.12a: Incoming non-cast exile replacement (`exileIfNotCast`) prevents
  -- the incoming Aura from entering the battlefield -> the ability has no effect and BOTH cards
  -- stay in their original zones (nothing exiled, `replayEvents` deterministic), both with one
  -- exiler and with two competing exilers.
  let g0 := asAddBlueMana (addPermanent (addPermanent asMain grizzlyBear ⟨0⟩ ⟨0⟩) enchantmentContainment ⟨1⟩ ⟨1⟩) ⟨0⟩ 4
  let bearId := (asOnBattlefield g0 "Grizzly Bear Test").get!.id
  let (g1, wingsId) := asAttachPermanent g0 arcanumWings ⟨0⟩ ⟨0⟩ bearId
  let g2 := addToHand g1 colossusAura ⟨0⟩
  let colId := (handCardNamed g2 ⟨0⟩ "Colossus Mantle Test").id
  let gDone := asPassAll (mustApply (asActivate g2 ⟨0⟩ (g2.object! wingsId)) ⟨0⟩ (.choosePermanents #[colId]))
  let gRep := Game.replayEvents gDone.events
  let replayOk :=
    (asOnBattlefield gRep "Arcanum Wings").any (·.attachedTo == some bearId) &&
    asInHand gRep ⟨0⟩ "Colossus Mantle Test" &&
    !asInExile gRep "Colossus Mantle Test"
  let singleOk :=
    gDone.pending == .none &&
    (asOnBattlefield gDone "Arcanum Wings").any (·.attachedTo == some bearId) &&
    asInHand gDone ⟨0⟩ "Colossus Mantle Test" &&
    !asInHand gDone ⟨0⟩ "Arcanum Wings" &&
    !asInExile gDone "Colossus Mantle Test" &&
    !asInExile gDone "Arcanum Wings" &&
    replayOk
  -- Two competing `exileIfNotCast` permanents: still no prompt and both cards remain unmoved.
  let gTwo := addPermanent g2 enchantmentContainment ⟨1⟩ ⟨1⟩
  let gTwoDone := asPassAll (mustApply (asActivate gTwo ⟨0⟩ (gTwo.object! wingsId)) ⟨0⟩ (.choosePermanents #[colId]))
  let twoOk :=
    gTwoDone.pending == .none &&
    (asOnBattlefield gTwoDone "Arcanum Wings").any (·.attachedTo == some bearId) &&
    asInHand gTwoDone ⟨0⟩ "Colossus Mantle Test" &&
    !asInExile gTwoDone "Colossus Mantle Test"
  -- Bound `"If you do"` step reports `succeeded := false` when `exileIfNotCast` blocks the swap.
  let gb0 := asAddBlueMana (addPermanent (addPermanent asMain grizzlyBear ⟨0⟩ ⟨0⟩) enchantmentContainment ⟨1⟩ ⟨1⟩) ⟨0⟩ 4
  let bBearId := (asOnBattlefield gb0 "Grizzly Bear Test").get!.id
  let (gb1, bWingsId) := asAttachPermanent gb0 boundSwapWings ⟨0⟩ ⟨0⟩ bBearId
  let gb2 := addToHand gb1 colossusAura ⟨0⟩
  let bColId := (handCardNamed gb2 ⟨0⟩ "Colossus Mantle Test").id
  let life0 := (gb2.player ⟨0⟩).life
  let gbDone := asPassAll (mustApply (asActivate gb2 ⟨0⟩ (gb2.object! bWingsId)) ⟨0⟩ (.choosePermanents #[bColId]))
  let boundBlockedOk :=
    gbDone.pending == .none &&
    (gbDone.player ⟨0⟩).life == life0 &&
    (asOnBattlefield gbDone "Bound Swap Wings Test").any (·.attachedTo == some bBearId) &&
    asInHand gbDone ⟨0⟩ "Colossus Mantle Test"
  singleOk && twoOk && boundBlockedOk

#guard
  -- CR 702.65b / CR 701.12a / CR 616.1: Interactive ETB pause (`asEntersMayCopy`) via
  -- `WorkStep.finishAuraSwap` waits for incoming entry completion before returning the outgoing
  -- permanent or delivering `StepOutcome`:
  -- (a) Copying `Wild Land Aura Test` (`Enchant land`) onto Grizzly Bear fails CR 303.4f
  --     (`stayInOriginNoAuraHost`) -> Mirage Aura stays in hand, Bound Swap Wings stays on Bear,
  --     and bound `"If you do"` gains 0 life (`succeeded := false`).
  -- (b) Declining copy lets Mirage Aura enter attached to Grizzly Bear -> `WorkStep.finishAuraSwap`
  --     returns Bound Swap Wings to hand and bound `"If you do"` gains 7 life (`succeeded := true`).
  -- (c) Direct `finishAuraSwap` guard when the incoming hand card moved to exile instead of the
  --     battlefield skips returning `srcId` to hand.
  let g0 := asAddBlueMana (addPermanent (addPermanent asMain grizzlyBear ⟨0⟩ ⟨0⟩) basicForest ⟨0⟩ ⟨0⟩) ⟨0⟩ 4
  let bearId := (asOnBattlefield g0 "Grizzly Bear Test").get!.id
  let forestId := (asOnBattlefield g0 "Forest Test").get!.id
  let (g1, landAuraId) := asAttachPermanent g0 landOnlyAura ⟨0⟩ ⟨0⟩ forestId
  let (g2, wingsId) := asAttachPermanent g1 boundSwapWings ⟨0⟩ ⟨0⟩ bearId
  let g3 := addToHand g2 cloneAura ⟨0⟩
  let mirageId := (handCardNamed g3 ⟨0⟩ "Mirage Aura Test").id
  let life0 := (g3.player ⟨0⟩).life
  let gPaused := asPassAll (mustApply (asActivate g3 ⟨0⟩ (g3.object! wingsId)) ⟨0⟩ (.choosePermanents #[mirageId]))
  let pauseBranchesOk : Bool :=
    match gPaused.pending with
    | .chooseReplacement p choices =>
      let copyLand? := choices.find? fun (rid : ReplacementId) =>
        rid.kind == .entersAsCopy && rid.grantor == some landAuraId
      let decline? := choices.find? fun (rid : ReplacementId) =>
        rid.kind == .declineEntersAsCopy
      match copyLand?, decline? with
      | some copyRid, some declineRid =>
        -- While paused, outgoing Aura has NOT returned yet and `"If you do"` has NOT fired yet.
        let midOk :=
          (asOnBattlefield gPaused "Bound Swap Wings Test").any (·.attachedTo == some bearId) &&
          asInHand gPaused ⟨0⟩ "Mirage Aura Test" &&
          (gPaused.player ⟨0⟩).life == life0
        let gFail := asPassAll (mustApply gPaused p (.chooseReplacement copyRid))
        let fOk :=
          gFail.pending == .none &&
          (asOnBattlefield gFail "Bound Swap Wings Test").any (·.attachedTo == some bearId) &&
          asInHand gFail ⟨0⟩ "Mirage Aura Test" &&
          !asInHand gFail ⟨0⟩ "Bound Swap Wings Test" &&
          (gFail.player ⟨0⟩).life == life0
        let gOk := asPassAll (mustApply gPaused p (.chooseReplacement declineRid))
        let sOk :=
          gOk.pending == .none &&
          asInHand gOk ⟨0⟩ "Bound Swap Wings Test" &&
          (asOnBattlefield gOk "Mirage Aura Test").any (·.attachedTo == some bearId) &&
          (gOk.player ⟨0⟩).life == life0 + 7
        midOk && fOk && sOk
      | _, _ => false
    | _ => false
  -- (c) Direct `finishAuraSwap` when `mirageId` was moved to exile (not `.battlefield`):
  --     `followMovedToZone? mirageId (· == .battlefield)` is `none`, so `wingsId` stays on Bear.
  let (gExiled, _) := g3.move mirageId .exile none (verb := some .exile) (actor := some ⟨0⟩)
  let gAfterDirect := gExiled.finishAuraSwap ⟨0⟩ wingsId mirageId "Bound Swap Wings Test" "Mirage Aura Test"
    (.oneShotEffect none none (some ⟨0⟩))
  let directOk :=
    (asOnBattlefield gAfterDirect "Bound Swap Wings Test").any (·.attachedTo == some bearId) &&
    !asInHand gAfterDirect ⟨0⟩ "Bound Swap Wings Test" &&
    asInExile gAfterDirect "Mirage Aura Test"
  pauseBranchesOk && directOk

#guard
  -- Non-mana cost (`Aura swap—Pay 2 life`), multi-instance Aura swap, Layer-6 removals,
  -- `Max speed — Aura swap` battlefield-only zone scope (CR 702.178b), Morph masking (CR 708.2a).
  let g0 := asAddAllMana (addPermanent asMain grizzlyBear ⟨0⟩ ⟨0⟩) ⟨0⟩ 4
  let bearId := (asOnBattlefield g0 "Grizzly Bear Test").get!.id
  let (g1, nmId) := asAttachPermanent g0 nonManaSwapAura ⟨0⟩ ⟨0⟩ bearId
  let g2 := addToHand g1 colossusAura ⟨0⟩
  let colId := (handCardNamed g2 ⟨0⟩ "Colossus Mantle Test").id
  let life0 := (g2.player ⟨0⟩).life
  let gNmDone := asPassAll (mustApply (asActivate g2 ⟨0⟩ (g2.object! nmId)) ⟨0⟩ (.choosePermanents #[colId]))
  let nonManaOk := (gNmDone.player ⟨0⟩).life == life0 - 2 &&
    asInHand gNmDone ⟨0⟩ "Blood Swap Wings Test" &&
    (asOnBattlefield gNmDone "Colossus Mantle Test").any (·.attachedTo == some bearId)
  -- Multi-instance: activate second instance (`Aura swap {1}{W}`, index 1).
  let (gm1, mId) := asAttachPermanent g0 multiInstanceSwapAura ⟨0⟩ ⟨0⟩ bearId
  let gm2 := addToHand gm1 colossusAura ⟨0⟩
  let mColId := (handCardNamed gm2 ⟨0⟩ "Colossus Mantle Test").id
  let gmDone := asPassAll (mustApply (asActivate gm2 ⟨0⟩ (gm2.object! mId) 1) ⟨0⟩ (.choosePermanents #[mColId]))
  let multiOk := asInHand gmDone ⟨0⟩ "Dual Swap Wings Test" &&
    (asOnBattlefield gmDone "Colossus Mantle Test").any (·.attachedTo == some bearId)
  -- Layer-6 wildcard removal strips both instances; exact removal preserves distinct cost.
  let gmWild := gm1.createEffect (.layered (.objects #[mId]) (.abilities {} (.loseKeywords #[.auraSwap {}])) .indefinite)
  let gmExact := gm1.createEffect (.layered (.objects #[mId]) (.abilities {} (.loseKeywords #[.auraSwap (CostSpec.ofMana { symbols := #[.generic 2, .colored .blue] })])) .indefinite)
  let l6Ok := !gmWild.hasAuraSwap (gmWild.object! mId) &&
    gmExact.hasAuraSwap (gmExact.object! mId) &&
    (gmExact.auraSwapCosts (gmExact.object! mId)).size == 1
  -- `Max speed — Aura swap {1}{U}` functions on battlefield at speed 4, never in hand (CR 702.178b).
  let speedSwap := fromOracle [
    "Speed Swap Test", "{1}{U}", "Enchantment — Aura", "Enchant creature",
    "Max speed — This Aura has aura swap {1}{U}."
  ]
  let gs0 := asWithSpeed (addToHand asMain speedSwap ⟨0⟩) ⟨0⟩ 4
  let gsHandId := (handCardNamed gs0 ⟨0⟩ "Speed Swap Test").id
  let gsBf := addPermanent gs0 speedSwap ⟨0⟩ ⟨0⟩
  let gsBfId := (asOnBattlefield gsBf "Speed Swap Test").get!.id
  let speedScopeOk := !gs0.hasAuraSwap (gs0.object! gsHandId) && gsBf.hasAuraSwap (gsBf.object! gsBfId)
  nonManaOk && multiOk && l6Ok && speedScopeOk

#guard
  -- Resolution-time check (2007-05-01 Gatherer ruling):
  -- (a) Activate with empty hand, draw Colossus Mantle in response → swap succeeds on resolution.
  -- (b) Activate with Colossus Mantle in hand, lose it before resolution → no effect.
  let g0 := asAddBlueMana (addPermanent asMain grizzlyBear ⟨0⟩ ⟨0⟩) ⟨0⟩ 4
  let bearId := (asOnBattlefield g0 "Grizzly Bear Test").get!.id
  let (g1, wingsId) := asAttachPermanent g0 arcanumWings ⟨0⟩ ⟨0⟩ bearId
  -- Branch A: empty hand at activation; Colossus Mantle enters hand while ability is on stack.
  let gActA := mustApply (mustApply g1 ⟨0⟩ (.activate wingsId 0)) ⟨0⟩ .pay
  let gDrawn := addToHand gActA colossusAura ⟨0⟩
  let colAId := (handCardNamed gDrawn ⟨0⟩ "Colossus Mantle Test").id
  let gPromptA := asPassAll gDrawn
  let gDoneA := asPassAll (mustApply gPromptA ⟨0⟩ (.choosePermanents #[colAId]))
  let drawInRespOk := asInHand gDoneA ⟨0⟩ "Arcanum Wings" &&
    (asOnBattlefield gDoneA "Colossus Mantle Test").any (·.attachedTo == some bearId)
  -- Branch B: Colossus Mantle in hand at activation, exiled from hand before resolution → no effect.
  let gB0 := addToHand g1 colossusAura ⟨0⟩
  let colBId := (handCardNamed gB0 ⟨0⟩ "Colossus Mantle Test").id
  let gActB := mustApply (mustApply gB0 ⟨0⟩ (.activate wingsId 0)) ⟨0⟩ .pay
  let (gExiled, _) := gActB.move colBId .exile none
  let gDoneB := asPassAll gExiled
  let lostInRespOk := gDoneB.pending == .none &&
    (asOnBattlefield gDoneB "Arcanum Wings").any (·.attachedTo == some bearId) &&
    asInExile gDoneB "Colossus Mantle Test"
  drawInRespOk && lostInRespOk

#guard
  -- Unattached permanent granted Aura swap with player-only Curse (2 legal players -> player prompt)
  -- and mixed creature-or-player Aura (object + player hosts -> mode prompt via auraSwapAttachAny).
  let enchantAnyAura := fromOracle [
    "Universal Mantle Test", "{2}{U}", "Enchantment — Aura",
    "Enchant creature or player",
    "Aura swap {2}{U}"
  ]
  let g0 := asAddAllMana (addPermanent asMain grizzlyBear ⟨0⟩ ⟨0⟩) ⟨0⟩ 6
  let bear1Id := (asOnBattlefield g0 "Grizzly Bear Test").get!.id
  let gGrant := g0.createEffect (.layered (.objects #[bear1Id]) (.abilities { keywords := #[Keyword.auraSwap (CostSpec.ofMana { symbols := #[.generic 1, .colored .blue] })] } .none) .indefinite)
  -- (a) Curse in hand with 2 living players: prompts player choice, attaches to Player 1.
  let gCurse := addToHand gGrant cursePlayerB ⟨0⟩
  let cId := (handCardNamed gCurse ⟨0⟩ "Curse of Heavy Doom Test").id
  let gCursePrompt := asPassAll (mustApply (asActivate gCurse ⟨0⟩ (gCurse.object! bear1Id)) ⟨0⟩ (.choosePermanents #[cId]))
  let cursePlayerPromptOk := match gCursePrompt.pending with
    | .resolutionChoice p (.chooseOption (.player pls _ _)) => p == ⟨0⟩ && pls.size == 2
    | _ => false
  let gCurseDone := asPassAll (mustApply gCursePrompt ⟨0⟩ (.chooseMode 1))
  let curseAttachOk := asInHand gCurseDone ⟨0⟩ "Grizzly Bear Test" &&
    (asOnBattlefield gCurseDone "Curse of Heavy Doom Test").any (·.attachedToPlayer == some ⟨1⟩)
  -- (b) Mixed creature-or-player Aura with a second creature + 2 players: prompts mode choice.
  let gMix := addToHand (addPermanent gGrant secondBear ⟨0⟩ ⟨0⟩) enchantAnyAura ⟨0⟩
  let bear2Id := (asOnBattlefield gMix "Second Bear Test").get!.id
  let uId := (handCardNamed gMix ⟨0⟩ "Universal Mantle Test").id
  let gMixPrompt := asPassAll (mustApply (asActivate gMix ⟨0⟩ (gMix.object! bear1Id)) ⟨0⟩ (.choosePermanents #[uId]))
  let mixModePromptOk := match gMixPrompt.pending with
    | .resolutionChoice p (.chooseOption (.mode _ avail _)) => p == ⟨0⟩ && avail.size == 3
    | _ => false
  -- Mode 0 is the permanent host (Second Bear), mode 2 is Player 1.
  let gMixObj := asPassAll (mustApply gMixPrompt ⟨0⟩ (.chooseMode 0))
  let gMixPl := asPassAll (mustApply gMixPrompt ⟨0⟩ (.chooseMode 2))
  let mixObjOk := asInHand gMixObj ⟨0⟩ "Grizzly Bear Test" &&
    (asOnBattlefield gMixObj "Universal Mantle Test").any (·.attachedTo == some bear2Id)
  let mixPlOk := asInHand gMixPl ⟨0⟩ "Grizzly Bear Test" &&
    (asOnBattlefield gMixPl "Universal Mantle Test").any (·.attachedToPlayer == some ⟨1⟩)
  asRoundtripOk enchantAnyAura &&
  cursePlayerPromptOk && curseAttachOk && mixModePromptOk && mixObjOk && mixPlOk

#guard
  -- Locks, Morph masking (CR 708.2a), Layer-1a copy, & CR 734.1 illegal proposal guards:
  -- *Pithing Needle* naming Arcanum Wings blocks Aura swap (non-mana activated ability);
  -- Split Second on the stack blocks Aura swap (CR 702.61b);
  -- Face-down Morph hides Aura swap (CR 708.2a);
  -- Unpayable non-mana cost rejects activation without mutating state (CR 602.2 / 734.1).
  let splitSecondSpell := fromOracle [
    "Split Second Bolt Test", "{R}", "Instant", "Split second",
    "This spell deals 1 damage to any target."
  ]
  let morphSwapCard := fromOracle [
    "Hidden Swap Test", "{1}{U}", "Enchantment — Aura", "Enchant creature",
    "Aura swap {2}{U}", "Morph {2}"
  ]
  let sacGoblinSwap := fromOracle [
    "Goblin Swap Test", "{1}{R}", "Enchantment — Aura", "Enchant creature",
    "Aura swap—Sacrifice a Goblin"
  ]
  let g0 := asAddAllMana (addPermanent asMain grizzlyBear ⟨0⟩ ⟨0⟩) ⟨0⟩ 6
  let bearId := (asOnBattlefield g0 "Grizzly Bear Test").get!.id
  let (g1, wingsId) := asAttachPermanent g0 arcanumWings ⟨0⟩ ⟨0⟩ bearId
  -- Pithing Needle rule (`unlessMana := true`) blocking Arcanum Wings blocks Aura swap (non-mana).
  let gNeedle := g1.createEffect (.gameRule (.cantActivateAbilitiesOf wingsId true) .indefinite)
  let wingsAb := arcanumWings.allActivatedAbilities[0]!
  let needleBlocks := !gNeedle.canActivate ⟨0⟩ (gNeedle.object! wingsId) wingsAb
  -- Split Second spell on stack blocks Aura swap activation (CR 702.61b).
  let gSplit0 := addToHand g1 splitSecondSpell ⟨0⟩
  let ssId := (handCardNamed gSplit0 ⟨0⟩ "Split Second Bolt Test").id
  let gSplit := mustApply (mustApply (mustApply gSplit0 ⟨0⟩ (.cast ssId)) ⟨0⟩ (.target (.player ⟨1⟩))) ⟨0⟩ .pay
  let splitBlocks := !gSplit.canActivate ⟨0⟩ (gSplit.object! wingsId) wingsAb
  -- Face-down Morph permanent hides Aura swap (CR 708.2a).
  let (gMorph, mf) := g0.allocObject morphSwapCard ⟨0⟩ .battlefield (some ⟨0⟩) (status := { faceDown := true })
  let morphMasked := !gMorph.hasAuraSwap (gMorph.object! mf.id)
  -- Unpayable non-mana cost (`Sacrifice a Goblin` with no Goblin) rejects activation cleanly.
  let (gGob, gobAuraId) := asAttachPermanent g0 sacGoblinSwap ⟨0⟩ ⟨0⟩ bearId
  let gobAb := sacGoblinSwap.allActivatedAbilities[0]!
  let unpayableBlocked := !gGob.canActivate ⟨0⟩ (gGob.object! gobAuraId) gobAb &&
    asIsErr (gGob.applyAction ⟨0⟩ (.activate gobAuraId 0))
  needleBlocks && splitBlocks && morphMasked && unpayableBlocked

#guard
  -- 3-Player FFA (CR 800.4a mid-prompt departure) & Two-Headed Giant (CR 810.5) ownership isolation:
  -- (a) 3P FFA: Player 0 activates Aura swap, pauses at hand-card pick, then concedes (CR 800.4a)
  -- -> pending prompt clears cleanly and game continues for Players 1 & 2.
  let g3p0 := asAddBlueMana (addPermanent (emptyHand (skipTo miniThreePlayer .precombatMain 60) ⟨0⟩) grizzlyBear ⟨1⟩ ⟨1⟩) ⟨0⟩ 4
  let b3Id := (asOnBattlefield g3p0 "Grizzly Bear Test").get!.id
  let (g3p1, w3Id) := asAttachPermanent g3p0 arcanumWings ⟨0⟩ ⟨0⟩ b3Id
  let g3p2 := addToHand g3p1 colossusAura ⟨0⟩
  let g3pPrompt := asActivate g3p2 ⟨0⟩ (g3p2.object! w3Id)
  let g3pAfterConcede := mustApply g3pPrompt ⟨0⟩ .concede
  let ffaDepartOk := !g3pAfterConcede.over &&
    g3pAfterConcede.pending == .none &&
    !g3pAfterConcede.stillInGame ⟨0⟩ &&
    (asOnBattlefield g3pAfterConcede "Grizzly Bear Test").isSome &&
    (asOnBattlefield g3pAfterConcede "Arcanum Wings").isNone
  -- (b) 2HG: teammate ⟨1⟩'s owned Arcanum Wings controlled by ⟨0⟩ STILL fails CR 702.65b Example 2
  -- because hands are owned per-player (CR 400.3 / 810.5).
  let g2hg0 := asAddBlueMana (addPermanent (emptyHand (emptyHand (skipTo miniTwoHeadedGiant .precombatMain 60) ⟨0⟩) ⟨1⟩) grizzlyBear ⟨0⟩ ⟨0⟩) ⟨0⟩ 4
  let b2Id := (asOnBattlefield g2hg0 "Grizzly Bear Test").get!.id
  let (g2hg1, teamWingsId) := asAttachPermanent g2hg0 arcanumWings ⟨1⟩ ⟨0⟩ b2Id
  let g2hg2 := addToHand g2hg1 colossusAura ⟨0⟩
  let g2hgDone := asActivate g2hg2 ⟨0⟩ (g2hg2.object! teamWingsId)
  let twoHgOk := g2hgDone.pending == .none &&
    (asOnBattlefield g2hgDone "Arcanum Wings").any (·.attachedTo == some b2Id) &&
    asInHand g2hgDone ⟨0⟩ "Colossus Mantle Test"
  ffaDepartOk && twoHgOk

#guard
  -- Agent heuristic (`Agent.choose`): activates Arcanum Wings (MV 2) to swap into Colossus Mantle
  -- (MV 8), and does NOT activate or loop when holding equal/lower-MV White Blessing (MV 2) or
  -- illegal Curse.
  let g0 := asAddBlueMana (addPermanent asMain grizzlyBear ⟨0⟩ ⟨0⟩) ⟨0⟩ 4
  let bearId := (asOnBattlefield g0 "Grizzly Bear Test").get!.id
  let (g1, wingsId) := asAttachPermanent g0 arcanumWings ⟨0⟩ ⟨0⟩ bearId
  -- With Colossus Mantle (MV 8 > MV 2): agent activates Aura swap and picks Colossus Mantle.
  let gHigh := addToHand g1 colossusAura ⟨0⟩
  let activatesHigh := match Agent.choose gHigh ⟨0⟩ with
    | some (.activate id 0) => id == wingsId
    | _ => false
  let gHighPrompt := asActivate gHigh ⟨0⟩ (gHigh.object! wingsId)
  let colId := (handCardNamed gHigh ⟨0⟩ "Colossus Mantle Test").id
  let picksColossus := match Agent.choose gHighPrompt ⟨0⟩ with
    | some (.choosePermanents ids) => ids == #[colId]
    | _ => false
  -- With equal-MV White Blessing (MV 2) only: agent does NOT waste mana / loop Aura swap.
  let gEq := addToHand g1 whiteBlessingAura ⟨0⟩
  let skipsEqual := match Agent.choose gEq ⟨0⟩ with
    | some (.activate id _) => id != wingsId
    | _ => true
  activatesHigh && picksColossus && skipsEqual

end Mtg.Engine.Tests.AuraSwap
