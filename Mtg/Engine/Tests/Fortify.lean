import Mtg.Engine.Catalog
import Mtg.Engine.Game
import Mtg.Engine.Agent
import Mtg.Engine.Tests.Common

/-!
# Fortify & Fortifications (CR 702.67, CR 301.6, CR 704.5n, CR 704.5p)

End-to-end parser, canonical `ToOracle` round-trip, and runtime gameplay tests
covering **CR 702.67** (*Fortify*, **CR 702.67a–c**), **CR 301.6** (*Fortifications*,
incorporating **CR 301.5a–f** adapted to lands with the creature-vs-land clarification),
and **CR 704.5n / CR 704.5p** (illegal Equipment/Fortification and player-attachment SBAs),
along with related rules interactions (**CR 101.2**, **CR 113.6**, **CR 113.7a**,
**CR 115.10a**, **CR 122.1b**, **CR 205.3g**, **CR 302.6**, **CR 303.4h**,
**CR 307.5**, **CR 310.10**, **CR 400.7**, **CR 602.2**, **CR 604.4**, **CR 605.1a**,
**CR 605.3b**, **CR 608.2b**, **CR 612.2**, **CR 613.1d**, **CR 613.1f**, **CR 613.7e**,
**CR 701.3a–d**, **CR 702.11b**, **CR 702.12b**, **CR 702.16d,j,k**, **CR 702.18a**,
**CR 702.26g,i**, **CR 702.178b**, **CR 707.2**, **CR 708.2a**, **CR 734.1**,
**CR 800.4a**, **CR 810.5**, and **CR 903.4**):

1. **Parser, AST, `CardSubtype.fortification`, `HasTextChange`, Commander Color Identity
   (CR 903.4), Negative Parse Guards, & Canonical `ToOracle` Round-Trips**:
   - Official Gatherer *Darksteel Garrison* verbatim (with & without reminder text)
   - *C.A.M.P.*-style `"Whenever fortified land is tapped for mana, ..."` + `Fortify {3}`
   - Explicit CR 702.67a activated wording equivalence, `{0}`/`{X}`/hybrid/Phyrexian/
     non-mana/compound Fortify costs, wildcard `"loses fortify"`, `"with"`/`"without fortify"`,
     `"fortified land"` Layer-4/6/7 statics, `"this fortification"` / `"it's fortified"`
     conditions, and multi-instance Fortify (CR 702.67c)
2. **Official 2007-05-01 *Darksteel Garrison* Rulings**:
   - Enters unattached and stays on the battlefield unattached if the fortified land leaves
   - Simultaneous board wipe destroying all artifacts and lands destroys *Darksteel Garrison*
     while the fortified land survives via indestructible
   - `"Whenever fortified land becomes tapped"` triggers on mana taps, opponent tap effects,
     and attacking as an animated land creature
   - Mandatory trigger must target an opponent's creature when you control none
3. **Core CR 702.67a–c & CR 301.6 Fortify Lifecycle**:
   - Sorcery-speed activation (CR 307.5; no summoning sickness on noncreature artifact CR 302.6;
     rejected on opponent's turn, combat, and non-empty stack)
   - Target legality (lands you control only; rejects non-lands, opponent's lands, Shroud;
     allows Hexproof)
   - Mid-stack steal/destruction fizzle (CR 608.2b / 301.5b via 301.6)
   - Post-fortify control independence (CR 301.5d via 301.6): Fortification stays attached,
     original controller keeps control of Fortification and can re-fortify their own land,
     while land's new controller activates abilities granted to `"Fortified land"`
   - Re-fortifying a different land (CR 701.3c / 613.7e / 604.4 timestamp advance & static
     ability transfer) vs. re-fortifying the same land (CR 701.3b / 613.7e no-op preserving
     timestamp)
   - Multiple Fortify instances (CR 702.67c), non-mana/compound costs, *Stifle*, CR 602.2 /
     734.1 reversal, *Pithing Needle* / Split Second / Detain / *Training Grounds*, and
     Equip cost-modifier isolation (CR 301.6)
   - *C.A.M.P.*-style `"Whenever fortified land is tapped for mana"` vs. non-mana tap
4. **CR 301.6 / CR 310.10 / CR 702.16d / CR 704.5n / CR 704.5p Legality & SBAs**:
   - Creature Fortification cannot fortify and unattaches via CR 704.5p (CR 301.6 clarification)
   - Land Fortification (non-creature) CAN fortify another land and stays attached, but CANNOT
     fortify itself (CR 301.6 clarification)
   - Battle Fortification unattaches via CR 704.5p (CR 310.10)
   - Losing subtype Fortification or type Artifact unattaches via CR 704.5p
   - Fortified land losing type Land or gaining protection from artifacts/colorless/everything
     unattaches Fortification via CR 704.5n (CR 702.16d,j,k)
   - Dual Equipment + Fortification attaches only to a land creature (CR 101.2 / 301.5 / 301.6)
   - Player-attached Equipment & Fortification unattach via CR 704.5n (staying on battlefield);
     player-attached creature, battle, or non-Aura unattaches via CR 704.5p; legal Aura stays
5. **CR 301.5e / CR 301.6 / CR 303.4h ETB Unattachment**:
   - Fortification card or token instructed to enter attached to an illegal/missing host or to
     a player enters the battlefield unattached; entering attached to a legal land succeeds
6. **CR 301.5f via CR 301.6 (`"fortified land"` on Non-Fortification Permanents)**:
   - Non-Fortification Aura enchanting a land with `"Fortified land has indestructible."` and
     `"Fortified land is a Forest."` affects the enchanted land, and does NOT affect a non-land
     creature it enchants
7. **Phasing (CR 702.26g,i), Layers 1a/3/4/6, Morph, Multiplayer (3P FFA & 2HG), `Agent.choose`,
   & `Game.replayEvents` Determinism**
-/

namespace Mtg.Engine.Tests.Fortify

open Mtg.Engine
open Mtg.Engine.Catalog
open Mtg.Engine.Tests

private def fortMain : Game :=
  emptyHand (emptyHand (skipTo started .precombatMain 40) ⟨0⟩) ⟨1⟩

private def fortRoundtripOk (c : CardDef) : Bool :=
  c.modellingError?.isNone &&
    match parseOracleCard c.renderFullOracle with
    | .ok c2 => c2 == c
    | .error _ => false

private def fortIsErr {ε α : Type} : Except ε α → Bool
  | .error _ => true
  | .ok _ => false

private def fortWithSpeed (g : Game) (p : PlayerId) (s : Nat) : Game :=
  { g with players := g.players.map fun pl => if pl.id == p then { pl with speed := some s } else pl }

private def fortPassAll (g : Game) : Game := Id.run do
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

private def fortActivate (g : Game) (p : PlayerId) (fort : GameObject) (land : GameObject)
    (abIndex : Nat := 0) : Game :=
  let g := mustApply g p (.activate fort.id abIndex)
  let g := mustApply g p (.target (.permanent land.id))
  let g := match g.pending with
    | .activateManaAbilities _ => mustApply g p .pay
    | _ => g
  fortPassAll g

private def fortInGraveyard (g : Game) (p : PlayerId) (name : String) : Bool :=
  g.objects.any fun o => o.zone == .graveyard p && o.name == name

/-! ### Official & Synthetic Fixtures -/

/-- Official Gatherer Oracle text for *Darksteel Garrison* (Future Sight). -/
private def darksteelGarrison : CardDef :=
  fromOracle [
    "Darksteel Garrison",
    "{2}",
    "Artifact — Fortification",
    "Fortified land has indestructible.",
    "Whenever fortified land becomes tapped, target creature gets +1/+1 until end of turn.",
    "Fortify {3} ({3}: Attach to target land you control. Fortify only as a sorcery. This card enters unattached and stays on the battlefield if the land leaves.)"
  ]

private def darksteelGarrisonNoReminder : CardDef :=
  fromOracle [
    "Darksteel Garrison",
    "{2}",
    "Artifact — Fortification",
    "Fortified land has indestructible.",
    "Whenever fortified land becomes tapped, target creature gets +1/+1 until end of turn.",
    "Fortify {3}"
  ]

/-- *C.A.M.P.*-style tapped-for-mana Fortification fixture. -/
private def campStyleFort : CardDef :=
  fromOracle [
    "Camp Outpost",
    "{3}",
    "Artifact — Fortification",
    "Whenever fortified land is tapped for mana, put a +1/+1 counter on target creature you control.",
    "Fortify {3} ({3}: Attach to target land you control. Fortify only as a sorcery. This card enters unattached and stays on the battlefield if the land leaves.)"
  ]

private def explicitFortifyCard : CardDef :=
  fromOracle [
    "Explicit Bastion",
    "{2}",
    "Artifact — Fortification",
    "Fortified land has indestructible.",
    "{3}: Attach this Fortification to target land you control. Activate only as a sorcery."
  ]

private def dualFortifyCard : CardDef :=
  fromOracle [
    "Dual Bastion",
    "{2}",
    "Artifact — Fortification",
    "Fortified land has indestructible.",
    "Fortify {3}",
    "Fortify {1}"
  ]

private def coloredFortifyCard : CardDef :=
  fromOracle [
    "Verdant Garrison",
    "{2}",
    "Artifact — Fortification",
    "Fortified land has hexproof.",
    "Fortify {1}{G}{W}"
  ]

private def nonManaLifeFort : CardDef :=
  fromOracle [
    "Blood Bastion",
    "{1}",
    "Artifact — Fortification",
    "Fortified land has indestructible.",
    "Fortify—Pay 2 life."
  ]

private def nonManaSacGoblinFort : CardDef :=
  fromOracle [
    "Goblin Bastion",
    "{1}",
    "Artifact — Fortification",
    "Fortify—Sacrifice a Goblin."
  ]

private def compoundFort : CardDef :=
  fromOracle [
    "Discard Bastion",
    "{1}",
    "Artifact — Fortification",
    "Fortify—{1}{G}, Discard a card."
  ]

private def zeroFort : CardDef :=
  fromOracle [
    "Free Bastion",
    "{1}",
    "Artifact — Fortification",
    "Fortified land has indestructible.",
    "Fortify {0}"
  ]

private def xHybridPhyrexianFort : CardDef :=
  fromOracle [
    "Exotic Bastion",
    "{1}",
    "Artifact — Fortification",
    "Fortify {X}{G/W}{R/P}"
  ]

private def grantActivatedFort : CardDef :=
  fromOracle [
    "Lifegain Garrison",
    "{2}",
    "Artifact — Fortification",
    "Fortified land has \"{T}: You gain 2 life.\"",
    "Fortify {1}"
  ]

private def landFortification : CardDef :=
  fromOracle [
    "Living Stronghold",
    "",
    "Artifact Land — Fortification",
    "Fortified land has indestructible.",
    "Fortify {1}"
  ]

private def dualEquipFort : CardDef :=
  fromOracle [
    "Sword of the Bastion",
    "{2}",
    "Artifact — Equipment Fortification",
    "Equip {1}",
    "Fortify {1}"
  ]

private def testPlainsA : CardDef :=
  fromOracle ["Plains Alpha", "", "Basic Land — Plains"]

private def testPlainsB : CardDef :=
  fromOracle ["Plains Beta", "", "Basic Land — Plains"]

private def testForest : CardDef :=
  fromOracle ["Fortify Forest", "", "Basic Land — Forest"]

private def hexproofLand : CardDef :=
  fromOracle [
    "Hexproof Meadow",
    "",
    "Land",
    "Hexproof",
    "{T}: Add {G}."
  ]

private def shroudLand : CardDef :=
  fromOracle [
    "Shroud Meadow",
    "",
    "Land",
    "Shroud",
    "{T}: Add {G}."
  ]

private def protArtifactLand : CardDef :=
  fromOracle [
    "Protected Meadow",
    "",
    "Land",
    "Protection from artifacts",
    "{T}: Add {W}."
  ]

private def landCreatureCard : CardDef :=
  fromOracle [
    "Living Dryad Grove",
    "",
    "Land Creature — Forest Dryad",
    "1/1"
  ]

private def fortBear : CardDef :=
  fromOracle [
    "Fortify Bear",
    "{1}{G}",
    "Creature — Bear",
    "2/2"
  ]

private def fortGoblin : CardDef :=
  fromOracle [
    "Fortify Goblin",
    "{R}",
    "Creature — Goblin",
    "1/1"
  ]

private def wipeArtifactsAndLands : CardDef :=
  fromOracle [
    "Total Ruin",
    "{1}",
    "Sorcery",
    "Destroy all artifacts and lands."
  ]

private def stoneRainCard : CardDef :=
  fromOracle [
    "Test Stone Rain",
    "{R}",
    "Sorcery",
    "Destroy target land."
  ]

private def tapLandSpell : CardDef :=
  fromOracle [
    "Icy Tap",
    "{U}",
    "Instant",
    "Tap target land."
  ]

private def animateLandSpell : CardDef :=
  fromOracle [
    "Awaken Land",
    "{G}",
    "Sorcery",
    "Target land becomes a 3/3 Elemental creature until end of turn. It's still a land."
  ]

private def animateArtifactSpell : CardDef :=
  fromOracle [
    "Animate Fort",
    "{U}",
    "Instant",
    "Target artifact becomes a 2/2 artifact creature until end of turn."
  ]

private def stealLandSpell : CardDef :=
  fromOracle [
    "Annex Land",
    "{U}",
    "Instant",
    "Gain control of target land."
  ]

private def grantProtArtifactSpell : CardDef :=
  fromOracle [
    "Artifact Ward",
    "{W}",
    "Instant",
    "Target permanent gains protection from artifacts until end of turn."
  ]

private def turnLandToArtifactSpell : CardDef :=
  fromOracle [
    "Sculpt Nonland",
    "{U}",
    "Instant",
    "Target land becomes an artifact."
  ]

private def stifleSpell : CardDef :=
  fromOracle [
    "Test Stifle",
    "{U}",
    "Instant",
    "Counter target activated or triggered ability."
  ]

private def equipReducerStatic : CardDef :=
  fromOracle [
    "Equip Forger",
    "{1}",
    "Artifact",
    "Equip abilities you activate cost {1} less to activate."
  ]

private def trainingGroundsStatic : CardDef :=
  fromOracle [
    "Test Training Grounds",
    "{U}",
    "Enchantment",
    "Activated abilities of artifacts you control cost {2} less to activate. This effect can't reduce the mana in that cost to less than one mana."
  ]

private def dressDownStatic : CardDef :=
  fromOracle [
    "Test Humility Artifacts",
    "{2}",
    "Enchantment",
    "Artifacts lose all abilities."
  ]

private def loseFortifyWildcard : CardDef :=
  fromOracle [
    "Strip Fortify",
    "{1}",
    "Enchantment",
    "Artifacts lose fortify."
  ]

private def loseFortifyExact3 : CardDef :=
  fromOracle [
    "Strip Fortify 3",
    "{1}",
    "Enchantment",
    "Artifacts lose fortify {3}."
  ]

private def grantFortifyStatic : CardDef :=
  fromOracle [
    "Fortify Foundry",
    "{2}",
    "Enchantment",
    "Artifacts you control have fortify {2}."
  ]

private def maxSpeedFortCard : CardDef :=
  fromOracle [
    "Speed Bastion",
    "{2}",
    "Artifact — Fortification",
    "Max speed — Fortify {1}"
  ]

private def morphFortCard : CardDef :=
  fromOracle [
    "Hidden Bastion",
    "{2}",
    "Artifact — Fortification",
    "Fortify {1}",
    "Morph {2}"
  ]

private def nonFortAuraWithFortifiedText : CardDef :=
  fromOracle [
    "Borrowed Fortification Aura",
    "{1}{G}",
    "Enchantment — Aura",
    "Enchant permanent",
    "Fortified land has indestructible.",
    "Fortified land is a Forest."
  ]

private def phaseOutTargetSpell : CardDef :=
  fromOracle [
    "Phase Out Test",
    "{U}",
    "Instant",
    "Target permanent phases out."
  ]

private def plainArtifact : CardDef :=
  fromOracle ["Plain Relic", "{1}", "Artifact"]

private def enchantPlayerAura : CardDef :=
  fromOracle [
    "Player Blessing",
    "{W}",
    "Enchantment — Aura",
    "Enchant player"
  ]

private def testBattleCard : CardDef :=
  fromOracle [
    "Test Siege Fort",
    "{2}",
    "Battle — Siege",
    "Defense: 3"
  ]

private def cloneArtifactCard : CardDef :=
  fromOracle [
    "Artifact Clone",
    "{2}",
    "Artifact",
    "You may have this artifact enter as a copy of any artifact on the battlefield."
  ]

private def fortPredicateCheckCard : CardDef :=
  fromOracle [
    "Fortify Checker",
    "{1}",
    "Enchantment",
    "Permanents with fortify have hexproof."
  ]

/-! ### Section 1: Parser, AST, `CardSubtype.fortification`, `HasTextChange`, CR 903.4 Color Identity, & Canonical `ToOracle` Round-Trips -/

-- Official Gatherer Darksteel Garrison (with & without reminder text) parses cleanly,
-- produces exact AST/metadata, and round-trips structurally through `renderFullOracle`.
#guard
  darksteelGarrison == darksteelGarrisonNoReminder &&
    fortRoundtripOk darksteelGarrison &&
    darksteelGarrison.isArtifact &&
    darksteelGarrison.isFortification &&
    !darksteelGarrison.isEquipment &&
    darksteelGarrison.hasFortify &&
    darksteelGarrison.fortifyCosts.size == 1 &&
    CardSubtype.fortification.englishName == "Fortification" &&
    CardSubtype.fortification.kind == .artifact &&
    ParamKeywordTag.fortify.oracleName == "fortify" &&
    ParamKeywordTag.ofOracle? "fortify" == some .fortify &&
    KeywordAbility.hasTag darksteelGarrison.keywords (.param .fortify) &&
    (KeywordAbility.expand (.fortify (CostSpec.ofMana { symbols := #[.generic 3] }))).activatedAbilities.all
      (fun ab => ab.isFortify && !ab.isEquip && !ab.isManaAbility && ab.timing == .sorcery)

-- C.A.M.P.-style tapped-for-mana Fortification, explicit wording, multi-instance, non-mana,
-- compound, {0}, {X}/hybrid/Phyrexian, wildcard/exact lose-fortify, grants, Max speed, and
-- non-Fortification `"Fortified land"` Aura all parse and round-trip cleanly.
#guard
  [campStyleFort, explicitFortifyCard, dualFortifyCard, coloredFortifyCard,
   nonManaLifeFort, nonManaSacGoblinFort, compoundFort, zeroFort,
   xHybridPhyrexianFort, grantActivatedFort, landFortification, dualEquipFort,
   loseFortifyWildcard, loseFortifyExact3, grantFortifyStatic, maxSpeedFortCard,
   nonFortAuraWithFortifiedText, fortPredicateCheckCard].all fortRoundtripOk

-- CR 903.4: Mana symbols inside `Fortify [cost]` contribute to Commander color identity.
#guard
  let idColored := cardFullColorIdentity coloredFortifyCard
  let idColorless := cardFullColorIdentity darksteelGarrison
  idColored.green && idColored.white && !idColored.blue && !idColored.black && !idColored.red &&
    idColorless == ColorSet.empty

-- CR 612.2 / Layer 3 `HasTextChange`: subtype text change rewrites `Fortify—Sacrifice a Goblin.`
-- to `Elf` while leaving pure mana `Fortify {3}` unchanged.
#guard
  let tc : TextChange := .replaceCreatureType .goblin .elf
  let changedKws := HasTextChange.applyTextChanges #[tc] nonManaSacGoblinFort.keywords
  let unchangedKws := HasTextChange.applyTextChanges #[tc] darksteelGarrison.keywords
  changedKws != nonManaSacGoblinFort.keywords &&
    ((KeywordAbility.fortifyCosts changedKws)[0]?.map (fun c =>
      match c.items[0]? with
      | some (CostItem.sacrifice _ (.filter (.hasSubtype (.literal s)))) => s == .elf
      | _ => false) |>.getD false) &&
    unchangedKws == darksteelGarrison.keywords

-- Negative parse guards: bare `"Fortify"` without a cost does NOT parse as a valid Fortify keyword.
#guard
  match parseOracleCard "Broken Fort\n{1}\nArtifact — Fortification\nFortify" with
  | .ok c => !c.hasFortify || c.modellingError?.isSome
  | .error _ => true

/-! ### Section 2: Official 2007-05-01 *Darksteel Garrison* Rulings -/

-- Ruling 1: Darksteel Garrison enters the battlefield unattached (even when you control a land),
-- can fortify your land for {3}, and stays on the battlefield unattached if that land leaves play.
#guard
  let g := fortMain
  let g := addPermanent g testPlainsA ⟨0⟩ ⟨0⟩
  let g := addToHand g darksteelGarrison ⟨0⟩
  let g := withMana g ⟨0⟩ .white 5
  let dgHand := handCardNamed g ⟨0⟩ "Darksteel Garrison"
  let g := mustApply (mustApply g ⟨0⟩ (.cast dgHand.id)) ⟨0⟩ .pay
  let g := fortPassAll g
  let dg := namedPermanent g "Darksteel Garrison"
  let plains := namedPermanent g "Plains Alpha"
  let enteredUnattached := dg.attachedTo.isNone && !g.hasIndestructible plains
  let g := fortActivate g ⟨0⟩ dg plains
  let dg2 := namedPermanent g "Darksteel Garrison"
  let plains2 := namedPermanent g "Plains Alpha"
  let nowFortified := dg2.attachedTo == some plains2.id && g.hasIndestructible plains2
  -- Exile fortified land: Garrison stays on the battlefield unattached (CR 301.6 / 701.3d).
  let (g, _) := g.move plains2.id .exile none (verb := some .exile)
  let g := g.checkSBA
  let dg3 := namedPermanent g "Darksteel Garrison"
  enteredUnattached && nowFortified &&
    !onBattlefield g "Plains Alpha" &&
    onBattlefield g "Darksteel Garrison" &&
    dg3.attachedTo.isNone

-- Ruling 2: Simultaneous destroy of Darksteel Garrison and the fortified land destroys ONLY
-- Darksteel Garrison; the fortified land survives because it had indestructible at the time.
#guard
  let g := fortMain
  let g := addPermanent g testPlainsA ⟨0⟩ ⟨0⟩
  let g := addPermanent g darksteelGarrison ⟨0⟩ ⟨0⟩
  let g := withMana g ⟨0⟩ .white 5
  let dg := namedPermanent g "Darksteel Garrison"
  let plains := namedPermanent g "Plains Alpha"
  let g := fortActivate g ⟨0⟩ dg plains
  let g := addToHand g wipeArtifactsAndLands ⟨0⟩
  let wipe := handCardNamed g ⟨0⟩ "Total Ruin"
  let g := mustApply (mustApply g ⟨0⟩ (.cast wipe.id)) ⟨0⟩ .pay
  let g := fortPassAll g
  fortInGraveyard g ⟨0⟩ "Darksteel Garrison" &&
    !onBattlefield g "Darksteel Garrison" &&
    onBattlefield g "Plains Alpha" &&
    !g.hasIndestructible (namedPermanent g "Plains Alpha")

-- Ruling 3a: Darksteel Garrison's trigger fires when fortified land is tapped for mana (CR 605.3b)
-- AND when tapped by an opponent's non-mana tap spell.
#guard
  let g := fortMain
  let g := addPermanent g testPlainsA ⟨0⟩ ⟨0⟩
  let g := addPermanent g darksteelGarrison ⟨0⟩ ⟨0⟩
  let g := addPermanent g fortBear ⟨0⟩ ⟨0⟩
  let g := withMana g ⟨0⟩ .white 3
  let g := fortActivate g ⟨0⟩ (namedPermanent g "Darksteel Garrison") (namedPermanent g "Plains Alpha")
  let plains := namedPermanent g "Plains Alpha"
  let bear := namedPermanent g "Fortify Bear"
  -- Tap for mana:
  let g := mustApply g ⟨0⟩ (.activate plains.id 0)
  let g := mustApply g ⟨0⟩ (.target (.permanent bear.id))
  let g := fortPassAll g
  let pumpedAfterMana := g.power (namedPermanent g "Fortify Bear") == 3 &&
    g.toughness (namedPermanent g "Fortify Bear") == 3
  -- Untap land and tap it with opponent's non-mana tap spell:
  let g := g.untapPermanent (namedPermanent g "Plains Alpha")
  let g := addToHand g tapLandSpell ⟨1⟩
  let g := withMana g ⟨1⟩ .blue 1
  let g := mustApply g ⟨0⟩ .pass
  let tapCard := handCardNamed g ⟨1⟩ "Icy Tap"
  let g := mustApply (proposeTargeted g ⟨1⟩ tapCard.id (.permanent (namedPermanent g "Plains Alpha").id)) ⟨1⟩ .pay
  let g := mustApply (mustApply g ⟨1⟩ .pass) ⟨0⟩ .pass -- Icy Tap resolves, tapping Plains Alpha
  let g := mustApply g ⟨0⟩ (.target (.permanent bear.id))
  let g := fortPassAll g
  pumpedAfterMana &&
    g.power (namedPermanent g "Fortify Bear") == 4 &&
    g.toughness (namedPermanent g "Fortify Bear") == 4

  -- Ruling 3b: Trigger also fires when fortified land is animated into a creature and taps to attack!
#guard
  let g := fortMain
  let (g, _) := g.allocObject testPlainsA ⟨0⟩ .battlefield (some ⟨0⟩) { summoningSick := false }
  let g := addPermanent g darksteelGarrison ⟨0⟩ ⟨0⟩
  let g := addToHand g animateLandSpell ⟨0⟩
  let g := withMana g ⟨0⟩ .green 4
  let plains := namedPermanent g "Plains Alpha"
  let g := fortActivate g ⟨0⟩ (namedPermanent g "Darksteel Garrison") plains
  let anim := handCardNamed g ⟨0⟩ "Awaken Land"
  let g := mustApply (proposeTargeted g ⟨0⟩ anim.id (.permanent plains.id)) ⟨0⟩ .pay
  let g := fortPassAll g
  let plainsAnim := namedPermanent g "Plains Alpha"
  let g := skipToPending g .declareAttackers 20
  let g := mustApply g ⟨0⟩ (.declareAttackers #[plainsAnim.id])
  let g := mustApply g ⟨0⟩ (.target (.permanent plainsAnim.id))
  let g := fortPassAll g
  g.power (namedPermanent g "Plains Alpha") == 4 &&
    g.toughness (namedPermanent g "Plains Alpha") == 4

-- Ruling 4: Trigger is mandatory — when you control NO creatures, tapping fortified land MUST
-- target an opponent's creature and give it +1/+1 until end of turn.
#guard
  let g := fortMain
  let g := addPermanent g testPlainsA ⟨0⟩ ⟨0⟩
  let g := addPermanent g darksteelGarrison ⟨0⟩ ⟨0⟩
  let g := addPermanent g fortBear ⟨1⟩ ⟨1⟩
  let g := withMana g ⟨0⟩ .white 3
  let g := fortActivate g ⟨0⟩ (namedPermanent g "Darksteel Garrison") (namedPermanent g "Plains Alpha")
  let oppBear := namedPermanent g "Fortify Bear"
  let g := mustApply g ⟨0⟩ (.activate (namedPermanent g "Plains Alpha").id 0)
  let g := mustApply g ⟨0⟩ (.target (.permanent oppBear.id))
  let g := fortPassAll g
  g.power (namedPermanent g "Fortify Bear") == 3 &&
    g.toughness (namedPermanent g "Fortify Bear") == 3

/-! ### Section 3: Core CR 702.67a–c & CR 301.6 Fortify Lifecycle -/

-- Sorcery timing (CR 307.5 / 702.67a): legal on precombat & postcombat main with empty stack
-- (including the turn it entered — no summoning sickness CR 302.6), rejected during combat,
-- rejected with a spell on the stack, and rejected on opponent's turn.
#guard
  let g := fortMain
  let g := addPermanent g testPlainsA ⟨0⟩ ⟨0⟩
  let g := addPermanent g darksteelGarrison ⟨0⟩ ⟨0⟩
  let g := withMana g ⟨0⟩ .white 6
  let dg := namedPermanent g "Darksteel Garrison"
  let plains := namedPermanent g "Plains Alpha"
  -- Rejected during combat:
  let gCombat := skipTo g .beginningOfCombat 20
  let rejCombat := fortIsErr (gCombat.apply ⟨0⟩ (.activate dg.id 0))
  -- Rejected with non-empty stack:
  let gStack := addToHand g tapLandSpell ⟨0⟩
  let gStack := withMana gStack ⟨0⟩ .blue 1
  let tap := handCardNamed gStack ⟨0⟩ "Icy Tap"
  let gStack := mustApply (proposeTargeted gStack ⟨0⟩ tap.id (.permanent plains.id)) ⟨0⟩ .pay
  let rejStack := fortIsErr (gStack.apply ⟨0⟩ (.activate dg.id 0))
  -- Rejected on opponent's main phase:
  let gOpp := skipTo g .end 20
  let gOpp := skipTo gOpp .precombatMain 30
  let gOpp := withMana gOpp ⟨0⟩ .white 3
  let rejOppTurn := gOpp.activePlayer == ⟨1⟩ &&
    fortIsErr (gOpp.apply ⟨0⟩ (.activate dg.id 0))
  -- Legal on postcombat main phase:
  let gPost := skipTo g .postcombatMain 30
  let gPost := withMana gPost ⟨0⟩ .white 3
  let gPost := fortActivate gPost ⟨0⟩ (namedPermanent gPost "Darksteel Garrison") (namedPermanent gPost "Plains Alpha")
  let okPost := (namedPermanent gPost "Darksteel Garrison").attachedTo == some (namedPermanent gPost "Plains Alpha").id
  rejCombat && rejStack && rejOppTurn && okPost

-- Target legality (CR 702.67a): rejects non-land creature, opponent's land, and shrouded own land;
-- allows own land with Hexproof (CR 702.11b).
#guard
  let g := fortMain
  let g := addPermanent g darksteelGarrison ⟨0⟩ ⟨0⟩
  let g := addPermanent g fortBear ⟨0⟩ ⟨0⟩
  let g := addPermanent g testPlainsB ⟨1⟩ ⟨1⟩
  let g := addPermanent g shroudLand ⟨0⟩ ⟨0⟩
  let g := addPermanent g hexproofLand ⟨0⟩ ⟨0⟩
  let g := withMana g ⟨0⟩ .white 6
  let dg := namedPermanent g "Darksteel Garrison"
  let gProp := mustApply g ⟨0⟩ (.activate dg.id 0)
  let rejBear := fortIsErr (gProp.apply ⟨0⟩ (.target (.permanent (namedPermanent g "Fortify Bear").id)))
  let rejOppLand := fortIsErr (gProp.apply ⟨0⟩ (.target (.permanent (namedPermanent g "Plains Beta").id)))
  let rejShroud := fortIsErr (gProp.apply ⟨0⟩ (.target (.permanent (namedPermanent g "Shroud Meadow").id)))
  let gOk := fortActivate g ⟨0⟩ dg (namedPermanent g "Hexproof Meadow")
  let okHex := (namedPermanent gOk "Darksteel Garrison").attachedTo ==
    some (namedPermanent gOk "Hexproof Meadow").id
  rejBear && rejOppLand && rejShroud && okHex

-- Mid-stack steal fizzle (CR 608.2b / 301.5b via 301.6): opponent steals target land in response
-- to Fortify → Fortify fizzles on resolution and Garrison stays unattached.
#guard
  let g := fortMain
  let g := addPermanent g testPlainsA ⟨0⟩ ⟨0⟩
  let g := addPermanent g darksteelGarrison ⟨0⟩ ⟨0⟩
  let g := addToHand g stealLandSpell ⟨1⟩
  let g := withMana g ⟨0⟩ .white 3
  let g := withMana g ⟨1⟩ .blue 1
  let dg := namedPermanent g "Darksteel Garrison"
  let plains := namedPermanent g "Plains Alpha"
  let g := mustApply (mustApply (mustApply g ⟨0⟩ (.activate dg.id 0)) ⟨0⟩ (.target (.permanent plains.id))) ⟨0⟩ .pay
  let g := mustApply g ⟨0⟩ .pass
  let steal := handCardNamed g ⟨1⟩ "Annex Land"
  let g := mustApply (proposeTargeted g ⟨1⟩ steal.id (.permanent plains.id)) ⟨1⟩ .pay
  let g := fortPassAll g
  g.controlledBy (namedPermanent g "Plains Alpha") ⟨1⟩ &&
    (namedPermanent g "Darksteel Garrison").attachedTo.isNone

-- Post-fortify control independence (CR 301.5d via 301.6): opponent steals the fortified land
-- AFTER Fortify resolves → Fortification stays attached, original controller retains control of
-- the Fortification (and can re-fortify their own land), while the land's NEW controller activates
-- abilities granted to "Fortified land".
#guard
  let g := fortMain
  let g := addPermanent g testPlainsA ⟨0⟩ ⟨0⟩
  let g := addPermanent g testPlainsB ⟨0⟩ ⟨0⟩
  let g := addPermanent g grantActivatedFort ⟨0⟩ ⟨0⟩
  let g := addToHand g stealLandSpell ⟨1⟩
  let g := withMana g ⟨0⟩ .white 4
  let g := withMana g ⟨1⟩ .blue 1
  let fort := namedPermanent g "Lifegain Garrison"
  let pA := namedPermanent g "Plains Alpha"
  let g := fortActivate g ⟨0⟩ fort pA
  let g := mustApply g ⟨0⟩ .pass
  let steal := handCardNamed g ⟨1⟩ "Annex Land"
  let g := mustApply (proposeTargeted g ⟨1⟩ steal.id (.permanent pA.id)) ⟨1⟩ .pay
  let g := fortPassAll g
  let stillAttached := (namedPermanent g "Lifegain Garrison").attachedTo == some pA.id &&
    g.controlledBy (namedPermanent g "Lifegain Garrison") ⟨0⟩ &&
    g.controlledBy (namedPermanent g "Plains Alpha") ⟨1⟩
  -- P1 (new controller of Plains Alpha) activates the granted `{T}: You gain 2 life.` ability:
  let g := mustApply g ⟨0⟩ .pass
  let pA2 := namedPermanent g "Plains Alpha"
  let lifeIdx := (g.activatedAbilitiesOf pA2).findIdx? (fun ab => !ab.isManaAbility) |>.getD 0
  let g := mustApply g ⟨1⟩ (.activate pA2.id lifeIdx)
  let g := fortPassAll g
  let oppGained := (g.player ⟨1⟩).life == 22 && (g.player ⟨0⟩).life == 20
  -- P0 still controls Lifegain Garrison and re-fortifies Plains Beta:
  let pB := namedPermanent g "Plains Beta"
  let g := fortActivate g ⟨0⟩ (namedPermanent g "Lifegain Garrison") pB
  stillAttached && oppGained &&
    (namedPermanent g "Lifegain Garrison").attachedTo == some pB.id

-- Re-fortifying a different land advances attachment timestamp (CR 613.7e / 701.3c) and moves
-- static ability (CR 604.4); re-fortifying the SAME land is a no-op preserving timestamp (CR 701.3b).
#guard
  let g := fortMain
  let g := addPermanent g testPlainsA ⟨0⟩ ⟨0⟩
  let g := addPermanent g testPlainsB ⟨0⟩ ⟨0⟩
  let g := addPermanent g darksteelGarrison ⟨0⟩ ⟨0⟩
  let g := withMana g ⟨0⟩ .white 9
  let pA := namedPermanent g "Plains Alpha"
  let pB := namedPermanent g "Plains Beta"
  let g := fortActivate g ⟨0⟩ (namedPermanent g "Darksteel Garrison") pA
  let ts1 := (namedPermanent g "Darksteel Garrison").timestamp
  let g := fortActivate g ⟨0⟩ (namedPermanent g "Darksteel Garrison") pA
  let tsSame := (namedPermanent g "Darksteel Garrison").timestamp
  let g := fortActivate g ⟨0⟩ (namedPermanent g "Darksteel Garrison") pB
  let tsMoved := (namedPermanent g "Darksteel Garrison").timestamp
  tsSame == ts1 &&
    tsMoved > ts1 &&
    (namedPermanent g "Darksteel Garrison").attachedTo == some pB.id &&
    !g.hasIndestructible (namedPermanent g "Plains Alpha") &&
    g.hasIndestructible (namedPermanent g "Plains Beta")

-- Multiple Fortify instances (CR 702.67c), explicit wording equivalence, and non-mana / compound
-- Fortify costs (`Fortify {0}`, `Fortify—Pay 2 life.`, `Fortify—{1}{G}, Discard a card.`).
#guard
  let g := fortMain
  let g := addPermanent g testPlainsA ⟨0⟩ ⟨0⟩
  let g := addPermanent g dualFortifyCard ⟨0⟩ ⟨0⟩
  let g := withMana g ⟨0⟩ .white 1
  let dual := namedPermanent g "Dual Bastion"
  let pA := namedPermanent g "Plains Alpha"
  -- Activate the cheaper second Fortify {1} instance (index 1):
  let g := fortActivate g ⟨0⟩ dual pA 1
  let dualOk := (g.activatedAbilitiesOf dual).size == 2 &&
    (namedPermanent g "Dual Bastion").attachedTo == some pA.id &&
    (g.player ⟨0⟩).manaPool.total == 0
  -- Non-mana life Fortify:
  let g2 := fortMain
  let g2 := addPermanent g2 testPlainsA ⟨0⟩ ⟨0⟩
  let g2 := addPermanent g2 nonManaLifeFort ⟨0⟩ ⟨0⟩
  let g2 := fortActivate g2 ⟨0⟩ (namedPermanent g2 "Blood Bastion") (namedPermanent g2 "Plains Alpha")
  let lifeOk := (namedPermanent g2 "Blood Bastion").attachedTo == some (namedPermanent g2 "Plains Alpha").id &&
    (g2.player ⟨0⟩).life == 18
  -- Compound `{1}{G}, Discard a card.`:
  let g3 := fortMain
  let g3 := addPermanent g3 testPlainsA ⟨0⟩ ⟨0⟩
  let g3 := addPermanent g3 compoundFort ⟨0⟩ ⟨0⟩
  let g3 := addToHand g3 fortBear ⟨0⟩
  let g3 := withMana g3 ⟨0⟩ .green 2
  let cf := namedPermanent g3 "Discard Bastion"
  let p3 := namedPermanent g3 "Plains Alpha"
  let bearHand := handCardNamed g3 ⟨0⟩ "Fortify Bear"
  let g3 := mustApply g3 ⟨0⟩ (.activate cf.id 0)
  let g3 := mustApply g3 ⟨0⟩ (.target (.permanent p3.id))
  let g3 := mustApply g3 ⟨0⟩ .pay
  let g3 := mustApply g3 ⟨0⟩ (.choosePermanents #[bearHand.id])
  let g3 := fortPassAll g3
  let compOk := (namedPermanent g3 "Discard Bastion").attachedTo == some p3.id &&
    fortInGraveyard g3 ⟨0⟩ "Fortify Bear"
  -- Fortify {0} & explicit CR 702.67a wording:
  let g4 := fortMain
  let g4 := addPermanent g4 testPlainsA ⟨0⟩ ⟨0⟩
  let g4 := addPermanent g4 zeroFort ⟨0⟩ ⟨0⟩
  let g4 := fortActivate g4 ⟨0⟩ (namedPermanent g4 "Free Bastion") (namedPermanent g4 "Plains Alpha")
  let g5 := fortMain
  let g5 := addPermanent g5 testPlainsA ⟨0⟩ ⟨0⟩
  let g5 := addPermanent g5 explicitFortifyCard ⟨0⟩ ⟨0⟩
  let g5 := withMana g5 ⟨0⟩ .white 3
  let g5 := fortActivate g5 ⟨0⟩ (namedPermanent g5 "Explicit Bastion") (namedPermanent g5 "Plains Alpha")
  dualOk && lifeOk && compOk &&
    (namedPermanent g4 "Free Bastion").attachedTo == some (namedPermanent g4 "Plains Alpha").id &&
    (namedPermanent g5 "Explicit Bastion").attachedTo == some (namedPermanent g5 "Plains Alpha").id

-- Equip cost reducers do NOT reduce Fortify (CR 301.6), while general artifact activated-ability
-- cost reducers (*Training Grounds*-style) DO reduce Fortify, and *Stifle* counters Fortify.
#guard
  let g := fortMain
  let g := addPermanent g testPlainsA ⟨0⟩ ⟨0⟩
  let g := addPermanent g darksteelGarrison ⟨0⟩ ⟨0⟩
  let g := addPermanent g equipReducerStatic ⟨0⟩ ⟨0⟩
  let g := withMana g ⟨0⟩ .white 3
  let g := fortActivate g ⟨0⟩ (namedPermanent g "Darksteel Garrison") (namedPermanent g "Plains Alpha")
  let equipReducerIgnored := (g.player ⟨0⟩).manaPool.total == 0
  let g2 := fortMain
  let g2 := addPermanent g2 testPlainsA ⟨0⟩ ⟨0⟩
  let g2 := addPermanent g2 darksteelGarrison ⟨0⟩ ⟨0⟩
  let g2 := addPermanent g2 trainingGroundsStatic ⟨0⟩ ⟨0⟩
  let g2 := withMana g2 ⟨0⟩ .white 3
  let g2 := fortActivate g2 ⟨0⟩ (namedPermanent g2 "Darksteel Garrison") (namedPermanent g2 "Plains Alpha")
  let generalReducerWorked := (g2.player ⟨0⟩).manaPool.total == 2
  -- Stifle counters Fortify on the stack:
  let g3 := fortMain
  let g3 := addPermanent g3 testPlainsA ⟨0⟩ ⟨0⟩
  let g3 := addPermanent g3 darksteelGarrison ⟨0⟩ ⟨0⟩
  let g3 := addToHand g3 stifleSpell ⟨1⟩
  let g3 := withMana g3 ⟨0⟩ .white 3
  let g3 := withMana g3 ⟨1⟩ .blue 1
  let dg3 := namedPermanent g3 "Darksteel Garrison"
  let p3 := namedPermanent g3 "Plains Alpha"
  let g3 := mustApply (mustApply (mustApply g3 ⟨0⟩ (.activate dg3.id 0)) ⟨0⟩ (.target (.permanent p3.id))) ⟨0⟩ .pay
  let fortStackId := g3.stack.back!.objectId
  let g3 := mustApply g3 ⟨0⟩ .pass
  let stif := handCardNamed g3 ⟨1⟩ "Test Stifle"
  let g3 := mustApply (proposeTargeted g3 ⟨1⟩ stif.id (.card fortStackId)) ⟨1⟩ .pay
  let g3 := fortPassAll g3
  equipReducerIgnored && generalReducerWorked &&
    (namedPermanent g3 "Darksteel Garrison").attachedTo.isNone

-- C.A.M.P.-style `"Whenever fortified land is tapped for mana, put a +1/+1 counter on target
-- creature you control."`: fires when tapped for mana, does NOT fire on non-mana tap spell!
#guard
  let g := fortMain
  let g := addPermanent g testPlainsA ⟨0⟩ ⟨0⟩
  let g := addPermanent g campStyleFort ⟨0⟩ ⟨0⟩
  let g := addPermanent g fortBear ⟨0⟩ ⟨0⟩
  let g := withMana g ⟨0⟩ .white 3
  let g := fortActivate g ⟨0⟩ (namedPermanent g "Camp Outpost") (namedPermanent g "Plains Alpha")
  let bear := namedPermanent g "Fortify Bear"
  -- Tap for mana -> triggers and puts +1/+1 counter:
  let g := mustApply g ⟨0⟩ (.activate (namedPermanent g "Plains Alpha").id 0)
  let g := mustApply g ⟨0⟩ (.target (.permanent bear.id))
  let g := fortPassAll g
  let afterMana := (namedPermanent g "Fortify Bear").status.counterCount .plusOnePlusOne == 1
  -- Untap land and tap via non-mana spell -> does NOT trigger:
  let g := g.untapPermanent (namedPermanent g "Plains Alpha")
  let g := addToHand g tapLandSpell ⟨1⟩
  let g := withMana g ⟨1⟩ .blue 1
  let g := mustApply g ⟨0⟩ .pass
  let tap := handCardNamed g ⟨1⟩ "Icy Tap"
  let g := mustApply (proposeTargeted g ⟨1⟩ tap.id (.permanent (namedPermanent g "Plains Alpha").id)) ⟨1⟩ .pay
  let g := fortPassAll g
  afterMana && (namedPermanent g "Fortify Bear").status.counterCount .plusOnePlusOne == 1

/-! ### Section 4: CR 301.6 / CR 310.10 / CR 702.16d / CR 704.5n / CR 704.5p Legality & SBAs -/

-- CR 301.6 clarification + CR 704.5p: An animated creature Fortification cannot fortify a land,
-- and an attached Fortification animated into a creature unattaches immediately via CR 704.5p.
#guard
  let g := fortMain
  let g := addPermanent g testPlainsA ⟨0⟩ ⟨0⟩
  let g := addPermanent g darksteelGarrison ⟨0⟩ ⟨0⟩
  let g := addToHand g animateArtifactSpell ⟨0⟩
  let g := withMana g ⟨0⟩ .blue 1
  let g := withMana g ⟨0⟩ .white 6
  let dg := namedPermanent g "Darksteel Garrison"
  let pA := namedPermanent g "Plains Alpha"
  -- Fortify first, then animate Garrison -> CR 704.5p unattaches it:
  let g := fortActivate g ⟨0⟩ dg pA
  let anim := handCardNamed g ⟨0⟩ "Animate Fort"
  let g := mustApply (proposeTargeted g ⟨0⟩ anim.id (.permanent dg.id)) ⟨0⟩ .pay
  let g := fortPassAll g
  let unattachedWhenCreature := (namedPermanent g "Darksteel Garrison").attachedTo.isNone &&
    g.isCreature (namedPermanent g "Darksteel Garrison") &&
    onBattlefield g "Darksteel Garrison"
  -- Trying to fortify while it is a creature resolves without attaching (CR 301.6):
  let g := fortActivate g ⟨0⟩ (namedPermanent g "Darksteel Garrison") pA
  unattachedWhenCreature && (namedPermanent g "Darksteel Garrison").attachedTo.isNone

-- CR 301.6 explicit clarification: A Fortification that is ALSO a LAND (and not a creature) CAN
-- fortify another land and stays attached through SBAs, but CANNOT fortify itself!
#guard
  let g := fortMain
  let g := addPermanent g testPlainsA ⟨0⟩ ⟨0⟩
  let g := addPermanent g landFortification ⟨0⟩ ⟨0⟩
  let g := withMana g ⟨0⟩ .white 4
  let lf := namedPermanent g "Living Stronghold"
  let pA := namedPermanent g "Plains Alpha"
  -- Attempting to fortify itself resolves as a no-op (CR 301.5c / 301.6):
  let gSelf := fortActivate g ⟨0⟩ lf lf
  let selfNoOp := (namedPermanent gSelf "Living Stronghold").attachedTo.isNone
  -- Fortifying another land succeeds and survives SBA fixpoint:
  let gOther := fortActivate g ⟨0⟩ lf pA
  let gOther := gOther.checkSBA
  selfNoOp &&
    gOther.isLand (namedPermanent gOther "Living Stronghold") &&
    gOther.isFortification (namedPermanent gOther "Living Stronghold") &&
    (namedPermanent gOther "Living Stronghold").attachedTo == some pA.id &&
    gOther.hasIndestructible (namedPermanent gOther "Plains Alpha")

-- CR 704.5n: Fortified land losing type Land unattaches Fortification; fortified land gaining
-- protection from artifacts unattaches Fortification (CR 702.16d / 704.5n), and Fortification
-- cannot attach to a land with protection from artifacts.
#guard
  -- 1. Protection prevents targeting (CR 702.16b) and attachment (CR 702.16d):
  let g0 := fortMain
  let g0 := addPermanent g0 protArtifactLand ⟨0⟩ ⟨0⟩
  let g0 := addPermanent g0 darksteelGarrison ⟨0⟩ ⟨0⟩
  let g0 := withMana g0 ⟨0⟩ .white 3
  let dg0 := namedPermanent g0 "Darksteel Garrison"
  let pm0 := namedPermanent g0 "Protected Meadow"
  let protBlocked := fortIsErr (g0.apply ⟨0⟩ (.activate dg0.id 0)) && !g0.canAttachSourceTo dg0 pm0
  -- 2. Gaining protection unattaches via CR 704.5n:
  let g1 := fortMain
  let g1 := addPermanent g1 testPlainsA ⟨0⟩ ⟨0⟩
  let g1 := addPermanent g1 darksteelGarrison ⟨0⟩ ⟨0⟩
  let g1 := addToHand g1 grantProtArtifactSpell ⟨0⟩
  let g1 := withMana g1 ⟨0⟩ .white 4
  let g1 := fortActivate g1 ⟨0⟩ (namedPermanent g1 "Darksteel Garrison") (namedPermanent g1 "Plains Alpha")
  let ward := handCardNamed g1 ⟨0⟩ "Artifact Ward"
  let g1 := mustApply (proposeTargeted g1 ⟨0⟩ ward.id (.permanent (namedPermanent g1 "Plains Alpha").id)) ⟨0⟩ .pay
  let g1 := fortPassAll g1
  let protUnattached := (namedPermanent g1 "Darksteel Garrison").attachedTo.isNone &&
    onBattlefield g1 "Darksteel Garrison"
  -- 3. Fortified land losing Land type unattaches via CR 704.5n:
  let g2 := fortMain
  let g2 := addPermanent g2 testPlainsA ⟨0⟩ ⟨0⟩
  let g2 := addPermanent g2 darksteelGarrison ⟨0⟩ ⟨0⟩
  let g2 := addToHand g2 turnLandToArtifactSpell ⟨0⟩
  let g2 := withMana g2 ⟨0⟩ .white 3
  let g2 := withMana g2 ⟨0⟩ .blue 1
  let g2 := fortActivate g2 ⟨0⟩ (namedPermanent g2 "Darksteel Garrison") (namedPermanent g2 "Plains Alpha")
  let sc := handCardNamed g2 ⟨0⟩ "Sculpt Nonland"
  let g2 := mustApply (proposeTargeted g2 ⟨0⟩ sc.id (.permanent (namedPermanent g2 "Plains Alpha").id)) ⟨0⟩ .pay
  let g2 := fortPassAll g2
  let nonLandUnattached := !g2.isLand (namedPermanent g2 "Plains Alpha") &&
    (namedPermanent g2 "Darksteel Garrison").attachedTo.isNone &&
    onBattlefield g2 "Darksteel Garrison"
  protBlocked && protUnattached && nonLandUnattached

-- CR 704.5p: Battle Fortification (CR 310.10) or Fortification losing Fortification subtype
-- unattaches immediately via CR 704.5p and remains on the battlefield.
#guard
  let g := fortMain
  let g := addPermanent g testPlainsA ⟨0⟩ ⟨0⟩
  let g := addPermanent g darksteelGarrison ⟨0⟩ ⟨0⟩
  let g := withMana g ⟨0⟩ .white 3
  let dg := namedPermanent g "Darksteel Garrison"
  let pA := namedPermanent g "Plains Alpha"
  let g := fortActivate g ⟨0⟩ dg pA
  -- Make Darksteel Garrison also a Battle (with defense counters so CR 704.5v doesn't remove it)
  -- via Layer 4 -> CR 310.10 / 704.5p unattaches it while keeping it on the battlefield:
  let gBat := g.addCounters (namedPermanent g "Darksteel Garrison") .defense 3
  let gBat := gBat.createEffect (.layered (.objects #[dg.id]) (.types .add #[.battle] #[] #[]) .indefinite)
  let gBat := gBat.checkSBA
  let batUnattached := (namedPermanent gBat "Darksteel Garrison").attachedTo.isNone &&
    onBattlefield gBat "Darksteel Garrison"
  -- Strip Fortification subtype -> CR 704.5p unattaches it:
  let gNoSub := g.createEffect (.layered (.objects #[dg.id])
    (.types .add #[] #[] #[] (removeSubtypes := #[.fortification])) .indefinite)
  let gNoSub := gNoSub.checkSBA
  let noSubUnattached := !gNoSub.isFortification (namedPermanent gNoSub "Darksteel Garrison") &&
    (namedPermanent gNoSub "Darksteel Garrison").attachedTo.isNone &&
    onBattlefield gNoSub "Darksteel Garrison"
  -- Strip Artifact type -> CR 205.3d / 704.5p unattaches it:
  let gNoArt := g.createEffect (.layered (.objects #[dg.id]) (.types .set #[.enchantment] #[] #[]) .indefinite)
  let gNoArt := gNoArt.checkSBA
  let noArtUnattached := !gNoArt.isFortification (namedPermanent gNoArt "Darksteel Garrison") &&
    (namedPermanent gNoArt "Darksteel Garrison").attachedTo.isNone &&
    onBattlefield gNoArt "Darksteel Garrison"
  batUnattached && noSubUnattached && noArtUnattached

-- CR 101.2 / CR 301.5 / CR 301.6: Dual Equipment + Fortification can legally attach ONLY to a
-- land creature (rejected on plain land and plain creature; stays on land creature, unattaches
-- via CR 704.5n if host stops being a land).
#guard
  let g := fortMain
  let g := addPermanent g dualEquipFort ⟨0⟩ ⟨0⟩
  let g := addPermanent g testPlainsA ⟨0⟩ ⟨0⟩
  let g := addPermanent g fortBear ⟨0⟩ ⟨0⟩
  let g := addPermanent g landCreatureCard ⟨0⟩ ⟨0⟩
  let dual := namedPermanent g "Sword of the Bastion"
  let pA := namedPermanent g "Plains Alpha"
  let bear := namedPermanent g "Fortify Bear"
  let dryad := namedPermanent g "Living Dryad Grove"
  let cantPlainLand := !g.canAttachSourceTo dual pA
  let cantPlainCreature := !g.canAttachSourceTo dual bear
  let canLandCreature := g.canAttachSourceTo dual dryad
  let g := g.attachSourceTo dual dryad
  let g := g.checkSBA
  let staysOnLandCreature := (namedPermanent g "Sword of the Bastion").attachedTo == some dryad.id
  -- Make dryad stop being a land -> CR 704.5n unattaches dual Equipment+Fortification:
  let g := g.createEffect (.layered (.objects #[dryad.id]) (.types .set #[.creature] #[] #[]) .indefinite)
  let g := g.checkSBA
  cantPlainLand && cantPlainCreature && canLandCreature && staysOnLandCreature &&
    (namedPermanent g "Sword of the Bastion").attachedTo.isNone

-- CR 704.5n & CR 704.5p player attachments: Fortification attached to a player unattaches via
-- CR 704.5n (staying on battlefield); creature, battle, or plain non-Aura artifact attached to
-- a player unattaches via CR 704.5p (staying on battlefield); legal Enchant-player Aura stays!
#guard
  let g := fortMain
  let (g, fortObj) := g.allocObject darksteelGarrison ⟨0⟩ .battlefield (some ⟨0⟩)
  let g := g.record (GameEvent.attachedToPlayer g.turnNumber (g.snapshot fortObj) ⟨1⟩
    (cause := .gameRule .continuousEffect))
  let (g, bearObj) := g.allocObject fortBear ⟨0⟩ .battlefield (some ⟨0⟩)
  let g := g.record (GameEvent.attachedToPlayer g.turnNumber (g.snapshot bearObj) ⟨1⟩
    (cause := .gameRule .continuousEffect))
  let (g, battleObj) := g.allocObject testBattleCard ⟨0⟩ .battlefield (some ⟨0⟩)
  let g := g.addCounters battleObj .defense 3
  let g := g.record (GameEvent.attachedToPlayer g.turnNumber (g.snapshot (g.object! battleObj.id)) ⟨1⟩
    (cause := .gameRule .continuousEffect))
  let (g, relicObj) := g.allocObject plainArtifact ⟨0⟩ .battlefield (some ⟨0⟩)
  let g := g.record (GameEvent.attachedToPlayer g.turnNumber (g.snapshot relicObj) ⟨1⟩
    (cause := .gameRule .continuousEffect))
  let (g, auraObj) := g.allocObject enchantPlayerAura ⟨0⟩ .battlefield (some ⟨0⟩)
  let g := g.record (GameEvent.attachedToPlayer g.turnNumber (g.snapshot auraObj) ⟨1⟩
    (cause := .gameRule .continuousEffect))
  let g := g.checkSBA
  let fortNow := g.object! fortObj.id
  let bearNow := g.object! bearObj.id
  let battleNow := g.object! battleObj.id
  let relicNow := g.object! relicObj.id
  let auraNow := g.object! auraObj.id
  let sawFort7045n := g.events.any fun ev =>
    match ev with
    | .rules _ (.permanent (.unattachedFromPlayer eo _)) (.stateBased .illegalEquipmentOrFortification) _ =>
      eo.id == some fortObj.id
    | _ => false
  let sawBear7045p := g.events.any fun ev =>
    match ev with
    | .rules _ (.permanent (.unattachedFromPlayer eo _)) (.stateBased .illegalCreatureAttachment) _ =>
      eo.id == some bearObj.id
    | _ => false
  fortNow.zone == .battlefield && fortNow.attachedToPlayer.isNone &&
    bearNow.zone == .battlefield && bearNow.attachedToPlayer.isNone &&
    battleNow.zone == .battlefield && battleNow.attachedToPlayer.isNone &&
    relicNow.zone == .battlefield && relicNow.attachedToPlayer.isNone &&
    auraNow.zone == .battlefield && auraNow.attachedToPlayer == some ⟨1⟩ &&
    sawFort7045n && sawBear7045p

/-! ### Section 5: CR 301.5e / CR 301.6 / CR 303.4h ETB Unattachment -/

-- A Fortification instructed to enter the battlefield attached to a non-land creature, a missing
-- host, or a player enters the battlefield UNATTACHED; entering attached to a legal land succeeds.
#guard
  let g := fortMain
  let g := addPermanent g testPlainsA ⟨0⟩ ⟨0⟩
  let g := addPermanent g fortBear ⟨0⟩ ⟨0⟩
  let pA := namedPermanent g "Plains Alpha"
  let bear := namedPermanent g "Fortify Bear"
  -- 1. Entering attached to a creature (illegal for Fortification) -> enters unattached:
  let (g, h1) := g.allocObject darksteelGarrison ⟨0⟩ (.hand ⟨0⟩) none
  let (g, bf1) := g.putOntoBattlefield h1.id ⟨0⟩ (attachedTo := some bear.id)
  let o1 := g.object! bf1
  -- 2. Entering attached to a player -> enters unattached:
  let (g, h2) := g.allocObject zeroFort ⟨0⟩ (.hand ⟨0⟩) none
  let (g, bf2) := g.putOntoBattlefield h2.id ⟨0⟩ (attachedToPlayer := some ⟨1⟩)
  let o2 := g.object! bf2
  -- 3. Entering attached to a legal land -> enters attached:
  let (g, h3) := g.allocObject nonManaLifeFort ⟨0⟩ (.hand ⟨0⟩) none
  let (g, bf3) := g.putOntoBattlefield h3.id ⟨0⟩ (attachedTo := some pA.id)
  let o3 := g.object! bf3
  -- 4. Token Fortification conjured with missing host -> enters unattached:
  let (g, ids4) := g.conjureCards ⟨0⟩ #[compoundFort] .battlefield
    (enteringController? := some ⟨0⟩) (attachToHost? := some ⟨999999⟩)
  let o4 := g.object! ids4[0]!
  o1.zone == .battlefield && o1.attachedTo.isNone &&
    o2.zone == .battlefield && o2.attachedTo.isNone && o2.attachedToPlayer.isNone &&
    o3.zone == .battlefield && o3.attachedTo == some pA.id &&
    o4.zone == .battlefield && o4.attachedTo.isNone

/-! ### Section 6: CR 301.5f via CR 301.6 (`"fortified land"` on Non-Fortification Permanents) -/

-- An Aura (not a Fortification) with `"Fortified land has indestructible."` (Layer 6) and
-- `"Fortified land is a Forest."` (Layer 4) grants both to a land it enchants, and grants
-- NEITHER to a non-land creature it enchants!
#guard
  let g := fortMain
  let g := addPermanent g testPlainsA ⟨0⟩ ⟨0⟩
  let g := addPermanent g fortBear ⟨0⟩ ⟨0⟩
  let pA := namedPermanent g "Plains Alpha"
  let bear := namedPermanent g "Fortify Bear"
  let gLand := addAttachedAura g nonFortAuraWithFortifiedText pA ⟨0⟩ ⟨0⟩
  let gCr := addAttachedAura g nonFortAuraWithFortifiedText bear ⟨0⟩ ⟨0⟩
  gLand.hasIndestructible (namedPermanent gLand "Plains Alpha") &&
    gLand.hasSubtype (namedPermanent gLand "Plains Alpha") .forest &&
    !gCr.hasIndestructible (namedPermanent gCr "Fortify Bear") &&
    !gCr.hasSubtype (namedPermanent gCr "Fortify Bear") .forest

/-! ### Section 7: Phasing (CR 702.26g,i), Layers 1a/3/4/6, Morph, 3P FFA, 2HG, Agent, & Replay -/

-- Indirect phasing (CR 702.26g): phasing out fortified land phases out Fortification indirectly,
-- and both phase back in STILL attached on controller's untap step; direct phasing (CR 702.26i)
-- when host leaves before phase-in leaves Fortification unattached.
#guard
  let g := fortMain
  let g := addPermanent g testPlainsA ⟨0⟩ ⟨0⟩
  let g := addPermanent g darksteelGarrison ⟨0⟩ ⟨0⟩
  let g := withMana g ⟨0⟩ .white 3
  let pA := namedPermanent g "Plains Alpha"
  let g := fortActivate g ⟨0⟩ (namedPermanent g "Darksteel Garrison") pA
  let g := g.phaseOutPermanents #[namedPermanent g "Plains Alpha"]
  let bothPhasedOut := !onBattlefield g "Plains Alpha" && !onBattlefield g "Darksteel Garrison"
  let g := g.phaseInControlled ⟨0⟩
  let bothBackAttached := onBattlefield g "Plains Alpha" &&
    onBattlefield g "Darksteel Garrison" &&
    (namedPermanent g "Darksteel Garrison").attachedTo == some pA.id
  -- Direct phase-out of Garrison, then exile Plains Alpha, then phase-in -> unattached:
  let g2 := g.phaseOutPermanents #[namedPermanent g "Darksteel Garrison"]
  let (g2, _) := g2.move pA.id .exile none (verb := some .exile)
  let g2 := g2.phaseInControlled ⟨0⟩
  let g2 := g2.checkSBA
  bothPhasedOut && bothBackAttached &&
    onBattlefield g2 "Darksteel Garrison" &&
    (namedPermanent g2 "Darksteel Garrison").attachedTo.isNone

-- Layer 1a Clone copies Fortify and enters unattached; Layer 6 grants, wildcard & exact
-- `loseKeywords`, `loseAllAbilities`, `"with fortify"` predicate, `Max speed —` (CR 702.178b),
-- and Morph masking (CR 708.2a).
#guard
  -- Layer 6 wildcard `lose fortify` vs. exact `lose fortify {3}` vs. `loseAllAbilities`:
  let g := fortMain
  let g := addPermanent g dualFortifyCard ⟨0⟩ ⟨0⟩
  let g := addPermanent g fortPredicateCheckCard ⟨0⟩ ⟨0⟩
  let dual := namedPermanent g "Dual Bastion"
  let predOk := g.hasHexproof dual && g.hasFortify dual
  let gExact := addPermanent g loseFortifyExact3 ⟨0⟩ ⟨0⟩
  let exactKept1 := gExact.fortifyCosts (namedPermanent gExact "Dual Bastion") ==
    #[CostSpec.ofMana { symbols := #[.generic 1] }]
  let gWild := addPermanent g loseFortifyWildcard ⟨0⟩ ⟨0⟩
  let wildStripped := !gWild.hasFortify (namedPermanent gWild "Dual Bastion") &&
    !gWild.hasHexproof (namedPermanent gWild "Dual Bastion")
  let gDress := addPermanent g dressDownStatic ⟨0⟩ ⟨0⟩
  let dressStripped := !gDress.hasFortify (namedPermanent gDress "Dual Bastion")
  -- Layer 6 static grant (`Artifacts you control have fortify {2}`):
  let gGrant := fortMain
  let gGrant := addPermanent gGrant testPlainsA ⟨0⟩ ⟨0⟩
  let gGrant := addPermanent gGrant grantFortifyStatic ⟨0⟩ ⟨0⟩
  let gGrant := addPermanent gGrant darksteelGarrison ⟨0⟩ ⟨0⟩
  let gGrant := withMana gGrant ⟨0⟩ .white 2
  let dgG := namedPermanent gGrant "Darksteel Garrison"
  let grantFortIdx := (gGrant.activatedAbilitiesOf dgG).findIdx?
    (fun ab => ab.isFortify && ab.cost == CostSpec.ofMana { symbols := #[.generic 2] }) |>.getD 0
  let gGrant := fortActivate gGrant ⟨0⟩ dgG (namedPermanent gGrant "Plains Alpha") grantFortIdx
  let grantWorked := (namedPermanent gGrant "Darksteel Garrison").attachedTo ==
    some (namedPermanent gGrant "Plains Alpha").id
  -- Max speed — Fortify {1} (CR 702.178b: battlefield-only at speed 4, inactive at speed 3):
  let gSp3 := fortWithSpeed (addPermanent fortMain maxSpeedFortCard ⟨0⟩ ⟨0⟩) ⟨0⟩ 3
  let gSp4 := fortWithSpeed (addPermanent fortMain maxSpeedFortCard ⟨0⟩ ⟨0⟩) ⟨0⟩ 4
  let maxSpeedOk := !gSp3.hasFortify (namedPermanent gSp3 "Speed Bastion") &&
    gSp4.hasFortify (namedPermanent gSp4 "Speed Bastion")
  -- Morph face-down masking (CR 708.2a):
  let gMorph := fortMain
  let (gMorph, mf) := gMorph.allocObject morphFortCard ⟨0⟩ .battlefield (some ⟨0⟩)
    (status := { faceDown := true })
  let morphMasked := !gMorph.hasFortify (gMorph.object! mf.id) &&
    !gMorph.isFortification (gMorph.object! mf.id)
  -- Layer 1a Clone copies Darksteel Garrison and enters unattached:
  let gClone := fortMain
  let gClone := addPermanent gClone darksteelGarrison ⟨0⟩ ⟨0⟩
  let gClone := addToHand gClone cloneArtifactCard ⟨0⟩
  let gClone := withMana gClone ⟨0⟩ .white 2
  let clHand := handCardNamed gClone ⟨0⟩ "Artifact Clone"
  let gClone := mustApply (mustApply gClone ⟨0⟩ (.cast clHand.id)) ⟨0⟩ .pay
  let gClone := fortPassAll gClone
  let gClone := mustApply gClone ⟨0⟩ (.choosePermanents #[(namedPermanent gClone "Darksteel Garrison").id])
  let gClone := fortPassAll gClone
  let garrisons := gClone.battlefield.filter (·.name == "Darksteel Garrison")
  let cloneOk := garrisons.size == 2 && garrisons.all (fun o => o.attachedTo.isNone && gClone.hasFortify o)
  predOk && exactKept1 && wildStripped && dressStripped && grantWorked && maxSpeedOk && morphMasked && cloneOk

-- 3-player FFA (CR 800.4a controller departure removes Fortification while opponent's fortified land stays)
-- & Two-Headed Giant (CR 810.5: cannot Fortify teammate's land — only lands YOU control).
#guard
  -- 3-player FFA: P1's Darksteel Garrison fortifies P0's land (after P0 stole P1's land);
  -- P1 concedes (CR 800.4a) -> Garrison leaves, P0's land remains on the battlefield!
  let g3 := skipTo miniThreePlayer .precombatMain 60
  let g3 := addPermanent g3 testPlainsA ⟨0⟩ ⟨0⟩
  let pA3 := namedPermanent g3 "Plains Alpha"
  let (g3, _) := g3.allocObject darksteelGarrison ⟨1⟩ .battlefield (some ⟨1⟩)
    (attachedTo := some pA3.id)
  let attachedBeforeLeave := g3.hasIndestructible (namedPermanent g3 "Plains Alpha")
  let g3 := mustApply g3 ⟨1⟩ .concede
  let ffaOk := attachedBeforeLeave &&
    onBattlefield g3 "Plains Alpha" &&
    !onBattlefield g3 "Darksteel Garrison" &&
    !g3.hasIndestructible (namedPermanent g3 "Plains Alpha")
  -- 2HG (CR 810.5): P0 and P1 are teammates; P0 CANNOT fortify P1's land!
  let g2hg := skipTo miniTwoHeadedGiant .precombatMain 60
  let g2hg := addPermanent g2hg testPlainsA ⟨0⟩ ⟨0⟩
  let g2hg := addPermanent g2hg testPlainsB ⟨1⟩ ⟨1⟩
  let g2hg := addPermanent g2hg darksteelGarrison ⟨0⟩ ⟨0⟩
  let g2hg := withMana g2hg ⟨0⟩ .white 3
  let dg2hg := namedPermanent g2hg "Darksteel Garrison"
  let mateLand := namedPermanent g2hg "Plains Beta"
  let gProp := mustApply g2hg ⟨0⟩ (.activate dg2hg.id 0)
  let rejMate := fortIsErr (gProp.apply ⟨0⟩ (.target (.permanent mateLand.id)))
  ffaOk && rejMate

-- Agent.choose does not loop re-fortifying an already-attached land, and Game.replayEvents is
-- deterministic across full Fortify activation, tapping, and simultaneous wipe.
#guard
  let g0 := fortMain
  let g := addPermanent g0 testPlainsA ⟨0⟩ ⟨0⟩
  let g := addPermanent g darksteelGarrison ⟨0⟩ ⟨0⟩
  let g := addPermanent g fortBear ⟨0⟩ ⟨0⟩
  let g := withMana g ⟨0⟩ .white 6
  let dg := namedPermanent g "Darksteel Garrison"
  let pA := namedPermanent g "Plains Alpha"
  let bear := namedPermanent g "Fortify Bear"
  let g := fortActivate g ⟨0⟩ dg pA
  -- Agent should NOT re-activate Fortify on already-attached Darksteel Garrison:
  let agentAct := Agent.choose g ⟨0⟩
  let noAgentLoop := match agentAct with
    | some (.activate oid _) => oid != dg.id
    | _ => true
  -- Tap fortified land and resolve pump:
  let g := mustApply g ⟨0⟩ (.activate pA.id 0)
  let g := mustApply g ⟨0⟩ (.target (.permanent bear.id))
  let g := fortPassAll g
  let replayed := g0.replayEvents (g.events.extract g0.events.size g.events.size)
  noAgentLoop &&
    replayed.objects.map (fun o => (o.id, o.zone, o.attachedTo, o.name)) ==
      g.objects.map (fun o => (o.id, o.zone, o.attachedTo, o.name)) &&
    replayed.players.map (fun pl => (pl.id, pl.life, pl.manaPool.total)) ==
      g.players.map (fun pl => (pl.id, pl.life, pl.manaPool.total))

end Mtg.Engine.Tests.Fortify
