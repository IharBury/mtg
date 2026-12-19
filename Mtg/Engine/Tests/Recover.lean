import Mtg.Engine.Catalog
import Mtg.Engine.Catalog.FinalFantasy
import Mtg.Engine.Game
import Mtg.Engine.Agent
import Mtg.Engine.Tests.Common

/-!
# Recover (CR 702.59)

End-to-end parser, canonical `ToOracle` round-trip, and runtime gameplay tests
covering **CR 702.59** (*Recover*, **CR 702.59a**) and related rules interactions
(**CR 107.1b**, **CR 113.2c**, **CR 113.6**, **CR 118.3**, **CR 119.4**,
**CR 119.8**, **CR 400.3**, **CR 400.7**, **CR 603.2c**, **CR 603.2d**,
**CR 603.6c**, **CR 603.10a**, **CR 605.3a**, **CR 608.2g**, **CR 608.2m**,
**CR 612.2**, **CR 613.1c**, **CR 613.1f**, **CR 614.6**, **CR 702.178b**,
**CR 704.5a**, **CR 704.5d**, **CR 712.8a**, **CR 713.8**, **CR 810.5**,
and **CR 903.4**):

1. **Parser, AST, `HasTextChange`, Commander Color Identity (CR 903.4), Negative Parse Guards,
   & Canonical `ToOracle` Round-Trips**:
   - All seven official Coldsnap Gatherer Recover cards verbatim (including reminder-text
     stripping and canonical `renderFullOracle` structural `BEq CardDef` round-trips):
     *Controvert*, *Garza's Assassin*, *Grim Harvest*, *Icefall*, *Krovikan Rot*,
     *Resize*, and *Sun's Bounty*
   - Hyphen vs. em-dash cost separator, `"pay half your life, rounded up/down"`,
     synthetic non-mana, compound, `{0}`, `{X}`, wildcard `"loses recover"`, and
     multi-instance Recover cards
   - `ParamKeywordTag.recover`, `Keyword.recover`, `KeywordAbility.{isRecover,recoverCosts,
     hasRecover,isCumulative,expand,matchesTag}`, `CardDef.{recoverCosts,hasRecover}`,
     `Deck.keywordColors` (CR 903.4), Layer-3 `HasTextChange`, and negative parse guards
2. **Core CR 702.59a Lifecycle — Mana Cost, CR 608.2g Mana Activation During Resolution,
   Decline, Unpayable, Cast-Then-Recover, Spell-On-Stack Non-Self-Trigger (CR 608.2m),
   Countered Trigger, & Spell Cost Modifiers**:
   - *Grim Harvest* (`Recover {2}{B}`): tapping lands during resolution prompt (CR 608.2g)
     and paying returns to hand as a new object (CR 400.7), immediately recastable
   - Declining exiles *Grim Harvest* from the graveyard
   - Unpayable mana cost rejects `.accept` and exiles on `.decline`
   - Casting *Sun's Bounty* into graveyard then having a creature die triggers Recover
   - Casting *Krovikan Rot* targeting your own 2/2 creature: *Krovikan Rot* is still on
     the stack when the creature dies (CR 608.2m), so it does NOT trigger its own Recover,
     while *Sun's Bounty* already in your graveyard DOES trigger
   - Countering a Recover trigger on the stack leaves the card in the graveyard (neither
     returned nor exiled)
   - Spell cost increasers (CR 601.2f) do NOT increase Recover's resolution payment cost
3. ***Garza's Assassin* (`Recover—Pay half your life, rounded up.`) & Life-Payment Edge Cases**:
   - Even life (20 → pays 10 → 10), odd life (19 → pays 10 → 9), 1 life (1 → pays 1 → 0,
     card returns before CR 704.5a SBA loss), 0 life & negative life (-3) with *Platinum Angel*
     (CR 107.1b / 119.4: pays 0 life and returns), *Platinum Emperion* (`Your life total can't
     change`) at positive life (auto-exiles) vs. 0 life (CR 119.8: pays 0 life and returns),
     decline (exiles, life unchanged)
   - Activating *Garza's Assassin*'s own `"Sacrifice this creature: Destroy target nonblack
     creature."`: sacrificing *Garza's Assassin* does NOT trigger its own Recover, and when
     that ability resolves and destroys another nonblack creature you own, *Garza's Assassin*
     (now already in your graveyard) DOES trigger Recover
   - CR 605.3a / 608.2g: cannot activate mana abilities during non-mana life-payment prompt
4. **CR 603.6c / CR 603.10a Look-Back Semantics & Active-Zone Restrictions**:
   - *Garza's Assassin* dying alone OR simultaneously with another creature you own (*Wrath of
     God*) does NOT trigger its own Recover (it was on the battlefield in `pre`), while a
     Recover card already in your graveyard triggers once per dying creature
   - Card with Recover in hand, library, battlefield, stack, or exile NEVER triggers
   - Animated noncreature permanent dying while a creature DOES trigger (CR 603.10a)
   - Creature that lost its creature type before dying does NOT trigger (CR 603.10a)
   - Noncreature permanent dying, creature discarded from hand, creature milled from library,
     and creature exiled via replacement (*Rest in Peace*) do NOT trigger
   - Creature token dying DOES trigger (hits graveyard before CR 704.5d SBA)
   - Melded creature dying (*Ragnarok, Divine Deliverance*) triggers Recover ONCE (CR 713.8)
   - DFC with Recover only on its back face does NOT function in the graveyard (CR 712.8a)
5. **Owner-Graveyard Isolation (CR 400.3), 3-Player FFA, & Two-Headed Giant (CR 810.5)**:
   - Opponent-owned creature you control dying goes to opponent's graveyard (triggers
     opponent's Recover, NOT yours)
   - Your creature controlled by opponent dying goes to YOUR graveyard (triggers YOUR Recover)
   - 3-player FFA graveyard isolation & APNAP trigger ordering
   - Two-Headed Giant per-player graveyard isolation (teammate's dying creature does NOT
     trigger your Recover)
6. **Card Already Left Graveyard Before Resolution (CR 400.7) & Multiple Instances (CR 113.2c)**:
   - Two simultaneous creature deaths → two Recover triggers: pay first + decline second
     (stays in hand); pay first + pay second (pays cost, stays in hand); decline first +
     pay second (pays cost, stays in exile)
   - Card exiled in response to its Recover trigger → unaffected by trigger resolution
   - Multiple Recover instances on the same card (identical & distinct) trigger independently
7. **Complete Non-Mana, `{0}`, `{X}`, & Compound Recover Costs**:
   - `Recover {0}`, `Recover {X}{B}`, `Recover—Discard a card.` (with cards / empty hand),
     `Recover—Sacrifice a creature.`, `Recover—Exile a card from your graveyard.` (exiling
     another card vs. exiling itself per CR 400.7), `Recover—{1}{B}, Pay 2 life.`, and
     `Recover—{B}, Discard a card.`
8. **Layers 3 & 6, Trigger-Doubler Non-Interaction, `Agent.choose`, & Replay Determinism**:
   - Layer-6 `loseAllAbilities` affecting graveyards (*Yixlid Jailer*-style), wildcard & exact
     `loseKeywords`, battlefield static granting `Recover {1}{B}` to graveyard cards, and
     `Max speed — Recover {1}{B}` (CR 702.178b)
   - Permanent-only death-trigger doubler (*Teysa Karlov*-style) does NOT double graveyard Recover
   - `Agent.choose` and `Game.replayEvents` determinism
-/

namespace Mtg.Engine.Tests.Recover

open Mtg.Engine
open Mtg.Engine.Catalog
open Mtg.Engine.Tests

private def recMain : Game :=
  emptyHand (emptyHand (skipTo started .precombatMain 40) ⟨0⟩) ⟨1⟩

private def recEveryColor (g : Game) (p : PlayerId) (n : Nat) : Game :=
  [Color.white, .blue, .black, .red, .green].foldl (fun acc c => withMana acc p c n) g

private def recRoundtripOk (c : CardDef) : Bool :=
  c.modellingError?.isNone &&
    match parseOracleCard c.renderFullOracle with
    | .ok c2 => c2 == c
    | .error _ => false

private def recIsErr {ε α : Type} : Except ε α → Bool
  | .error _ => true
  | .ok _ => false

private def recWithSpeed (g : Game) (p : PlayerId) (s : Nat) : Game :=
  { g with players := g.players.map fun pl => if pl.id == p then { pl with speed := some s } else pl }

private def recFinishCast (g : Game) (p : PlayerId) : Game :=
  if g.pending == .activateManaAbilities p then mustApply g p .pay else g

private def recPassAll (g : Game) : Game := Id.run do
  let mut cur := g
  for _ in [0:40] do
    if cur.over then break
    match cur.pending with
    | .chooseTriggerToStack _ =>
      cur := applyIdle cur
    | .none =>
      if cur.stack.isEmpty then break
      match cur.actor with
      | some p => cur := mustApply cur p .pass
      | none => break
    | _ => break
  return cur

private def recInGraveyard (g : Game) (p : PlayerId) (name : String) : Bool :=
  g.objects.any fun o => o.zone == .graveyard p && o.name == name

private def recInHand (g : Game) (p : PlayerId) (name : String) : Bool :=
  (g.handObjects p).any fun o => o.name == name

private def recInExile (g : Game) (name : String) : Bool :=
  g.objects.any fun o => o.zone == .exile && o.name == name

private def recTriggerCount (g : Game) (sourceName : String) : Nat :=
  (g.stack.filter fun e =>
    match g.findObject? e.objectId with
    | some o => o.triggeredAbility.isSome && o.name.startsWith sourceName
    | none => false).size

/-! ### Official Coldsnap Recover Cards (Gatherer Oracle Text) -/

private def recControvert : CardDef :=
  fromOracle [
    "Controvert",
    "{2}{U}{U}",
    "Instant",
    "Counter target spell.",
    "Recover {2}{U}{U} (When a creature is put into your graveyard from the battlefield, you may pay {2}{U}{U}. If you do, return this card from your graveyard to your hand. Otherwise, exile this card.)"
  ]

private def recGarzasAssassin : CardDef :=
  fromOracle [
    "Garza's Assassin",
    "{B}{B}{B}",
    "Creature — Human Assassin",
    "2/2",
    "Sacrifice this creature: Destroy target nonblack creature.",
    "Recover—Pay half your life, rounded up. (When another creature is put into your graveyard from the battlefield, you may pay half your life, rounded up. If you do, return this card from your graveyard to your hand. Otherwise, exile this card.)"
  ]

private def recGrimHarvest : CardDef :=
  fromOracle [
    "Grim Harvest",
    "{1}{B}",
    "Instant",
    "Return target creature card from your graveyard to your hand.",
    "Recover {2}{B} (When a creature is put into your graveyard from the battlefield, you may pay {2}{B}. If you do, return this card from your graveyard to your hand. Otherwise, exile this card.)"
  ]

private def recIcefall : CardDef :=
  fromOracle [
    "Icefall",
    "{2}{R}{R}",
    "Sorcery",
    "Destroy target artifact or land.",
    "Recover {R}{R} (When a creature is put into your graveyard from the battlefield, you may pay {R}{R}. If you do, return this card from your graveyard to your hand. Otherwise, exile this card.)"
  ]

private def recKrovikanRot : CardDef :=
  fromOracle [
    "Krovikan Rot",
    "{2}{B}",
    "Instant",
    "Destroy target creature with power 2 or less.",
    "Recover {1}{B}{B} (When a creature is put into your graveyard from the battlefield, you may pay {1}{B}{B}. If you do, return this card from your graveyard to your hand. Otherwise, exile this card.)"
  ]

private def recResize : CardDef :=
  fromOracle [
    "Resize",
    "{1}{G}",
    "Instant",
    "Target creature gets +3/+3 until end of turn.",
    "Recover {1}{G} (When a creature is put into your graveyard from the battlefield, you may pay {1}{G}. If you do, return this card from your graveyard to your hand. Otherwise, exile this card.)"
  ]

private def recSunsBounty : CardDef :=
  fromOracle [
    "Sun's Bounty",
    "{1}{W}",
    "Instant",
    "You gain 4 life.",
    "Recover {1}{W} (When a creature is put into your graveyard from the battlefield, you may pay {1}{W}. If you do, return this card from your graveyard to your hand. Otherwise, exile this card.)"
  ]

/-! ### Synthetic Recover & Support Fixtures -/

private def recBear : CardDef :=
  fromOracle [
    "Recover Test Bear",
    "{1}{G}",
    "Creature — Bear",
    "2/2"
  ]

private def recBlackBear : CardDef :=
  fromOracle [
    "Black Bear",
    "{1}{B}",
    "Creature — Bear",
    "2/2"
  ]

private def recRelic : CardDef :=
  fromOracle [
    "Test Relic",
    "{1}",
    "Artifact"
  ]

private def recAnimateArtifact : CardDef :=
  fromOracle [
    "Animate Relic",
    "{U}",
    "Instant",
    "Target artifact becomes a 2/2 artifact creature until end of turn."
  ]

private def recMurder : CardDef :=
  fromOracle [
    "Test Murder",
    "{B}",
    "Instant",
    "Destroy target creature."
  ]

private def recShatter : CardDef :=
  fromOracle [
    "Test Shatter",
    "{R}",
    "Instant",
    "Destroy target artifact."
  ]

private def recWrath : CardDef :=
  fromOracle [
    "Test Wrath",
    "{2}{W}{W}",
    "Sorcery",
    "Destroy all creatures."
  ]

private def recStifle : CardDef :=
  fromOracle [
    "Test Stifle",
    "{U}",
    "Instant",
    "Counter target activated or triggered ability."
  ]

private def recGraveyardExile : CardDef :=
  fromOracle [
    "Test Graveyard Exile",
    "{B}",
    "Instant",
    "Exile target card from a graveyard."
  ]

private def recRestInPeace : CardDef :=
  fromOracle [
    "Test Rest in Peace",
    "{1}{W}",
    "Enchantment",
    "If a card or token would be put into a graveyard from anywhere, exile it instead."
  ]

private def recPlatinumAngel : CardDef :=
  fromOracle [
    "Test Platinum Angel",
    "{7}",
    "Artifact Creature — Angel",
    "4/4",
    "You can't lose the game and your opponents can't win the game."
  ]

private def recPlatinumEmperion : CardDef :=
  fromOracle [
    "Test Platinum Emperion",
    "{8}",
    "Artifact Creature — Golem",
    "8/8",
    "Your life total can't change."
  ]

private def recThalia : CardDef :=
  fromOracle [
    "Test Thalia",
    "{1}{W}",
    "Creature — Human Soldier",
    "2/1",
    "Noncreature spells cost {1} more to cast."
  ]

private def recTeysa : CardDef :=
  fromOracle [
    "Test Teysa",
    "{2}{W}{B}",
    "Creature — Human Advisor",
    "2/4",
    "If a creature dying causes a triggered ability of a permanent you control to trigger, that ability triggers an additional time."
  ]

private def recYixlidJailer : CardDef :=
  fromOracle [
    "Test Yixlid Jailer",
    "{1}{B}",
    "Creature — Zombie Wizard",
    "2/1",
    "Cards in graveyards lose all abilities."
  ]

private def recLoseRecoverStatic : CardDef :=
  fromOracle [
    "Recover Nullifier",
    "{1}{W}",
    "Enchantment",
    "Cards in graveyards lose recover."
  ]

private def recGrantRecoverStatic : CardDef :=
  fromOracle [
    "Recover Enabler",
    "{2}{B}",
    "Enchantment",
    "Creature cards in your graveyard have recover {1}{B}."
  ]

private def recZeroCost : CardDef :=
  fromOracle [
    "Zero Recover",
    "{W}",
    "Instant",
    "You gain 1 life.",
    "Recover {0}"
  ]

private def recXCost : CardDef :=
  fromOracle [
    "X Recover",
    "{B}",
    "Instant",
    "You gain 1 life.",
    "Recover {X}{B}"
  ]

private def recDiscardCost : CardDef :=
  fromOracle [
    "Discard Recover",
    "{B}",
    "Instant",
    "You gain 1 life.",
    "Recover—Discard a card."
  ]

private def recSacCost : CardDef :=
  fromOracle [
    "Sacrifice Recover",
    "{B}",
    "Instant",
    "You gain 1 life.",
    "Recover—Sacrifice a creature."
  ]

private def recExileGyCost : CardDef :=
  fromOracle [
    "Exile Graveyard Recover",
    "{B}",
    "Instant",
    "You gain 1 life.",
    "Recover—Exile a card from your graveyard."
  ]

private def recCompoundLifeCost : CardDef :=
  fromOracle [
    "Compound Life Recover",
    "{B}",
    "Instant",
    "You gain 1 life.",
    "Recover—{1}{B}, Pay 2 life."
  ]

private def recCompoundDiscardCost : CardDef :=
  fromOracle [
    "Compound Discard Recover",
    "{B}",
    "Instant",
    "You gain 1 life.",
    "Recover—{B}, Discard a card."
  ]

private def recDoubleIdentical : CardDef :=
  fromOracle [
    "Double Recover",
    "{B}",
    "Instant",
    "You gain 1 life.",
    "Recover {1}{B}",
    "Recover {1}{B}"
  ]

private def recDoubleDistinct : CardDef :=
  fromOracle [
    "Distinct Double Recover",
    "{B}",
    "Instant",
    "You gain 1 life.",
    "Recover {1}{B}",
    "Recover—Pay 2 life."
  ]

private def recColorlessWithBlackRecover : CardDef :=
  fromOracle [
    "Colorless Recover Relic",
    "{2}",
    "Artifact",
    "Recover {2}{B}"
  ]

private def recHalfDownCost : CardDef :=
  fromOracle [
    "Half Down Recover",
    "{B}",
    "Instant",
    "You gain 1 life.",
    "Recover—Pay half your life, rounded down."
  ]

private def recHyphenAssassin : CardDef :=
  fromOracle [
    "Garza's Assassin",
    "{B}{B}{B}",
    "Creature — Human Assassin",
    "2/2",
    "Sacrifice this creature: Destroy target nonblack creature.",
    "Recover-Pay half your life, rounded up."
  ]

private def recMaxSpeedCard : CardDef :=
  fromOracle [
    "Max Speed Recover",
    "{1}{B}",
    "Instant",
    "You gain 1 life.",
    "Max speed — Recover {1}{B}"
  ]

private def recDfcBackOnly : CardDef :=
  let back : CardDef :=
    fromOracle [
      "Back Recover Face",
      "",
      "Creature — Spirit",
      "2/2",
      "Recover {1}{B}"
    ]
  { fromOracle [
      "Front Plain Face",
      "{1}{B}",
      "Creature — Human",
      "2/2"
    ] with otherFace := some back }

private def recReconfigureCreature : CardDef :=
  fromOracle [
    "Reconfigure Blade",
    "{1}",
    "Artifact Creature — Equipment",
    "2/2",
    "Reconfigure {1}"
  ]

/-! ### Section 1: Parser, AST, `HasTextChange`, CR 903.4 Color Identity, & Canonical Round-Trips -/

-- All 7 official Coldsnap Recover cards parse cleanly with zero modelling errors and round-trip structurally.
#guard recRoundtripOk recControvert
#guard recRoundtripOk recGarzasAssassin
#guard recRoundtripOk recGrimHarvest
#guard recRoundtripOk recIcefall
#guard recRoundtripOk recKrovikanRot
#guard recRoundtripOk recResize
#guard recRoundtripOk recSunsBounty

-- Exact Gatherer canonical Oracle text check for Garza's Assassin & Grim Harvest.
#guard recGarzasAssassin.hasRecover == true
#guard recGarzasAssassin.recoverCosts ==
  #[CostSpec.ofItem (.payLife (.binary .divCeil (.playerMetric .life .you) (.const 2)))]
#guard recGarzasAssassin.renderFullOracle.contains "Recover—Pay half your life, rounded up."
#guard recHyphenAssassin == recGarzasAssassin
#guard recGrimHarvest.hasRecover == true
#guard recGrimHarvest.recoverCosts ==
  #[CostSpec.ofMana { symbols := #[.generic 2, .colored .black] }]
#guard recGrimHarvest.renderFullOracle.contains "Recover {2}{B}"

-- Synthetic Recover variants round-trip structurally.
#guard recRoundtripOk recZeroCost
#guard recRoundtripOk recXCost
#guard recRoundtripOk recDiscardCost
#guard recRoundtripOk recSacCost
#guard recRoundtripOk recExileGyCost
#guard recRoundtripOk recCompoundLifeCost
#guard recRoundtripOk recCompoundDiscardCost
#guard recRoundtripOk recDoubleIdentical
#guard recRoundtripOk recDoubleDistinct
#guard recRoundtripOk recColorlessWithBlackRecover
#guard recRoundtripOk recHalfDownCost
#guard recRoundtripOk recLoseRecoverStatic
#guard recRoundtripOk recGrantRecoverStatic
#guard recRoundtripOk recMaxSpeedCard

-- ParamKeywordTag, KeywordAbility helpers, cumulativity, and displayOrder.
#guard ParamKeywordTag.ofOracle? "recover" == some .recover
#guard ParamKeywordTag.recover.oracleName == "recover"
#guard (Keyword.recover (CostSpec.ofMana (ManaCost.ofGeneric 2))).matchesTag (.param .recover)
#guard (Keyword.recover (CostSpec.ofMana (ManaCost.ofGeneric 2))).isCumulative == true
#guard recDoubleIdentical.recoverCosts.size == 2
#guard recDoubleDistinct.recoverCosts.size == 2

-- Commander color identity (CR 903.4): Recover mana cost contributes to color identity.
#guard cardFullColorIdentity recColorlessWithBlackRecover == ColorSet.singleton .black
#guard cardFullColorIdentity recGrimHarvest == ColorSet.singleton .black
#guard cardFullColorIdentity recControvert == ColorSet.singleton .blue
#guard cardFullColorIdentity recIcefall == ColorSet.singleton .red
#guard cardFullColorIdentity recResize == ColorSet.singleton .green
#guard cardFullColorIdentity recSunsBounty == ColorSet.singleton .white

-- Layer-3 HasTextChange transforms subtypes and colors inside Recover's CostSpec.
#guard
  let kw := Keyword.recover (CostSpec.ofItem (.sacrifice (.exact 1) (.filter (.hasSubtype (.literal .swamp)))))
  let tc : TextChange := .replaceCreatureType .swamp .island
  let kw' := HasTextChange.applyTextChanges #[tc] kw
  kw' == Keyword.recover (CostSpec.ofItem (.sacrifice (.exact 1) (.filter (.hasSubtype (.literal .island)))))

#guard
  let kw := Keyword.recover (CostSpec.ofItem (.exile (.exact 1) .yourGraveyard (.filter (.hasColor (.literal .blue)))))
  let tc : TextChange := .replaceColorWord .blue .red
  let kw' := HasTextChange.applyTextChanges #[tc] kw
  kw' == Keyword.recover (CostSpec.ofItem (.exile (.exact 1) .yourGraveyard (.filter (.hasColor (.literal .red)))))

-- Negative parse guards: bare "Recover" without a cost is not a valid keyword line.
#guard Mtg.Engine.Parser.parseKeywordAbility "Recover" == none
#guard Mtg.Engine.Parser.parseKeywordAbility "Recover—" == none
#guard Mtg.Engine.Parser.parseKeywordAbility "Recover banana" == none

/-! ### Section 2: Core CR 702.59a Lifecycle — Mana Cost, CR 608.2g, Decline, Unpayable, Cast-Then-Recover -/

-- Paying Grim Harvest's Recover {2}{B} by tapping 3 Swamps DURING resolution (CR 608.2g) returns it to hand as a new object (CR 400.7).
#guard
  let g := recMain
  let g := addToGraveyard g recGrimHarvest ⟨0⟩
  let oldId := (namedGraveyardCard g ⟨0⟩ "Grim Harvest").id
  let g := addPermanent g recBear ⟨0⟩ ⟨0⟩
  let g := addPermanent g swamp ⟨0⟩ ⟨0⟩
  let g := addPermanent g swamp ⟨0⟩ ⟨0⟩
  let g := addPermanent g swamp ⟨0⟩ ⟨0⟩
  let g := addToHand g recMurder ⟨0⟩
  let g := withMana g ⟨0⟩ .black 1
  let bear := namedPermanent g "Recover Test Bear"
  let murd := handCardNamed g ⟨0⟩ "Test Murder"
  let g := mustApply (proposeTargeted g ⟨0⟩ murd.id (.permanent bear.id)) ⟨0⟩ .pay
  -- Resolve Murder → bear dies → Grim Harvest's Recover triggers onto stack.
  let g := mustApply (mustApply g ⟨0⟩ .pass) ⟨1⟩ .pass
  let trigOnStack := recTriggerCount g "Grim Harvest" == 1
  -- Resolve Recover trigger → opens optional mana-cost choice prompt.
  let g := mustApply (mustApply g ⟨0⟩ .pass) ⟨1⟩ .pass
  let promptOpen := match g.pending with | .resolutionChoice p (.chooseBool ..) => p == ⟨0⟩ | _ => false
  -- Cannot accept yet (0 mana in pool).
  let acceptTooEarly := recIsErr (g.apply ⟨0⟩ .accept)
  -- Activate mana abilities (tap 3 Swamps) during resolution per CR 608.2g!
  let swamps := g.battlefield.filter fun o => o.name == "Swamp"
  let g := mustApply g ⟨0⟩ (.activate swamps[0]!.id 0)
  let g := mustApply g ⟨0⟩ (.activate swamps[1]!.id 0)
  let g := mustApply g ⟨0⟩ (.activate swamps[2]!.id 0)
  -- Now accept to pay {2}{B} and return Grim Harvest to hand.
  let g := mustApply g ⟨0⟩ .accept
  let newId := (handCardNamed g ⟨0⟩ "Grim Harvest").id
  trigOnStack && promptOpen && acceptTooEarly &&
    recInHand g ⟨0⟩ "Grim Harvest" && !recInGraveyard g ⟨0⟩ "Grim Harvest" && !recInExile g "Grim Harvest" &&
    newId != oldId && (g.player ⟨0⟩).manaPool.total == 0

-- Declining Grim Harvest's Recover exiles it from the graveyard.
#guard
  let g := recMain
  let g := addToGraveyard g recGrimHarvest ⟨0⟩
  let g := addPermanent g recBear ⟨0⟩ ⟨0⟩
  let g := addToHand g recMurder ⟨0⟩
  let g := withMana g ⟨0⟩ .black 4
  let bear := namedPermanent g "Recover Test Bear"
  let murd := handCardNamed g ⟨0⟩ "Test Murder"
  let g := mustApply (proposeTargeted g ⟨0⟩ murd.id (.permanent bear.id)) ⟨0⟩ .pay
  let g := recPassAll g
  let g := mustApply g ⟨0⟩ .decline
  recInExile g "Grim Harvest" && !recInGraveyard g ⟨0⟩ "Grim Harvest" && !recInHand g ⟨0⟩ "Grim Harvest" &&
    (g.player ⟨0⟩).manaPool.total == 3

-- Unpayable mana cost (0 mana, no lands): accept fails, decline exiles Grim Harvest.
#guard
  let g := recMain
  let g := addToGraveyard g recGrimHarvest ⟨0⟩
  let g := addPermanent g recBear ⟨0⟩ ⟨0⟩
  let g := addToHand g recMurder ⟨0⟩
  let g := withMana g ⟨0⟩ .black 1
  let bear := namedPermanent g "Recover Test Bear"
  let murd := handCardNamed g ⟨0⟩ "Test Murder"
  let g := mustApply (proposeTargeted g ⟨0⟩ murd.id (.permanent bear.id)) ⟨0⟩ .pay
  let g := recPassAll g
  let rejectAccept := recIsErr (g.apply ⟨0⟩ .accept)
  let g := mustApply g ⟨0⟩ .decline
  rejectAccept && recInExile g "Grim Harvest" && !recInGraveyard g ⟨0⟩ "Grim Harvest"

-- Casting Sun's Bounty into graveyard, then casting Krovikan Rot targeting your own 2/2:
-- Krovikan Rot is still on the stack when the 2/2 dies (CR 608.2m), so ONLY Sun's Bounty triggers!
#guard
  let g := recMain
  let g := addToHand g recSunsBounty ⟨0⟩
  let g := addToHand g recKrovikanRot ⟨0⟩
  let g := addPermanent g recBear ⟨0⟩ ⟨0⟩
  let g := withMana g ⟨0⟩ .white 6
  let g := withMana g ⟨0⟩ .black 4
  -- Cast & resolve Sun's Bounty → goes to graveyard, life becomes 24.
  let sb := handCardNamed g ⟨0⟩ "Sun's Bounty"
  let g := mustApply (mustApply g ⟨0⟩ (.cast sb.id)) ⟨0⟩ .pay
  let g := recPassAll g
  let sbInGy := recInGraveyard g ⟨0⟩ "Sun's Bounty" && (g.player ⟨0⟩).life == 24
  -- Cast Krovikan Rot targeting our own 2/2 Bear.
  let kr := handCardNamed g ⟨0⟩ "Krovikan Rot"
  let bear := namedPermanent g "Recover Test Bear"
  let g := mustApply (proposeTargeted g ⟨0⟩ kr.id (.permanent bear.id)) ⟨0⟩ .pay
  -- Resolve Krovikan Rot → Bear dies, Krovikan Rot moves to graveyard after, ONLY Sun's Bounty triggers!
  let g := mustApply (mustApply g ⟨0⟩ .pass) ⟨1⟩ .pass
  let onlySbTriggered := recTriggerCount g "Sun's Bounty" == 1 && recTriggerCount g "Krovikan Rot" == 0
  let krNowInGy := recInGraveyard g ⟨0⟩ "Krovikan Rot"
  -- Resolve Sun's Bounty's Recover and pay {1}{W}.
  let g := recPassAll g
  let g := withMana g ⟨0⟩ .white 2
  let g := mustApply g ⟨0⟩ .accept
  sbInGy && onlySbTriggered && krNowInGy &&
    recInHand g ⟨0⟩ "Sun's Bounty" && recInGraveyard g ⟨0⟩ "Krovikan Rot"

-- Countering a Recover trigger on the stack (*Stifle*) leaves the card in the graveyard (neither returned nor exiled).
#guard
  let g := recMain
  let g := addToGraveyard g recGrimHarvest ⟨0⟩
  let g := addPermanent g recBear ⟨0⟩ ⟨0⟩
  let g := addToHand g recMurder ⟨0⟩
  let g := addToHand g recStifle ⟨1⟩
  let g := withMana g ⟨0⟩ .black 4
  let g := withMana g ⟨1⟩ .blue 2
  let bear := namedPermanent g "Recover Test Bear"
  let murd := handCardNamed g ⟨0⟩ "Test Murder"
  let g := mustApply (proposeTargeted g ⟨0⟩ murd.id (.permanent bear.id)) ⟨0⟩ .pay
  let g := mustApply (mustApply g ⟨0⟩ .pass) ⟨1⟩ .pass
  let trigId := g.stack.back!.objectId
  -- P0 passes priority; P1 casts Stifle targeting the Recover trigger.
  let g := mustApply g ⟨0⟩ .pass
  let stf := handCardNamed g ⟨1⟩ "Test Stifle"
  let g := mustApply (proposeTargeted g ⟨1⟩ stf.id (.card trigId)) ⟨1⟩ .pay
  let g := recPassAll g
  g.stack.isEmpty && g.pending == .none &&
    recInGraveyard g ⟨0⟩ "Grim Harvest" && !recInHand g ⟨0⟩ "Grim Harvest" && !recInExile g "Grim Harvest"

-- Spell cost increaser (Thalia: noncreature spells cost {1} more) does NOT affect Recover's triggered-ability cost.
#guard
  let g := recMain
  let g := addToGraveyard g recGrimHarvest ⟨0⟩
  let g := addPermanent g recBear ⟨0⟩ ⟨0⟩
  let g := addPermanent g recThalia ⟨1⟩ ⟨1⟩
  let g := addToHand g recMurder ⟨0⟩
  -- Murder costs {1}{B} due to Thalia; leave exact {2}{B} remaining for Grim Harvest's Recover.
  let g := withMana g ⟨0⟩ .black 5
  let bear := namedPermanent g "Recover Test Bear"
  let murd := handCardNamed g ⟨0⟩ "Test Murder"
  let g := mustApply (proposeTargeted g ⟨0⟩ murd.id (.permanent bear.id)) ⟨0⟩ .pay
  let g := recPassAll g
  let g := mustApply g ⟨0⟩ .accept
  recInHand g ⟨0⟩ "Grim Harvest" && (g.player ⟨0⟩).manaPool.total == 0

/-! ### Section 3: Garza's Assassin (`Recover—Pay half your life, rounded up.`) & Life Edge Cases -/

-- Even life (20 → pays 10 → 10 life) & cannot activate mana abilities during non-mana prompt (CR 605.3a / 608.2g).
#guard
  let g := recMain
  let g := addToGraveyard g recGarzasAssassin ⟨0⟩
  let g := addPermanent g recBear ⟨0⟩ ⟨0⟩
  let g := addPermanent g swamp ⟨0⟩ ⟨0⟩
  let g := addToHand g recMurder ⟨0⟩
  let g := withMana g ⟨0⟩ .black 1
  let bear := namedPermanent g "Recover Test Bear"
  let murd := handCardNamed g ⟨0⟩ "Test Murder"
  let g := mustApply (proposeTargeted g ⟨0⟩ murd.id (.permanent bear.id)) ⟨0⟩ .pay
  let g := recPassAll g
  let noManaDuringLifePrompt := !g.canActivateManaAbility ⟨0⟩
  let g := mustApply g ⟨0⟩ .accept
  noManaDuringLifePrompt && recInHand g ⟨0⟩ "Garza's Assassin" && (g.player ⟨0⟩).life == 10

-- Odd life (19 → half rounded up = 10 → 9 life).
#guard
  let g := recMain
  let g := g.setLifeTotal ⟨0⟩ 19
  let g := addToGraveyard g recGarzasAssassin ⟨0⟩
  let g := addPermanent g recBear ⟨0⟩ ⟨0⟩
  let g := addToHand g recMurder ⟨0⟩
  let g := withMana g ⟨0⟩ .black 1
  let bear := namedPermanent g "Recover Test Bear"
  let murd := handCardNamed g ⟨0⟩ "Test Murder"
  let g := mustApply (proposeTargeted g ⟨0⟩ murd.id (.permanent bear.id)) ⟨0⟩ .pay
  let g := recPassAll g
  let g := mustApply g ⟨0⟩ .accept
  recInHand g ⟨0⟩ "Garza's Assassin" && (g.player ⟨0⟩).life == 9

-- Odd life with half rounded down (19 → half rounded down = 9 → 10 life).
#guard
  let g := recMain
  let g := g.setLifeTotal ⟨0⟩ 19
  let g := addToGraveyard g recHalfDownCost ⟨0⟩
  let g := addPermanent g recBear ⟨0⟩ ⟨0⟩
  let g := addToHand g recMurder ⟨0⟩
  let g := withMana g ⟨0⟩ .black 1
  let bear := namedPermanent g "Recover Test Bear"
  let murd := handCardNamed g ⟨0⟩ "Test Murder"
  let g := mustApply (proposeTargeted g ⟨0⟩ murd.id (.permanent bear.id)) ⟨0⟩ .pay
  let g := recPassAll g
  let g := mustApply g ⟨0⟩ .accept
  recInHand g ⟨0⟩ "Half Down Recover" && (g.player ⟨0⟩).life == 10

-- 1 life → pays 1 life (returns Garza's Assassin to hand, then CR 704.5a SBA causes P0 to lose at 0 life).
#guard
  let g := recMain
  let g := g.setLifeTotal ⟨0⟩ 1
  let g := addToGraveyard g recGarzasAssassin ⟨0⟩
  let g := addPermanent g recBear ⟨0⟩ ⟨0⟩
  let g := addToHand g recMurder ⟨0⟩
  let g := withMana g ⟨0⟩ .black 1
  let bear := namedPermanent g "Recover Test Bear"
  let murd := handCardNamed g ⟨0⟩ "Test Murder"
  let g := mustApply (proposeTargeted g ⟨0⟩ murd.id (.permanent bear.id)) ⟨0⟩ .pay
  let g := recPassAll g
  let g := mustApply g ⟨0⟩ .accept
  recInHand g ⟨0⟩ "Garza's Assassin" && (g.player ⟨0⟩).life == 0 && (g.player ⟨0⟩).lost

-- 0 life & negative life (-3) with Platinum Angel: CR 107.1b clamps negative half to 0, CR 119.4 allows paying 0 life.
#guard
  let runAt (life : Int) : Bool :=
    let g := recMain
    let g := g.setLifeTotal ⟨0⟩ life
    let g := addPermanent g recPlatinumAngel ⟨0⟩ ⟨0⟩
    let g := addToGraveyard g recGarzasAssassin ⟨0⟩
    let g := addPermanent g recBear ⟨0⟩ ⟨0⟩
    let g := addToHand g recMurder ⟨0⟩
    let g := withMana g ⟨0⟩ .black 1
    let bear := namedPermanent g "Recover Test Bear"
    let murd := handCardNamed g ⟨0⟩ "Test Murder"
    let g := mustApply (proposeTargeted g ⟨0⟩ murd.id (.permanent bear.id)) ⟨0⟩ .pay
    let g := recPassAll g
    let g := mustApply g ⟨0⟩ .accept
    recInHand g ⟨0⟩ "Garza's Assassin" && (g.player ⟨0⟩).life == life && !g.over
  runAt 0 && runAt (-3)

-- Platinum Emperion ("Your life total can't change"):
-- At positive life (10), cannot pay 5 life → automatically exiles Garza's Assassin;
-- At 0 life (with Platinum Angel), paying 0 life doesn't change life total (CR 119.8) → CAN pay and return!
#guard
  let g1 := recMain
  let g1 := g1.setLifeTotal ⟨0⟩ 10
  let g1 := addPermanent g1 recPlatinumEmperion ⟨0⟩ ⟨0⟩
  let g1 := addToGraveyard g1 recGarzasAssassin ⟨0⟩
  let g1 := addPermanent g1 recBear ⟨0⟩ ⟨0⟩
  let g1 := addToHand g1 recMurder ⟨0⟩
  let g1 := withMana g1 ⟨0⟩ .black 1
  let bear1 := namedPermanent g1 "Recover Test Bear"
  let murd1 := handCardNamed g1 ⟨0⟩ "Test Murder"
  let g1 := mustApply (proposeTargeted g1 ⟨0⟩ murd1.id (.permanent bear1.id)) ⟨0⟩ .pay
  let g1 := recPassAll g1
  let posAutoExiled :=
    g1.pending == .none && recInExile g1 "Garza's Assassin" && (g1.player ⟨0⟩).life == 10
  let g2 := recMain
  let g2 := g2.setLifeTotal ⟨0⟩ 0
  let g2 := addPermanent g2 recPlatinumAngel ⟨0⟩ ⟨0⟩
  let g2 := addPermanent g2 recPlatinumEmperion ⟨0⟩ ⟨0⟩
  let g2 := addToGraveyard g2 recGarzasAssassin ⟨0⟩
  let g2 := addPermanent g2 recBear ⟨0⟩ ⟨0⟩
  let g2 := addToHand g2 recMurder ⟨0⟩
  let g2 := withMana g2 ⟨0⟩ .black 1
  let bear2 := namedPermanent g2 "Recover Test Bear"
  let murd2 := handCardNamed g2 ⟨0⟩ "Test Murder"
  let g2 := mustApply (proposeTargeted g2 ⟨0⟩ murd2.id (.permanent bear2.id)) ⟨0⟩ .pay
  let g2 := recPassAll g2
  let g2 := mustApply g2 ⟨0⟩ .accept
  let zeroStillPayable := recInHand g2 ⟨0⟩ "Garza's Assassin" && (g2.player ⟨0⟩).life == 0
  posAutoExiled && zeroStillPayable

-- Declining Garza's Assassin's Recover exiles it and leaves life unchanged.
#guard
  let g := recMain
  let g := addToGraveyard g recGarzasAssassin ⟨0⟩
  let g := addPermanent g recBear ⟨0⟩ ⟨0⟩
  let g := addToHand g recMurder ⟨0⟩
  let g := withMana g ⟨0⟩ .black 1
  let bear := namedPermanent g "Recover Test Bear"
  let murd := handCardNamed g ⟨0⟩ "Test Murder"
  let g := mustApply (proposeTargeted g ⟨0⟩ murd.id (.permanent bear.id)) ⟨0⟩ .pay
  let g := recPassAll g
  let g := mustApply g ⟨0⟩ .decline
  recInExile g "Garza's Assassin" && (g.player ⟨0⟩).life == 20

-- Garza's Assassin activating its own sacrifice ability targeting another nonblack creature you own:
-- 1) Sacrificing Garza's Assassin does NOT trigger its own Recover (it was on the battlefield in `pre`).
-- 2) When the ability resolves and destroys the other creature, Garza's Assassin (now in graveyard) DOES trigger!
#guard
  let g := recMain
  let g := addPermanent g recGarzasAssassin ⟨0⟩ ⟨0⟩
  let g := addPermanent g recBear ⟨0⟩ ⟨0⟩
  let ass := namedPermanent g "Garza's Assassin"
  let bear := namedPermanent g "Recover Test Bear"
  let g := mustApply (mustApply g ⟨0⟩ (.activate ass.id 0)) ⟨0⟩ (.target (.permanent bear.id))
  -- Sacrifice cost already moved Garza's Assassin to graveyard; NO Recover trigger from its own sacrifice.
  let noSelfTrig := recInGraveyard g ⟨0⟩ "Garza's Assassin" && recTriggerCount g "Garza's Assassin" == 0
  -- Resolve the activated ability → destroys Bear → Garza's Assassin (already in GY) triggers Recover!
  let g := mustApply (mustApply g ⟨0⟩ .pass) ⟨1⟩ .pass
  let trigAfterBear := recTriggerCount g "Garza's Assassin" == 1
  let g := recPassAll g
  let g := mustApply g ⟨0⟩ .accept
  noSelfTrig && trigAfterBear && recInHand g ⟨0⟩ "Garza's Assassin" && (g.player ⟨0⟩).life == 10

/-! ### Section 4: CR 603.6c / CR 603.10a Look-Back Semantics & Active-Zone Restrictions -/

-- Garza's Assassin dying alone OR simultaneously with another creature (*Wrath of God*) does NOT trigger
-- its own Recover (it was on the battlefield in `pre`), while Grim Harvest ALREADY in graveyard triggers TWICE.
#guard
  let g := recMain
  let g := addPermanent g recGarzasAssassin ⟨0⟩ ⟨0⟩
  let g := addPermanent g recBear ⟨0⟩ ⟨0⟩
  let g := addToGraveyard g recGrimHarvest ⟨0⟩
  let g := addToHand g recWrath ⟨0⟩
  let g := withMana g ⟨0⟩ .white 4
  let wrath := handCardNamed g ⟨0⟩ "Test Wrath"
  let g := mustApply (mustApply g ⟨0⟩ (.cast wrath.id)) ⟨0⟩ .pay
  let g := mustApply (mustApply g ⟨0⟩ .pass) ⟨1⟩ .pass
  -- Put both simultaneous triggers onto the stack.
  let g := applyIdle (applyIdle g)
  recInGraveyard g ⟨0⟩ "Garza's Assassin" &&
    recTriggerCount g "Garza's Assassin" == 0 &&
    recTriggerCount g "Grim Harvest" == 2

-- Recover in hand, library, battlefield, stack, or exile NEVER triggers when a creature dies.
#guard
  let g := recMain
  let g := addToHand g recGrimHarvest ⟨0⟩
  let g := addToLibraryTop g recSunsBounty ⟨0⟩
  let g := addPermanent g recGarzasAssassin ⟨0⟩ ⟨0⟩
  let g := insertObject g recResize ⟨0⟩ .exile none
  let g := addPermanent g recBear ⟨0⟩ ⟨0⟩
  let g := addToHand g recMurder ⟨0⟩
  let g := withMana g ⟨0⟩ .black 1
  let bear := namedPermanent g "Recover Test Bear"
  let murd := handCardNamed g ⟨0⟩ "Test Murder"
  let g := mustApply (proposeTargeted g ⟨0⟩ murd.id (.permanent bear.id)) ⟨0⟩ .pay
  let g := recPassAll g
  g.stack.isEmpty && g.pending == .none &&
    recInHand g ⟨0⟩ "Grim Harvest" && recInExile g "Resize" && onBattlefield g "Garza's Assassin"

-- Animated noncreature artifact dying while a creature DOES trigger Recover (CR 603.10a).
#guard
  let g := recMain
  let g := addToGraveyard g recGrimHarvest ⟨0⟩
  let g := addPermanent g recRelic ⟨0⟩ ⟨0⟩
  let g := addToHand g recAnimateArtifact ⟨0⟩
  let g := addToHand g recShatter ⟨0⟩
  let g := recEveryColor g ⟨0⟩ 4
  let relic := namedPermanent g "Test Relic"
  let anim := handCardNamed g ⟨0⟩ "Animate Relic"
  let g := mustApply (proposeTargeted g ⟨0⟩ anim.id (.permanent relic.id)) ⟨0⟩ .pay
  let g := recPassAll g
  let shat := handCardNamed g ⟨0⟩ "Test Shatter"
  let g := mustApply (proposeTargeted g ⟨0⟩ shat.id (.permanent relic.id)) ⟨0⟩ .pay
  let g := recPassAll g
  let g := mustApply g ⟨0⟩ .accept
  recInHand g ⟨0⟩ "Grim Harvest"

-- Creature card that isn't a creature on the battlefield (attached Reconfigure Equipment, CR 702.151b)
-- dying does NOT trigger Recover (CR 603.10a).
#guard
  let g := recMain
  let g := addToGraveyard g recGrimHarvest ⟨0⟩
  let g := addPermanent g recBear ⟨0⟩ ⟨0⟩
  let bear := namedPermanent g "Recover Test Bear"
  let g := addAttachedAura g recReconfigureCreature bear ⟨0⟩ ⟨0⟩
  let g := addToHand g recShatter ⟨0⟩
  let g := withMana g ⟨0⟩ .red 2
  let blade := namedPermanent g "Reconfigure Blade"
  let notCreatureOnBf := !g.isCreature blade
  let shat := handCardNamed g ⟨0⟩ "Test Shatter"
  let g := mustApply (proposeTargeted g ⟨0⟩ shat.id (.permanent blade.id)) ⟨0⟩ .pay
  let g := recPassAll g
  notCreatureOnBf && g.pending == .none && recInGraveyard g ⟨0⟩ "Reconfigure Blade" && recInGraveyard g ⟨0⟩ "Grim Harvest"

-- Noncreature permanent dying, creature discarded from hand, creature milled from library,
-- and creature exiled instead of dying (Rest in Peace) do NOT trigger Recover.
#guard
  let g := recMain
  let g := addToGraveyard g recGrimHarvest ⟨0⟩
  -- 1. Noncreature artifact destroyed.
  let g := addPermanent g recRelic ⟨0⟩ ⟨0⟩
  let g := addToHand g recShatter ⟨0⟩
  let g := withMana g ⟨0⟩ .red 1
  let relic := namedPermanent g "Test Relic"
  let shat := handCardNamed g ⟨0⟩ "Test Shatter"
  let g := mustApply (proposeTargeted g ⟨0⟩ shat.id (.permanent relic.id)) ⟨0⟩ .pay
  let g := recPassAll g
  let afterNonCreature := g.pending == .none && recInGraveyard g ⟨0⟩ "Grim Harvest"
  -- 2. Creature card discarded from hand.
  let g := addToHand g recBear ⟨0⟩
  let bearHand := handCardNamed g ⟨0⟩ "Recover Test Bear"
  let g := (g.move bearHand.id (.graveyard ⟨0⟩) (verb := some .discard)).1
  let g := recPassAll g
  let afterDiscard := g.pending == .none && recInGraveyard g ⟨0⟩ "Grim Harvest"
  -- 3. Creature card milled from library.
  let g := addToLibraryTop g recBear ⟨0⟩
  let g := g.mill ⟨0⟩ 1
  let g := recPassAll g
  let afterMill := g.pending == .none && recInGraveyard g ⟨0⟩ "Grim Harvest"
  -- 4. Creature destroyed under Rest in Peace (exiled instead of going to graveyard).
  let g := addPermanent g recRestInPeace ⟨1⟩ ⟨1⟩
  let g := addPermanent g recBear ⟨0⟩ ⟨0⟩
  let g := addToHand g recMurder ⟨0⟩
  let g := withMana g ⟨0⟩ .black 1
  let bearBf := namedPermanent g "Recover Test Bear"
  let murd := handCardNamed g ⟨0⟩ "Test Murder"
  let g := mustApply (proposeTargeted g ⟨0⟩ murd.id (.permanent bearBf.id)) ⟨0⟩ .pay
  let g := recPassAll g
  let afterRip := g.pending == .none && recInGraveyard g ⟨0⟩ "Grim Harvest" && recInExile g "Recover Test Bear"
  afterNonCreature && afterDiscard && afterMill && afterRip

-- Creature token dying DOES trigger Recover (hits owner's graveyard before CR 704.5d SBA).
#guard
  let g := recMain
  let g := addToGraveyard g recGrimHarvest ⟨0⟩
  let (g, _) := g.createToken ⟨0⟩ { recBear with name := "Bear Token", isToken := true }
  let g := addToHand g recMurder ⟨0⟩
  let g := withMana g ⟨0⟩ .black 4
  let tok := namedPermanent g "Bear Token"
  let murd := handCardNamed g ⟨0⟩ "Test Murder"
  let g := mustApply (proposeTargeted g ⟨0⟩ murd.id (.permanent tok.id)) ⟨0⟩ .pay
  let g := recPassAll g
  let g := mustApply g ⟨0⟩ .accept
  recInHand g ⟨0⟩ "Grim Harvest"

-- Melded creature dying (*Ragnarok, Divine Deliverance*) triggers Recover ONCE, not twice (CR 713.8).
#guard
  let gUp := emptyHand (emptyHand (skipTo started .upkeep 40) ⟨0⟩) ⟨1⟩
  let g0 := addPermanent (addPermanent gUp vanilleCheerfulLCie ⟨0⟩ ⟨0⟩) fangFearlessLCie ⟨0⟩ ⟨0⟩
  let g1 := recEveryColor (recPassAll (skipTo g0 .precombatMain 40)) ⟨0⟩ 12
  let g1 :=
    match g1.pending with
    | .resolutionChoice p _ => Idle.settle (mustApply g1 p .accept) 40
    | _ => g1
  let g := addToGraveyard g1 recGrimHarvest ⟨0⟩
  let g := addToHand g recMurder ⟨0⟩
  let rag := namedPermanent g "Ragnarok, Divine Deliverance"
  let murd := handCardNamed g ⟨0⟩ "Test Murder"
  let g := recFinishCast (proposeTargeted g ⟨0⟩ murd.id (.permanent rag.id)) ⟨0⟩
  let g := mustApply (mustApply g ⟨0⟩ .pass) ⟨1⟩ .pass
  -- Ragnarok also has a dies trigger, so both waiting triggers may wait in `.chooseTriggerToStack`;
  -- check that Grim Harvest has exactly ONE waiting/stacked Recover trigger (CR 713.8).
  let ghWaiting := (g.waitingTriggers.filter fun wt => wt.source.name == "Grim Harvest").size
  (recTriggerCount g "Grim Harvest" + ghWaiting) == 1 &&
    recInGraveyard g ⟨0⟩ "Fang, Fearless l'Cie" &&
    recInGraveyard g ⟨0⟩ "Vanille, Cheerful l'Cie"

-- DFC with Recover only on its back face does NOT function in the graveyard (CR 712.8a).
#guard
  let g := recMain
  let g := addToGraveyard g recDfcBackOnly ⟨0⟩
  let g := addPermanent g recBear ⟨0⟩ ⟨0⟩
  let g := addToHand g recMurder ⟨0⟩
  let g := withMana g ⟨0⟩ .black 4
  let bear := namedPermanent g "Recover Test Bear"
  let murd := handCardNamed g ⟨0⟩ "Test Murder"
  let g := mustApply (proposeTargeted g ⟨0⟩ murd.id (.permanent bear.id)) ⟨0⟩ .pay
  let g := recPassAll g
  g.pending == .none && recInGraveyard g ⟨0⟩ "Front Plain Face"

/-! ### Section 5: Owner-Graveyard Isolation (CR 400.3), 3-Player FFA, & Two-Headed Giant (CR 810.5) -/

-- Opponent-owned creature you control dies → goes to opponent's graveyard (triggers opponent's Recover, NOT yours).
-- Your creature opponent controls dies → goes to YOUR graveyard (triggers YOUR Recover, NOT opponent's).
#guard
  let g := recMain
  let g := addToGraveyard g recGrimHarvest ⟨0⟩
  let g := addToGraveyard g recSunsBounty ⟨1⟩
  -- P1 owns Bear A, P0 controls it.
  let g := addPermanent g recBear ⟨1⟩ ⟨0⟩
  let g := addToHand g recMurder ⟨0⟩
  let g := withMana g ⟨0⟩ .black 5
  let g := withMana g ⟨1⟩ .white 4
  let bearA := namedPermanent g "Recover Test Bear"
  let murd := handCardNamed g ⟨0⟩ "Test Murder"
  let g := mustApply (proposeTargeted g ⟨0⟩ murd.id (.permanent bearA.id)) ⟨0⟩ .pay
  let g := mustApply (mustApply g ⟨0⟩ .pass) ⟨1⟩ .pass
  let onlyOppTriggered := recTriggerCount g "Grim Harvest" == 0 && recTriggerCount g "Sun's Bounty" == 1
  let g := recPassAll g
  let g := mustApply g ⟨1⟩ .accept
  let oppRecovered := recInHand g ⟨1⟩ "Sun's Bounty" && recInGraveyard g ⟨0⟩ "Grim Harvest"
  -- Now P0 owns Black Bear, P1 controls it.
  let g := addPermanent g recBlackBear ⟨0⟩ ⟨1⟩
  let g := addToHand g recMurder ⟨0⟩
  let bearB := namedPermanent g "Black Bear"
  let murd2 := handCardNamed g ⟨0⟩ "Test Murder"
  let g := mustApply (proposeTargeted g ⟨0⟩ murd2.id (.permanent bearB.id)) ⟨0⟩ .pay
  let g := mustApply (mustApply g ⟨0⟩ .pass) ⟨1⟩ .pass
  let onlyMineTriggered := recTriggerCount g "Grim Harvest" == 1
  let g := recPassAll g
  let g := mustApply g ⟨0⟩ .accept
  onlyOppTriggered && oppRecovered && onlyMineTriggered && recInHand g ⟨0⟩ "Grim Harvest"

-- 3-player FFA: isolated graveyards & APNAP ordering (P0 active goes on bottom, P1 above, P2 on top).
#guard
  let g := skipTo miniThreePlayer .precombatMain 60
  let g := emptyHand (emptyHand (emptyHand g ⟨0⟩) ⟨1⟩) ⟨2⟩
  let g := addToGraveyard g recGrimHarvest ⟨0⟩
  let g := addToGraveyard g recSunsBounty ⟨1⟩
  let g := addToGraveyard g recResize ⟨2⟩
  let g := addPermanent g recBear ⟨0⟩ ⟨0⟩
  let g := addPermanent g recBear ⟨1⟩ ⟨1⟩
  let g := addPermanent g recBear ⟨2⟩ ⟨2⟩
  let g := addToHand g recWrath ⟨0⟩
  let g := withMana g ⟨0⟩ .white 4
  let g := withMana g ⟨0⟩ .black 3
  let g := withMana g ⟨1⟩ .white 2
  let g := withMana g ⟨2⟩ .green 2
  let wrath := handCardNamed g ⟨0⟩ "Test Wrath"
  let g := mustApply (mustApply g ⟨0⟩ (.cast wrath.id)) ⟨0⟩ .pay
  let g := mustApply (mustApply (mustApply g ⟨0⟩ .pass) ⟨1⟩ .pass) ⟨2⟩ .pass
  -- APNAP: P0 on bottom, P1 middle, P2 top (resolves first).
  let allThree := g.stack.size == 3 &&
    g.stack[0]!.controller == ⟨0⟩ && g.stack[1]!.controller == ⟨1⟩ && g.stack[2]!.controller == ⟨2⟩
  -- P2 accepts, P1 declines, P0 accepts.
  let g := recPassAll g
  let g := mustApply g ⟨2⟩ .accept
  let g := recPassAll g
  let g := mustApply g ⟨1⟩ .decline
  let g := recPassAll g
  let g := mustApply g ⟨0⟩ .accept
  allThree && recInHand g ⟨2⟩ "Resize" && recInExile g "Sun's Bounty" && recInHand g ⟨0⟩ "Grim Harvest"

-- Two-Headed Giant (CR 810.5): teammate's creature dying goes to teammate's graveyard, NOT your graveyard.
#guard
  let g := skipTo miniTwoHeadedGiant .precombatMain 60
  let g := emptyHand (emptyHand (emptyHand (emptyHand g ⟨0⟩) ⟨1⟩) ⟨2⟩) ⟨3⟩
  let g := addToGraveyard g recGrimHarvest ⟨0⟩
  let g := addPermanent g recBear ⟨1⟩ ⟨1⟩ -- P1 is P0's 2HG teammate
  let g := addToHand g recMurder ⟨0⟩
  let g := withMana g ⟨0⟩ .black 4
  let bear := namedPermanent g "Recover Test Bear"
  let murd := handCardNamed g ⟨0⟩ "Test Murder"
  let g := mustApply (proposeTargeted g ⟨0⟩ murd.id (.permanent bear.id)) ⟨0⟩ .pay
  let g := recPassAll g
  g.pending == .none && recInGraveyard g ⟨0⟩ "Grim Harvest"

/-! ### Section 6: Card Already Left Graveyard Before Resolution (CR 400.7) & Multiple Instances (CR 113.2c) -/

-- Two creatures die simultaneously → two Recover triggers for Grim Harvest:
-- (A) Pay first (returns to hand), decline second → stays in hand (NOT exiled)!
-- (B) Pay first (returns to hand), pay second → pays mana again, stays in hand!
-- (C) Decline first (exiles), pay second → pays mana, stays in exile (NOT returned)!
#guard
  let setup : Game :=
    let g := recMain
    let g := addToGraveyard g recGrimHarvest ⟨0⟩
    let g := addPermanent g recBear ⟨0⟩ ⟨0⟩
    let g := addPermanent g recBlackBear ⟨0⟩ ⟨0⟩
    let g := addToHand g recWrath ⟨0⟩
    let g := withMana g ⟨0⟩ .white 4
    let g := withMana g ⟨0⟩ .black 6
    let wrath := handCardNamed g ⟨0⟩ "Test Wrath"
    let g := mustApply (mustApply g ⟨0⟩ (.cast wrath.id)) ⟨0⟩ .pay
    let g := mustApply (mustApply g ⟨0⟩ .pass) ⟨1⟩ .pass
    applyIdle (applyIdle g)
  -- (A) pay first, decline second
  let gA := mustApply (recPassAll setup) ⟨0⟩ .accept
  let gA := mustApply (recPassAll gA) ⟨0⟩ .decline
  let okA := recInHand gA ⟨0⟩ "Grim Harvest" && !recInExile gA "Grim Harvest" && (gA.player ⟨0⟩).manaPool.total == 3
  -- (B) pay first, pay second
  let gB := mustApply (recPassAll setup) ⟨0⟩ .accept
  let gB := mustApply (recPassAll gB) ⟨0⟩ .accept
  let okB := recInHand gB ⟨0⟩ "Grim Harvest" && !recInExile gB "Grim Harvest" && (gB.player ⟨0⟩).manaPool.total == 0
  -- (C) decline first, pay second
  let gC := mustApply (recPassAll setup) ⟨0⟩ .decline
  let gC := mustApply (recPassAll gC) ⟨0⟩ .accept
  let okC := recInExile gC "Grim Harvest" && !recInHand gC ⟨0⟩ "Grim Harvest" && (gC.player ⟨0⟩).manaPool.total == 3
  setup.stack.size == 2 && okA && okB && okC

-- Opponent exiles Grim Harvest from graveyard in response to its Recover trigger → trigger resolves safely (CR 400.7).
#guard
  let g := recMain
  let g := addToGraveyard g recGrimHarvest ⟨0⟩
  let g := addPermanent g recBear ⟨0⟩ ⟨0⟩
  let g := addToHand g recMurder ⟨0⟩
  let g := addToHand g recGraveyardExile ⟨1⟩
  let g := withMana g ⟨0⟩ .black 4
  let g := withMana g ⟨1⟩ .black 1
  let ghId := (namedGraveyardCard g ⟨0⟩ "Grim Harvest").id
  let bear := namedPermanent g "Recover Test Bear"
  let murd := handCardNamed g ⟨0⟩ "Test Murder"
  let g := mustApply (proposeTargeted g ⟨0⟩ murd.id (.permanent bear.id)) ⟨0⟩ .pay
  let g := mustApply (mustApply g ⟨0⟩ .pass) ⟨1⟩ .pass
  -- P0 passes; P1 exiles Grim Harvest from P0's graveyard in response.
  let g := mustApply g ⟨0⟩ .pass
  let exSpell := handCardNamed g ⟨1⟩ "Test Graveyard Exile"
  let g := mustApply (proposeTargeted g ⟨1⟩ exSpell.id (.card ghId)) ⟨1⟩ .pay
  let g := recPassAll g
  -- Grim Harvest is already in exile; Recover trigger still offers payment; paying does NOT pull it from exile.
  let g := mustApply g ⟨0⟩ .accept
  recInExile g "Grim Harvest" && !recInHand g ⟨0⟩ "Grim Harvest" && (g.player ⟨0⟩).manaPool.total == 0

-- Multiple Recover instances on the same card (CR 113.2c): both identical and distinct trigger TWICE for one death.
#guard
  let checkDouble (card : CardDef) (name : String) : Bool :=
    let g := recMain
    let g := addToGraveyard g card ⟨0⟩
    let g := addPermanent g recBear ⟨0⟩ ⟨0⟩
    let g := addToHand g recMurder ⟨0⟩
    let g := withMana g ⟨0⟩ .black 5
    let bear := namedPermanent g "Recover Test Bear"
    let murd := handCardNamed g ⟨0⟩ "Test Murder"
    let g := mustApply (proposeTargeted g ⟨0⟩ murd.id (.permanent bear.id)) ⟨0⟩ .pay
    let g := mustApply (mustApply g ⟨0⟩ .pass) ⟨1⟩ .pass
    let g := applyIdle (applyIdle g)
    let twoTrigs := recTriggerCount g name == 2
    -- Pay the first trigger (returns card to hand), decline the second (no-op since it left graveyard).
    let g := mustApply (recPassAll g) ⟨0⟩ .accept
    let g := mustApply (recPassAll g) ⟨0⟩ .decline
    twoTrigs && recInHand g ⟨0⟩ name && !recInExile g name
  checkDouble recDoubleIdentical "Double Recover" &&
    checkDouble recDoubleDistinct "Distinct Double Recover"

/-! ### Section 7: Complete Non-Mana, `{0}`, `{X}`, & Compound Recover Costs -/

-- Recover {0}: accept returns, decline exiles.
#guard
  let setup : Game :=
    let g := recMain
    let g := addToGraveyard g recZeroCost ⟨0⟩
    let g := addPermanent g recBear ⟨0⟩ ⟨0⟩
    let g := addToHand g recMurder ⟨0⟩
    let g := withMana g ⟨0⟩ .black 1
    let bear := namedPermanent g "Recover Test Bear"
    let murd := handCardNamed g ⟨0⟩ "Test Murder"
    let g := mustApply (proposeTargeted g ⟨0⟩ murd.id (.permanent bear.id)) ⟨0⟩ .pay
    recPassAll g
  let gYes := mustApply setup ⟨0⟩ .accept
  let gNo := mustApply setup ⟨0⟩ .decline
  recInHand gYes ⟨0⟩ "Zero Recover" && recInExile gNo "Zero Recover"

-- Recover {X}{B}: paying X=2 spends {2}{B} and returns; declining exiles.
#guard
  let setup : Game :=
    let g := recMain
    let g := addToGraveyard g recXCost ⟨0⟩
    let g := addPermanent g recBear ⟨0⟩ ⟨0⟩
    let g := addToHand g recMurder ⟨0⟩
    let g := withMana g ⟨0⟩ .black 4
    let bear := namedPermanent g "Recover Test Bear"
    let murd := handCardNamed g ⟨0⟩ "Test Murder"
    let g := mustApply (proposeTargeted g ⟨0⟩ murd.id (.permanent bear.id)) ⟨0⟩ .pay
    recPassAll g
  let gYes := mustApply setup ⟨0⟩ (.chooseX 2)
  let gNo := mustApply setup ⟨0⟩ .decline
  recInHand gYes ⟨0⟩ "X Recover" && (gYes.player ⟨0⟩).manaPool.total == 0 &&
    recInExile gNo "X Recover" && (gNo.player ⟨0⟩).manaPool.total == 3

-- Recover—Discard a card.: with a card in hand (pay returns, decline exiles) & empty hand (auto-exiles).
#guard
  let g1 := recMain
  let g1 := addToGraveyard g1 recDiscardCost ⟨0⟩
  let g1 := addPermanent g1 recBear ⟨0⟩ ⟨0⟩
  let g1 := addToHand g1 recMurder ⟨0⟩
  let g1 := addToHand g1 recRelic ⟨0⟩
  let g1 := withMana g1 ⟨0⟩ .black 1
  let bear := namedPermanent g1 "Recover Test Bear"
  let murd := handCardNamed g1 ⟨0⟩ "Test Murder"
  let relic := handCardNamed g1 ⟨0⟩ "Test Relic"
  let g1 := mustApply (proposeTargeted g1 ⟨0⟩ murd.id (.permanent bear.id)) ⟨0⟩ .pay
  let g1 := recPassAll g1
  let gYes := mustApply g1 ⟨0⟩ (.choosePermanents #[relic.id])
  let gNo := mustApply g1 ⟨0⟩ .decline
  -- Empty hand → auto-exiles without prompt.
  let gEmpty := recMain
  let gEmpty := addToGraveyard gEmpty recDiscardCost ⟨0⟩
  let gEmpty := addPermanent gEmpty recBear ⟨0⟩ ⟨0⟩
  let gEmpty := addToHand gEmpty recMurder ⟨0⟩
  let gEmpty := withMana gEmpty ⟨0⟩ .black 1
  let bearE := namedPermanent gEmpty "Recover Test Bear"
  let murdE := handCardNamed gEmpty ⟨0⟩ "Test Murder"
  let gEmpty := mustApply (proposeTargeted gEmpty ⟨0⟩ murdE.id (.permanent bearE.id)) ⟨0⟩ .pay
  let gEmpty := recPassAll gEmpty
  recInHand gYes ⟨0⟩ "Discard Recover" && recInGraveyard gYes ⟨0⟩ "Test Relic" &&
    recInExile gNo "Discard Recover" && recInHand gNo ⟨0⟩ "Test Relic" &&
    gEmpty.pending == .none && recInExile gEmpty "Discard Recover"

-- Recover—Sacrifice a creature.: sacrificing another creature pays cost & returns; no creatures auto-exiles.
#guard
  let g1 := recMain
  let g1 := addToGraveyard g1 recSacCost ⟨0⟩
  let g1 := addPermanent g1 recBear ⟨0⟩ ⟨0⟩
  let g1 := addPermanent g1 recBlackBear ⟨0⟩ ⟨0⟩
  let g1 := addToHand g1 recMurder ⟨0⟩
  let g1 := withMana g1 ⟨0⟩ .black 1
  let bear := namedPermanent g1 "Recover Test Bear"
  let other := namedPermanent g1 "Black Bear"
  let murd := handCardNamed g1 ⟨0⟩ "Test Murder"
  let g1 := mustApply (proposeTargeted g1 ⟨0⟩ murd.id (.permanent bear.id)) ⟨0⟩ .pay
  let g1 := recPassAll g1
  let gYes := mustApply g1 ⟨0⟩ (.choosePermanents #[other.id])
  -- No remaining creatures → auto-exiles.
  let g2 := recMain
  let g2 := addToGraveyard g2 recSacCost ⟨0⟩
  let g2 := addPermanent g2 recBear ⟨0⟩ ⟨0⟩
  let g2 := addToHand g2 recMurder ⟨0⟩
  let g2 := withMana g2 ⟨0⟩ .black 1
  let bear2 := namedPermanent g2 "Recover Test Bear"
  let murd2 := handCardNamed g2 ⟨0⟩ "Test Murder"
  let g2 := mustApply (proposeTargeted g2 ⟨0⟩ murd2.id (.permanent bear2.id)) ⟨0⟩ .pay
  let g2 := recPassAll g2
  recInHand gYes ⟨0⟩ "Sacrifice Recover" && recInGraveyard gYes ⟨0⟩ "Black Bear" &&
    g2.pending == .none && recInExile g2 "Sacrifice Recover"

-- Recover—Exile a card from your graveyard.:
-- Exiling another graveyard card returns it to hand; exiling ITSELF pays the cost and leaves it in exile (CR 400.7)!
#guard
  let setup : Game :=
    let g := recMain
    let g := addToGraveyard g recExileGyCost ⟨0⟩
    let g := addToGraveyard g recRelic ⟨0⟩
    let g := addPermanent g recBear ⟨0⟩ ⟨0⟩
    let g := addToHand g recMurder ⟨0⟩
    let g := withMana g ⟨0⟩ .black 1
    let bear := namedPermanent g "Recover Test Bear"
    let murd := handCardNamed g ⟨0⟩ "Test Murder"
    let g := mustApply (proposeTargeted g ⟨0⟩ murd.id (.permanent bear.id)) ⟨0⟩ .pay
    recPassAll g
  let selfGy := namedGraveyardCard setup ⟨0⟩ "Exile Graveyard Recover"
  let relicGy := namedGraveyardCard setup ⟨0⟩ "Test Relic"
  let gOther := mustApply setup ⟨0⟩ (.choosePermanents #[relicGy.id])
  let gSelf := mustApply setup ⟨0⟩ (.choosePermanents #[selfGy.id])
  recInHand gOther ⟨0⟩ "Exile Graveyard Recover" && recInExile gOther "Test Relic" &&
    recInExile gSelf "Exile Graveyard Recover" && !recInHand gSelf ⟨0⟩ "Exile Graveyard Recover"

-- Compound mana + life cost (`Recover—{1}{B}, Pay 2 life.`): accept pays both & returns;
-- decline exiles; unpayable life (1 life) auto-exiles.
#guard
  let setup (life : Int) : Game :=
    let g := recMain
    let g := g.setLifeTotal ⟨0⟩ life
    let g := addToGraveyard g recCompoundLifeCost ⟨0⟩
    let g := addPermanent g recBear ⟨0⟩ ⟨0⟩
    let g := addToHand g recMurder ⟨0⟩
    let g := withMana g ⟨0⟩ .black 3
    let bear := namedPermanent g "Recover Test Bear"
    let murd := handCardNamed g ⟨0⟩ "Test Murder"
    let g := mustApply (proposeTargeted g ⟨0⟩ murd.id (.permanent bear.id)) ⟨0⟩ .pay
    recPassAll g
  let g20 := setup 20
  let gYes := mustApply g20 ⟨0⟩ .accept
  let gNo := mustApply g20 ⟨0⟩ .decline
  let gLow := setup 1
  recInHand gYes ⟨0⟩ "Compound Life Recover" && (gYes.player ⟨0⟩).life == 18 && (gYes.player ⟨0⟩).manaPool.total == 0 &&
    recInExile gNo "Compound Life Recover" && (gNo.player ⟨0⟩).life == 20 &&
    gLow.pending == .none && recInExile gLow "Compound Life Recover"

-- Compound mana + pick cost (`Recover—{B}, Discard a card.`): accept pays {B}, then chooses card to discard, returns.
#guard
  let g := recMain
  let g := addToGraveyard g recCompoundDiscardCost ⟨0⟩
  let g := addPermanent g recBear ⟨0⟩ ⟨0⟩
  let g := addToHand g recMurder ⟨0⟩
  let g := addToHand g recRelic ⟨0⟩
  let g := withMana g ⟨0⟩ .black 2
  let bear := namedPermanent g "Recover Test Bear"
  let murd := handCardNamed g ⟨0⟩ "Test Murder"
  let relic := handCardNamed g ⟨0⟩ "Test Relic"
  let g := mustApply (proposeTargeted g ⟨0⟩ murd.id (.permanent bear.id)) ⟨0⟩ .pay
  let g := recPassAll g
  let g := mustApply g ⟨0⟩ .accept
  let g := mustApply g ⟨0⟩ (.choosePermanents #[relic.id])
  recInHand g ⟨0⟩ "Compound Discard Recover" && recInGraveyard g ⟨0⟩ "Test Relic" &&
    (g.player ⟨0⟩).manaPool.total == 0

/-! ### Section 8: Layers 6, Trigger-Doubler Non-Interaction, `Agent.choose`, & Replay Determinism -/

-- Layer-6 loseAllAbilities (*Yixlid Jailer*) and wildcard `loseKeywords #[.recover {}]` suppress Recover in graveyard.
#guard
  let checkSuppressed (hater : CardDef) : Bool :=
    let g := recMain
    let g := addPermanent g hater ⟨1⟩ ⟨1⟩
    let g := addToGraveyard g recGrimHarvest ⟨0⟩
    let g := addPermanent g recBear ⟨0⟩ ⟨0⟩
    let g := addToHand g recMurder ⟨0⟩
    let g := withMana g ⟨0⟩ .black 4
    let bear := namedPermanent g "Recover Test Bear"
    let murd := handCardNamed g ⟨0⟩ "Test Murder"
    let g := mustApply (proposeTargeted g ⟨0⟩ murd.id (.permanent bear.id)) ⟨0⟩ .pay
    let g := recPassAll g
    g.pending == .none && recInGraveyard g ⟨0⟩ "Grim Harvest"
  checkSuppressed recYixlidJailer && checkSuppressed recLoseRecoverStatic

-- CR 113.7a: Once Recover's trigger is on the stack, removing abilities from the graveyard card
-- (*Yixlid Jailer* entering in response) does NOT stop the trigger from resolving.
#guard
  let g := recMain
  let g := addToGraveyard g recGrimHarvest ⟨0⟩
  let g := addPermanent g recBear ⟨0⟩ ⟨0⟩
  let g := addToHand g recMurder ⟨0⟩
  let g := withMana g ⟨0⟩ .black 4
  let bear := namedPermanent g "Recover Test Bear"
  let murd := handCardNamed g ⟨0⟩ "Test Murder"
  let g := mustApply (proposeTargeted g ⟨0⟩ murd.id (.permanent bear.id)) ⟨0⟩ .pay
  let g := mustApply (mustApply g ⟨0⟩ .pass) ⟨1⟩ .pass
  -- Recover trigger is now on the stack; add Yixlid Jailer so Grim Harvest loses all abilities.
  let g := addPermanent g recYixlidJailer ⟨1⟩ ⟨1⟩
  let gh := namedGraveyardCard g ⟨0⟩ "Grim Harvest"
  let lostInGy := !g.hasRecover gh
  let g := recPassAll g
  let g := mustApply g ⟨0⟩ .accept
  lostInGy && recInHand g ⟨0⟩ "Grim Harvest"

-- Keyword predicates `"with recover"` / `"without recover"` parse, round-trip, and evaluate via `hasTag`.
#guard
  let withRecCard := fromOracle [
    "Recover Finder",
    "{1}{B}",
    "Sorcery",
    "Return target card with recover from your graveyard to your hand."
  ]
  let withoutRecCard := fromOracle [
    "Non-Recover Pump",
    "{1}{W}",
    "Instant",
    "Target creature without recover gets +1/+1 until end of turn."
  ]
  let rtOk := recRoundtripOk withRecCard && recRoundtripOk withoutRecCard
  let g := recMain
  let g := addToGraveyard g recGrimHarvest ⟨0⟩
  let g := addToGraveyard g recGarzasAssassin ⟨0⟩
  let g := addToGraveyard g recBear ⟨0⟩
  let gh := namedGraveyardCard g ⟨0⟩ "Grim Harvest"
  let ga := namedGraveyardCard g ⟨0⟩ "Garza's Assassin"
  let bear := namedGraveyardCard g ⟨0⟩ "Recover Test Bear"
  rtOk &&
    KeywordAbility.hasTag (g.currentKeywords gh) (.param .recover) &&
    KeywordAbility.hasTag (g.currentKeywords ga) (.param .recover) &&
    !KeywordAbility.hasTag (g.currentKeywords bear) (.param .recover)

-- Layer-6 battlefield static granting `Recover {1}{B}` to creature cards in your graveyard works end-to-end.
#guard
  let g := recMain
  let g := addPermanent g recGrantRecoverStatic ⟨0⟩ ⟨0⟩
  let g := addToGraveyard g recBlackBear ⟨0⟩
  let g := addPermanent g recBear ⟨0⟩ ⟨0⟩
  let g := addToHand g recMurder ⟨0⟩
  let g := withMana g ⟨0⟩ .black 3
  let bear := namedPermanent g "Recover Test Bear"
  let murd := handCardNamed g ⟨0⟩ "Test Murder"
  let g := mustApply (proposeTargeted g ⟨0⟩ murd.id (.permanent bear.id)) ⟨0⟩ .pay
  let g := recPassAll g
  let g := mustApply g ⟨0⟩ .accept
  recInHand g ⟨0⟩ "Black Bear" && (g.player ⟨0⟩).manaPool.total == 0

-- Max speed — Recover {1}{B} (CR 702.178b): functions in graveyard only at speed 4, not at speed 3.
#guard
  let runAtSpeed (spd : Nat) : Bool :=
    let g := recMain
    let g := recWithSpeed g ⟨0⟩ spd
    let g := addToGraveyard g recMaxSpeedCard ⟨0⟩
    let g := addPermanent g recBear ⟨0⟩ ⟨0⟩
    let g := addToHand g recMurder ⟨0⟩
    let g := withMana g ⟨0⟩ .black 3
    let bear := namedPermanent g "Recover Test Bear"
    let murd := handCardNamed g ⟨0⟩ "Test Murder"
    let g := mustApply (proposeTargeted g ⟨0⟩ murd.id (.permanent bear.id)) ⟨0⟩ .pay
    let g := recPassAll g
    if spd == 4 then
      let g := mustApply g ⟨0⟩ .accept
      recInHand g ⟨0⟩ "Max Speed Recover"
    else
      g.pending == .none && recInGraveyard g ⟨0⟩ "Max Speed Recover"
  runAtSpeed 3 && runAtSpeed 4

-- Permanent-only death-trigger doubler (*Teysa Karlov*) does NOT double graveyard Recover (CR 110.1 / 603.2d).
#guard
  let g := recMain
  let g := addPermanent g recTeysa ⟨0⟩ ⟨0⟩
  let g := addToGraveyard g recGrimHarvest ⟨0⟩
  let g := addPermanent g recBear ⟨0⟩ ⟨0⟩
  let g := addToHand g recMurder ⟨0⟩
  let g := withMana g ⟨0⟩ .black 4
  let bear := namedPermanent g "Recover Test Bear"
  let murd := handCardNamed g ⟨0⟩ "Test Murder"
  let g := mustApply (proposeTargeted g ⟨0⟩ murd.id (.permanent bear.id)) ⟨0⟩ .pay
  let g := mustApply (mustApply g ⟨0⟩ .pass) ⟨1⟩ .pass
  recTriggerCount g "Grim Harvest" == 1

-- Agent.choose accepts Grim Harvest when payable and declines (exiling) when unpayable.
#guard
  let runAgent (extraBlack : Nat) : Game :=
    let g := recMain
    let g := addToGraveyard g recGrimHarvest ⟨0⟩
    let g := addPermanent g recBear ⟨0⟩ ⟨0⟩
    let g := addToHand g recMurder ⟨0⟩
    let g := withMana g ⟨0⟩ .black (1 + extraBlack)
    let bear := namedPermanent g "Recover Test Bear"
    let murd := handCardNamed g ⟨0⟩ "Test Murder"
    let g := mustApply (proposeTargeted g ⟨0⟩ murd.id (.permanent bear.id)) ⟨0⟩ .pay
    let g := recPassAll g
    let act := (Agent.choose g ⟨0⟩).getD .pass
    mustApply g ⟨0⟩ act
  let gPaid := runAgent 3
  let gDecl := runAgent 0
  recInHand gPaid ⟨0⟩ "Grim Harvest" && recInExile gDecl "Grim Harvest"

-- Game.replayEvents determinism for both paid and declined Recover resolutions.
#guard
  let checkReplay (doPay : Bool) : Bool :=
    let g0 := recMain
    let g := addToGraveyard g0 recGrimHarvest ⟨0⟩
    let g := addPermanent g recBear ⟨0⟩ ⟨0⟩
    let g := addToHand g recMurder ⟨0⟩
    let g := withMana g ⟨0⟩ .black 4
    let bear := namedPermanent g "Recover Test Bear"
    let murd := handCardNamed g ⟨0⟩ "Test Murder"
    let g := mustApply (proposeTargeted g ⟨0⟩ murd.id (.permanent bear.id)) ⟨0⟩ .pay
    let g := recPassAll g
    let g := mustApply g ⟨0⟩ (if doPay then .accept else .decline)
    let replayed := g0.replayEvents (g.events.extract g0.events.size g.events.size)
    replayed.objects.map (fun o => (o.id, o.zone, o.name)) ==
      g.objects.map (fun o => (o.id, o.zone, o.name)) &&
      replayed.players.map (fun pl => (pl.id, pl.life, pl.manaPool.total)) ==
      g.players.map (fun pl => (pl.id, pl.life, pl.manaPool.total))
  checkReplay true && checkReplay false

end Mtg.Engine.Tests.Recover
