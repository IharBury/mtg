import Mtg.Engine.Catalog
import Mtg.Engine.Game
import Mtg.Engine.Tests.Common

/-!
# Soulshift (CR 702.46)

End-to-end parser, canonical `ToOracle` round-trip, and runtime gameplay tests
covering every subrule of CR 702.46 (`702.46a–b`):
- Parser, AST, `CountedKeyword.soulshift`, `KeywordAbility.expand`, `isCumulative`,
  `HasTextChange` identity (CR 612.1 / 612.2 / 207.2a / 702.1), non-keyword-counter guard
  (CR 122.1b), negative bare/invalid parse guards, and `renderFullOracle` structural
  `BEq CardDef` round-trips across standalone, inline, duplicate, mixed, `Soulshift 0`,
  static/temporary grant, Equipment/Aura, token, mechanic-label (`Max speed —`, `Solved —`,
  `∞ —`), Backup, keyword-predicate, `loseKeywords`, and `cantHaveKeywords` Oracle forms
- CR 702.46a core death-trigger semantics across destroy, lethal damage (CR 704.5g),
  0-toughness SBA (CR 704.5f), deathtouch damage (CR 704.5h), sacrifice, and Legend rule
  (CR 704.5j); mandatory targeting on stack entry (CR 115.1d / 603.3d removal when no legal
  target exists) with priority before resolution; optional `"you may"` resolution choice
  (accepting returns target Spirit card to hand and triggers `"leaves your graveyard"`
  watchers; declining leaves it in the graveyard without firing leave-graveyard triggers)
- Mana value boundary (`≤ N` vs. `> N`), `Soulshift 0` (targets MV 0 Spirit cards, removed
  per CR 603.3d when only MV ≥ 1 Spirit cards exist), `"Spirit card"` legality across
  Kindred Spirits (CR 308), Changeling cards (CR 702.73a / 604.3), non-Spirit exclusions,
  graveyard Hexproof/Shroud/Protection bypass (CR 702.11b / 702.18a / 702.16b), token
  exclusion (CR 108.2b / 111.6 / 704.5d), `{X}` mana cost (`X = 0` off stack per CR 202.3e),
  split-card combined mana value (CR 202.3d / 709.4b), transforming DFC front-face-only
  graveyard & back-face look-back rules (CR 712.6a / 712.6d / 603.10a), and Adventurer
  normal-face-only graveyard mana value (CR 716.4)
- Self-targeting when the dying Spirit card itself has MV `≤ N`, simultaneous deaths (board
  wipe putting another Spirit into the graveyard in time to be targeted; simultaneous death
  of a Soulshift-granting lord; APNAP stack ordering per CR 603.3b)
- Non-trigger guards (exile, bounce, tuck, finality counter / *Rest in Peace*, discard, mill,
  countered spell, phasing out per CR 702.26d), noncreature permanents (`"this permanent"`),
  token permanents with Soulshift (CR 603.6c / 704.5d), stolen permanents controlled by an
  opponent (CR 400.3 / 603.3a / 603.10a / 109.5), and mid-stack edge cases (target exiled in
  response, CR 400.7 target bounced and discarded back as a new object -> CR 608.2b fizzle
  without `"you may"` prompt, *Stifle*, and non-hand cast-lock non-interference)
- CR 702.46b cumulative multiple instances (printed duplicate `Soulshift 4` + `Soulshift 4`
  targeting two distinct Spirits vs. the same Spirit where the second fizzles per CR 608.2b,
  mixed `Soulshift 1` + `Soulshift 3` where only `Soulshift 3` has a legal target, *Stifle*
  countering one instance, printed + static lord + temporary grant with CR 611.2c locking
  and CR 514.2 cleanup expiry)
- Layers 1a/3/6 (clones/copies per CR 707.2, Layer 3 `Spirit → Goblin` text-change immunity
  per CR 612.1 / 612.2 / 207.2a / 702.1, Equipment/Aura/Emblem/token/`Max speed —` incl.
  CR 702.178b non-battlefield guard/`Solved —`/`∞ —`/Backup grants, `loseAllAbilities`,
  selective `loseKeywords`, CR 613.7a timestamps, CR 101.2 `cantHaveKeywords`, CR 613.8
  dependencies, `"with"`/`"without soulshift"` predicates, and face-down Morph masking per
  CR 708.2a / 708.8 / 708.9)
- CR 603.2d death-trigger doubling (*Teysa Karlov* doubles creature Soulshift, does not
  double noncreature artifact Soulshift; ETB doubler does not double Soulshift), 3-player
  FFA multiplayer (incl. CR 800.4a controller departure), Two-Headed Giant per-head
  graveyard isolation (CR 810.5), and `Game.replayEvents` determinism
-/

namespace Mtg.Engine.Tests

open Mtg.Engine
open Mtg.Engine.Catalog

private def ssMain : Game :=
  emptyHand (emptyHand (skipTo started .precombatMain 40) ⟨0⟩) ⟨1⟩

private def ssEveryColor (g : Game) (p : PlayerId) (n : Nat) : Game :=
  { g with players := g.players.map fun pl =>
      if pl.id == p then
        { pl with manaPool :=
            pl.manaPool
              |>.add (.colored .white) n
              |>.add (.colored .blue) n
              |>.add (.colored .black) n
              |>.add (.colored .red) n
              |>.add (.colored .green) n }
      else pl }

private def ssNextMainOf (g : Game) (p : PlayerId) : Game :=
  let rec go (g : Game) (left : Bool) : Nat → Game
    | 0 => panic! "ssNextMainOf fuel exhausted"
    | n + 1 =>
      if left && g.step == .precombatMain && g.activePlayer == p &&
          g.stack.isEmpty && g.pending == .none then g
      else
        let left' := left || g.step != .precombatMain || g.activePlayer != p
        go (applyIdle g) left' n
  go g false 240

private def ssRoundtripOk (c : CardDef) : Bool :=
  c.modellingError?.isNone &&
    match parseOracleCard c.renderFullOracle with
    | .ok c2 => c2 == c
    | .error _ => false

/-- Put `oid` into its owner's graveyard from the battlefield inside a closed batch,
running SBAs and starting trigger placement without resolving the stack. -/
private def ssKillToGraveyard (g : Game) (oid : ObjectId) : Game :=
  let g1 := g.withBatchCore (cause := some (.oneShotEffect none none (some ⟨0⟩))) fun g =>
    g.destroyPermanent (g.object! oid) (cause := some (.oneShotEffect none none (some ⟨0⟩)))
  g1.receivePriority g1.activePlayer

/-- Sacrifice `oid` inside a closed batch and start trigger placement without resolving. -/
private def ssSacPermanent (g : Game) (oid : ObjectId) (actor : PlayerId := ⟨0⟩) : Game :=
  let g1 := g.applyAbilityEffect actor { body := Instruction.sacrifice .this } #[] (some oid)
  g1.receivePriority g1.activePlayer

/-- Choose `targetId` if `g` is waiting on `.chooseTargets`, otherwise return `g`. -/
private def ssChooseTargetCard (g : Game) (targetId : ObjectId) : Game :=
  match g.pending with
  | .chooseTargets p => mustApply g p (.target (.card targetId))
  | _ => g

/-- Pass priority until the stack empties or a `.resolutionChoice` prompt appears. -/
private def ssResolveTopToPrompt (g : Game) : Game :=
  let rec go (g : Game) : Nat → Game
    | 0 => g
    | n + 1 =>
      if g.over || g.stack.isEmpty then g
      else
        match g.pending with
        | .none => go (mustApply g g.priority .pass) n
        | _ => g
  go g 12

/-- Resolve the top Soulshift trigger and either accept (`doAccept = true`) or decline
(`doAccept = false`) its `"you may"` prompt, then settle the stack. -/
private def ssResolveOptional (g : Game) (doAccept : Bool) : Game :=
  let g1 := ssResolveTopToPrompt g
  let g2 :=
    match g1.pending with
    | .resolutionChoice p _ =>
      mustApply g1 p (if doAccept then .accept else .decline)
    | _ => g1
  Idle.settle g2 24

/-- Kill `oid`, target `gyCardId` on the resulting Soulshift trigger, and accept/decline. -/
private def ssKillAndResolve (g : Game) (oid : ObjectId) (gyCardId : ObjectId)
    (doAccept : Bool := true) : Game :=
  let g1 := ssKillToGraveyard g oid
  let g2 := ssChooseTargetCard g1 gyCardId
  ssResolveOptional g2 doAccept

/-- Whether `p`'s hand contains a card named `name`. -/
private def ssHandHas (g : Game) (p : PlayerId) (name : String) : Bool :=
  (g.handObjects p).any (·.name == name)

/-- Whether `p`'s graveyard contains a card named `name`. -/
private def ssGyHas (g : Game) (p : PlayerId) (name : String) : Bool :=
  ((g.findPlayer? p).map (·.graveyard) |>.getD #[]).any fun id =>
    (g.findObject? id).any (·.name == name)

/-- Count cards in `p`'s hand named `name`. -/
private def ssHandCount (g : Game) (p : PlayerId) (name : String) : Nat :=
  ((g.handObjects p).filter (·.name == name)).size

/-- Legal graveyard card targets accepted by `Game.apply` when `g` is waiting on `.chooseTargets`. -/
private def ssLegalTargetIds (g : Game) : Array ObjectId :=
  match g.pending with
  | .chooseTargets p =>
    g.objects.filterMap fun o =>
      match o.zone with
      | .graveyard _ =>
        match g.apply p (.target (.card o.id)) with
        | .ok _ => some o.id
        | .error _ => none
      | _ => none
  | _ => #[]

/-! ### 1. Parser, Structural AST & Canonical `ToOracle` Round-Trip (CR 702.46a–b) -/

private def ssThiefOfHope : CardDef :=
  fromOracle [
    "Thief of Hope Test", "{2}{B}", "Creature — Spirit", "2/2",
    "Soulshift 2 (When this creature dies, you may return target Spirit card with mana value 2 or less from your graveyard to your hand.)"
  ]

private def ssPromisedKannushi : CardDef :=
  fromOracle [
    "Promised Kannushi Test", "{G}", "Creature — Human Druid", "1/1",
    "Soulshift 7 (When this creature dies, you may return target Spirit card with mana value 7 or less from your graveyard to your hand.)"
  ]

private def ssSelfTargetSpirit : CardDef :=
  fromOracle [
    "Self-Shifting Spirit Test", "{1}{W}", "Creature — Spirit", "2/2",
    "Soulshift 3"
  ]

private def ssBigSpiritSoulshift3 : CardDef :=
  fromOracle [
    "Elder Pine Test", "{3}{G}", "Creature — Spirit", "3/3",
    "Soulshift 3"
  ]

private def ssForkedBranchGarami : CardDef :=
  fromOracle [
    "Forked-Branch Garami Test", "{3}{G}{G}", "Creature — Spirit", "4/4",
    "Soulshift 4",
    "Soulshift 4"
  ]

private def ssMixedSoulshift : CardDef :=
  fromOracle [
    "Twin-Tier Kami Test", "{3}{W}", "Creature — Spirit", "2/3",
    "Soulshift 1",
    "Soulshift 3"
  ]

private def ssZero : CardDef :=
  fromOracle [
    "Empty Lantern Kami Test", "{W}", "Creature — Spirit", "1/1",
    "Soulshift 0"
  ]

private def ssInline : CardDef :=
  fromOracle [
    "Inline Kami Test", "{2}{W}", "Creature — Spirit", "2/2",
    "Flying, soulshift 2"
  ]

private def ssNoncreatureArtifact : CardDef :=
  fromOracle [
    "Shrine Lantern Test", "{2}", "Artifact",
    "Soulshift 3"
  ]

private def ssLegendSpirit : CardDef :=
  fromOracle [
    "Kuro's Lantern Test", "{2}{B}", "Legendary Creature — Spirit", "2/2",
    "Soulshift 2"
  ]

private def ssTempGrant : CardDef :=
  fromOracle [
    "Spirit Guide Chant Test", "{1}{W}", "Instant",
    "Creatures you control gain soulshift 2 until end of turn."
  ]

private def ssStaticLord : CardDef :=
  fromOracle [
    "Spirit Shrine Test", "{2}{W}", "Enchantment",
    "Creatures you control have soulshift 2."
  ]

private def ssEquipment : CardDef :=
  fromOracle [
    "Kami Talisman Test", "{2}", "Artifact — Equipment",
    "Equipped creature has soulshift 3.",
    "Equip {1}"
  ]

private def ssAura : CardDef :=
  fromOracle [
    "Soul Mantle Test", "{1}{W}", "Enchantment — Aura",
    "Enchant creature",
    "Enchanted creature has soulshift 2."
  ]

private def ssTokenMaker : CardDef :=
  fromOracle [
    "Kami Summoning Test", "{2}{W}", "Sorcery",
    "Create a 2/2 white Spirit creature token with soulshift 2."
  ]

private def ssPlainSpiritTokenMaker : CardDef :=
  fromOracle [
    "Plain Spirit Token Maker Test", "{1}{W}", "Sorcery",
    "Create a 1/1 white Spirit creature token."
  ]

private def ssMaxSpeedCard : CardDef :=
  fromOracle [
    "Speed Kami Test", "{2}{W}", "Creature — Pilot", "2/2",
    "Max speed — Soulshift 2"
  ]

private def ssSolvedCase : CardDef :=
  fromOracle [
    "Case of the Shifting Kami Test", "{1}{W}", "Enchantment — Case",
    "To solve — You control two or more creatures.",
    "Solved — Soulshift 2"
  ]

private def ssInfinityCard : CardDef :=
  fromOracle [
    "Harnessed Kami Test", "{2}{W}", "Artifact Creature — Construct", "2/2",
    "{1}: Harness Harnessed Kami Test.",
    "∞ — Soulshift 2"
  ]

private def ssBackupCard : CardDef :=
  fromOracle [
    "Kami Mentor Test", "{3}{W}", "Creature — Human Monk", "2/2",
    "Backup 1",
    "Soulshift 2"
  ]

private def ssPredicateBuff : CardDef :=
  fromOracle [
    "Soulshift Banner Test", "{2}{W}", "Enchantment",
    "Creatures with soulshift get +1/+1."
  ]

private def ssPredicateDepLifelink : CardDef :=
  fromOracle [
    "Soulshift Chapel Test", "{2}{W}", "Enchantment",
    "Creatures with soulshift have lifelink."
  ]

private def ssWithoutCantBlock : CardDef :=
  fromOracle [
    "Spirit Barrier Test", "{2}{B}", "Enchantment",
    "Creatures without soulshift can't block."
  ]

private def ssLoseSoulshift2 : CardDef :=
  fromOracle [
    "Sever Soulshift Test", "{B}", "Instant",
    "Target creature loses soulshift 2 until end of turn."
  ]

private def ssCantHaveSoulshift1 : CardDef :=
  fromOracle [
    "Spirit Seal Test", "{2}{W}", "Enchantment",
    "Creatures your opponents control can't have soulshift 1."
  ]

-- Graveyard target candidates
private def ssSpiritMv0 : CardDef :=
  fromOracle ["Zero-Cost Wisp Test", "{0}", "Creature — Spirit", "0/1"]

private def ssSpiritMv1 : CardDef :=
  fromOracle ["Lantern Kami Test", "{W}", "Creature — Spirit", "1/1", "Flying"]

private def ssSpiritMv2 : CardDef :=
  fromOracle ["Petalmane Baku Test", "{1}{G}", "Creature — Spirit", "1/2"]

private def ssSpiritMv3 : CardDef :=
  fromOracle ["Baku Elder Test", "{2}{G}", "Creature — Spirit", "2/2"]

private def ssSpiritMv4 : CardDef :=
  fromOracle ["Great Kami Test", "{3}{W}", "Creature — Spirit", "3/3"]

private def ssNonSpiritHumanMv1 : CardDef :=
  fromOracle ["Mortal Squire Test", "{W}", "Creature — Human", "1/1"]

private def ssNonSpiritArtifactMv1 : CardDef :=
  fromOracle ["Bronze Bell Test", "{1}", "Artifact"]

private def ssNonSpiritGoblinMv1 : CardDef :=
  fromOracle ["Tiny Goblin Test", "{R}", "Creature — Goblin", "1/1"]

private def ssKindredSpiritInstantMv2 : CardDef :=
  fromOracle [
    "Spirit Invocation Test", "{1}{W}", "Kindred Instant — Spirit",
    "You gain 2 life."
  ]

private def ssChangelingCreatureMv2 : CardDef :=
  fromOracle [
    "Shifting Form Test", "{1}{U}", "Creature — Shapeshifter", "2/2",
    "Changeling"
  ]

private def ssChangelingKindredMv2 : CardDef :=
  fromOracle [
    "Nameless Shifting Test", "{1}{W}", "Kindred Sorcery — Shapeshifter",
    "Changeling",
    "You gain 1 life."
  ]

private def ssProtectedSpiritMv2 : CardDef :=
  fromOracle [
    "Warded Kami Test", "{1}{W}", "Creature — Spirit", "1/1",
    "Hexproof",
    "Shroud",
    "Protection from everything"
  ]

private def ssXCostSpirit : CardDef :=
  fromOracle [
    "Starlight Kami Test", "{X}{W}", "Creature — Spirit", "1/1"
  ]

private def ssSplitSpiritMv5 : CardDef :=
  fromOracle [
    "Waxing Spirit",
    "{1}{W}",
    "Kindred Instant — Spirit",
    "You gain 1 life.",
    "Fuse (You may cast one or both halves of this card from your hand.)",
    "//SPLIT//",
    "Waning Spirit",
    "{2}{B}",
    "Kindred Instant — Spirit",
    "You gain 1 life.",
    "Fuse (You may cast one or both halves of this card from your hand.)"
  ]

private def ssDfcFrontSpiritBackDemon : CardDef :=
  fromOracle [
    "Wandering Kami Test", "{1}{W}", "Creature — Spirit", "2/2",
    "//",
    "Bound Oni Test", "Creature — Demon", "5/5",
    "Color indicator: Black"
  ]

private def ssDfcFrontHumanBackSpirit : CardDef :=
  fromOracle [
    "Possessed Monk Test", "{1}{W}", "Creature — Human", "2/2",
    "//",
    "Unleashed Kami Test", "Creature — Spirit", "3/3",
    "Color indicator: White",
    "Soulshift 2"
  ]

private def ssAdventureSpirit : CardDef :=
  fromOracle [
    "Questing Kami Test", "{2}{W}", "Creature — Spirit", "2/2",
    "//ADV//",
    "Small Blessing Test", "{W}", "Instant — Adventure",
    "You gain 2 life."
  ]

private def ssMorphSpirit : CardDef :=
  fromOracle [
    "Veiled Kami Test", "{1}{U}", "Creature — Spirit", "2/2",
    "Soulshift 2",
    "Morph {1}{U}"
  ]

-- Support / interaction fixtures
private def ssLeaveGyWatcher : CardDef :=
  fromOracle [
    "Graveyard Bell Test", "{2}{W}", "Enchantment",
    "Whenever a card leaves your graveyard, draw a card."
  ]

private def ssTeysa : CardDef :=
  fromOracle [
    "Teysa Test", "{2}{W}{B}", "Legendary Creature — Human Advisor", "2/4",
    "If a creature dying causes a triggered ability of a permanent you control to trigger, that ability triggers an additional time."
  ]

private def ssPanharmonicon : CardDef :=
  fromOracle [
    "Panharmonicon Test", "{4}", "Artifact",
    "If an artifact or creature entering causes a triggered ability of a permanent you control to trigger, that ability triggers an additional time."
  ]

private def ssRestInPeace : CardDef :=
  fromOracle [
    "Rest in Peace Test", "{1}{W}", "Enchantment",
    "If a card or token would be put into a graveyard from anywhere, exile it instead."
  ]

private def ssDrannithLock : CardDef :=
  fromOracle [
    "Graveyard Cast Lock Test", "{1}{W}", "Creature — Human Wizard", "1/3",
    "Your opponents can't cast spells from anywhere other than their hands."
  ]

private def ssExileGyCard : CardDef :=
  fromOracle [
    "Soul Purge Test", "{B}", "Instant",
    "Exile target card from a graveyard."
  ]

private def ssStifle : CardDef :=
  fromOracle [
    "Stifle Test", "{U}", "Instant",
    "Counter target triggered ability."
  ]

private def ssCounterspell : CardDef :=
  fromOracle [
    "Counterspell Test", "{U}{U}", "Instant",
    "Counter target spell."
  ]

private def ssMurder : CardDef :=
  fromOracle [
    "Murder Test", "{1}{B}{B}", "Instant",
    "Destroy target creature."
  ]

private def ssBolt : CardDef :=
  fromOracle [
    "Bolt Test", "{R}", "Instant",
    "Bolt Test deals 3 damage to target creature."
  ]

private def ssShrink : CardDef :=
  fromOracle [
    "Shrink Test", "{B}", "Instant",
    "Target creature gets -2/-2 until end of turn."
  ]

private def ssDeathtouchPing : CardDef :=
  fromOracle [
    "Venomous Archer Test", "{1}{B}", "Creature — Human Archer", "1/1",
    "Deathtouch",
    "{T}: Venomous Archer Test deals 1 damage to target creature."
  ]

private def ssVanilla22 : CardDef :=
  fromOracle ["Vanilla Bear Test", "{1}{G}", "Creature — Bear", "2/2"]

private def ssClone : CardDef :=
  fromOracle [
    "Clone Test", "{3}{U}", "Creature — Shapeshifter", "0/0",
    "You may have Clone Test enter as a copy of any creature on the battlefield."
  ]

#guard
  -- All card forms parse with no modelling errors and round-trip structurally via `renderFullOracle`.
  ssRoundtripOk ssThiefOfHope &&
  ssRoundtripOk ssPromisedKannushi &&
  ssRoundtripOk ssSelfTargetSpirit &&
  ssRoundtripOk ssBigSpiritSoulshift3 &&
  ssRoundtripOk ssForkedBranchGarami &&
  ssRoundtripOk ssMixedSoulshift &&
  ssRoundtripOk ssZero &&
  ssRoundtripOk ssInline &&
  ssRoundtripOk ssNoncreatureArtifact &&
  ssRoundtripOk ssLegendSpirit &&
  ssRoundtripOk ssTempGrant &&
  ssRoundtripOk ssStaticLord &&
  ssRoundtripOk ssEquipment &&
  ssRoundtripOk ssAura &&
  ssRoundtripOk ssTokenMaker &&
  ssRoundtripOk ssMaxSpeedCard &&
  ssRoundtripOk ssSolvedCase &&
  ssRoundtripOk ssInfinityCard &&
  ssRoundtripOk ssBackupCard &&
  ssRoundtripOk ssPredicateBuff &&
  ssRoundtripOk ssPredicateDepLifelink &&
  ssRoundtripOk ssWithoutCantBlock &&
  ssRoundtripOk ssLoseSoulshift2 &&
  ssRoundtripOk ssCantHaveSoulshift1 &&
  -- Structural AST, cumulative flag, displayOrder, tag matching, expansion, and TextChange identity
  ssThiefOfHope.keywords == #[.counted .soulshift 2] &&
  ssForkedBranchGarami.keywords == #[.counted .soulshift 4, .counted .soulshift 4] &&
  ssMixedSoulshift.keywords == #[.counted .soulshift 1, .counted .soulshift 3] &&
  ssZero.keywords == #[.counted .soulshift 0] &&
  ssInline.keywords == #[Keyword.flying, .counted .soulshift 2] &&
  CountedKeyword.soulshift.oracleName == "soulshift" &&
  CountedKeyword.ofOracle? "soulshift" == some .soulshift &&
  CountedKeyword.soulshift.isCumulative == true &&
  (KeywordAbility.counted .soulshift 2).isCumulative == true &&
  (KeywordAbility.counted .soulshift 2).displayOrder == 135 &&
  (KeywordAbility.counted .soulshift 2).displayOrder < (KeywordAbility.foretell (CostSpec.ofGeneric 1)).displayOrder &&
  KeywordAbility.merge #[.counted .soulshift 2] #[.counted .soulshift 2] ==
    #[.counted .soulshift 2, .counted .soulshift 2] &&
  (KeywordAbility.counted .soulshift 0).matchesTag (.param (.counted .soulshift)) &&
  (KeywordAbility.counted .soulshift 7).matchesTag (.param (.counted .soulshift)) &&
  -- CR 122.1b: Soulshift is NOT a keyword counter
  CounterKind.all.all (fun ck =>
    match ck.grantedKeyword? with
    | some (.counted .soulshift _) => false
    | _ => true) &&
  -- Negative parse guards: bare `Soulshift`, negative, `X`, and English word forms are rejected
  (match parseOracleCard "Bad Bare Test\n{1}{W}\nCreature — Spirit\n1/1\nSoulshift" with
   | .error _ => true | .ok _ => false) &&
  (match parseOracleCard "Bad Neg Test\n{1}{W}\nCreature — Spirit\n1/1\nSoulshift -1" with
   | .error _ => true | .ok _ => false) &&
  (match parseOracleCard "Bad X Test\n{1}{W}\nCreature — Spirit\n1/1\nSoulshift X" with
   | .error _ => true | .ok _ => false) &&
  (match parseOracleCard "Bad Word Test\n{1}{W}\nCreature — Spirit\n1/1\nSoulshift one" with
   | .error _ => true | .ok _ => false) &&
  -- Pure CR 702.46a expansion check
  (let exp := KeywordAbility.expand (.counted .soulshift 2)
   exp.triggeredAbilities.size == 1 &&
   exp.staticAbilities.isEmpty &&
   exp.activatedAbilities.isEmpty &&
   exp.specialActions.isEmpty &&
   match exp.triggeredAbilities[0]? with
   | some ab =>
     ab.word == .when &&
     ab.pattern == TriggerPattern.thisDies &&
     ab.pattern.usesLookBack &&
     !ab.pattern.isAttackTrigger &&
     ab.effect.targets == TargetSpec.ofDomain (.object .yourGraveyard (.all #[
       .hasSubtype (.literal .spirit),
       .stat .manaValue .le (.const 2)])) &&
     ab.effect.body == .optional .you none
       (.moveZone (.target 0) (.hand .owner) .returnToHand {})
       .noop
   | none => false) &&
  -- Layer 3 HasTextChange identity on `.counted .soulshift N` (CR 612.1 / 612.2 / 207.2a / 702.1)
  HasTextChange.applyTextChanges
    #[.replaceCreatureType .spirit .goblin, .replaceColorWord .white .blue]
    (KeywordAbility.counted .soulshift 2) == .counted .soulshift 2 &&
  -- Canonical rendered Oracle lines for Soulshift forms
  ssThiefOfHope.renderFullOracle.contains "Soulshift 2" &&
  (ssForkedBranchGarami.renderFullOracle.splitOn "Soulshift 4").length == 3 &&
  ssTempGrant.renderFullOracle.contains "Creatures you control gain soulshift 2 until end of turn." &&
  ssPredicateBuff.renderFullOracle.contains "Creatures with soulshift get +1/+1." &&
  ssLoseSoulshift2.renderFullOracle.contains "Target creature loses soulshift 2 until end of turn." &&
  ssCantHaveSoulshift1.renderFullOracle.contains "Creatures your opponents control can't have soulshift 1."

/-! ### 2. CR 702.46a: Core Death Paths, Targeting, Optional Choice & `Soulshift 0` -/

-- 2a. Destroy, lethal damage (CR 704.5g), 0-toughness SBA (CR 704.5f), deathtouch (CR 704.5h),
-- sacrifice, and Legend rule (CR 704.5j), plus priority before resolution and accept vs. decline!
#guard
  -- (i) Destroy + priority window + accept vs. decline + `"leaves your graveyard"` watcher
  let g0 := addPermanent (addPermanent (addToGraveyard ssMain ssSpiritMv2 ⟨0⟩)
    ssLeaveGyWatcher ⟨0⟩ ⟨0⟩) ssThiefOfHope ⟨0⟩ ⟨0⟩
  let spId := (namedGraveyardCard g0 ⟨0⟩ "Petalmane Baku Test").id
  let thiefId := (namedPermanent g0 "Thief of Hope Test").id
  let hand0 := (g0.handObjects ⟨0⟩).size
  let gTrig := ssKillToGraveyard g0 thiefId
  let gOnStack := ssChooseTargetCard gTrig spId
  -- Priority window: trigger is on stack, Spirit is STILL in graveyard, hand hasn't changed yet
  let priorityWindowOk :=
    gOnStack.stack.size == 1 &&
    gOnStack.pending == .none &&
    ssGyHas gOnStack ⟨0⟩ "Petalmane Baku Test" &&
    !ssHandHas gOnStack ⟨0⟩ "Petalmane Baku Test"
  -- Accepting `"you may"` returns Spirit to hand AND fires `"leaves your graveyard"` draw trigger!
  let gAccept := ssResolveOptional gOnStack true
  let acceptOk :=
    ssHandHas gAccept ⟨0⟩ "Petalmane Baku Test" &&
    !ssGyHas gAccept ⟨0⟩ "Petalmane Baku Test" &&
    (gAccept.handObjects ⟨0⟩).size == hand0 + 2 -- returned Spirit + 1 drawn card
  -- Declining `"you may"` keeps Spirit in graveyard and does NOT fire `"leaves your graveyard"`!
  let gDecline := ssResolveOptional gOnStack false
  let declineOk :=
    !ssHandHas gDecline ⟨0⟩ "Petalmane Baku Test" &&
    ssGyHas gDecline ⟨0⟩ "Petalmane Baku Test" &&
    (gDecline.handObjects ⟨0⟩).size == hand0
  -- (ii) Lethal damage (CR 704.5g) via Bolt
  let gDmg0 := addToHand (ssEveryColor (addPermanent (addToGraveyard ssMain ssSpiritMv2 ⟨0⟩)
    ssThiefOfHope ⟨0⟩ ⟨0⟩) ⟨0⟩ 4) ssBolt ⟨0⟩
  let dmgSpId := (namedGraveyardCard gDmg0 ⟨0⟩ "Petalmane Baku Test").id
  let dmgThiefId := (namedPermanent gDmg0 "Thief of Hope Test").id
  let boltId := (handCardNamed gDmg0 ⟨0⟩ "Bolt Test").id
  let gDmg1 := ssResolveTopToPrompt (mustApply (proposeTargeted gDmg0 ⟨0⟩ boltId (.permanent dmgThiefId)) ⟨0⟩ .pay)
  let gDmgDone := ssResolveOptional (ssChooseTargetCard gDmg1 dmgSpId) true
  let lethalDmgOk := ssHandHas gDmgDone ⟨0⟩ "Petalmane Baku Test"
  -- (iii) 0-toughness SBA (CR 704.5f) via -2/-2
  let gZr0 := addToHand (ssEveryColor (addPermanent (addToGraveyard ssMain ssSpiritMv2 ⟨0⟩)
    ssThiefOfHope ⟨0⟩ ⟨0⟩) ⟨0⟩ 4) ssShrink ⟨0⟩
  let zrSpId := (namedGraveyardCard gZr0 ⟨0⟩ "Petalmane Baku Test").id
  let zrThiefId := (namedPermanent gZr0 "Thief of Hope Test").id
  let shrinkId := (handCardNamed gZr0 ⟨0⟩ "Shrink Test").id
  let gZr1 := ssResolveTopToPrompt (mustApply (proposeTargeted gZr0 ⟨0⟩ shrinkId (.permanent zrThiefId)) ⟨0⟩ .pay)
  let gZrDone := ssResolveOptional (ssChooseTargetCard gZr1 zrSpId) true
  let zeroToughnessOk := ssHandHas gZrDone ⟨0⟩ "Petalmane Baku Test"
  -- (iv) Deathtouch 1 damage SBA (CR 704.5h)
  let gDt0 := addPermanent (addPermanent (addToGraveyard ssMain ssSpiritMv2 ⟨0⟩)
    ssThiefOfHope ⟨0⟩ ⟨0⟩) ssDeathtouchPing ⟨1⟩ ⟨1⟩
  let dtSpId := (namedGraveyardCard gDt0 ⟨0⟩ "Petalmane Baku Test").id
  let dtThiefId := (namedPermanent gDt0 "Thief of Hope Test").id
  let dtArcherId := (namedPermanent gDt0 "Venomous Archer Test").id
  let gDt1 := mustApply gDt0 ⟨0⟩ .pass
  let gDt2 := mustApply (mustApply gDt1 ⟨1⟩ (.activate dtArcherId 0)) ⟨1⟩ (.target (.permanent dtThiefId))
  let gDt3 := ssResolveTopToPrompt gDt2
  let gDtDone := ssResolveOptional (ssChooseTargetCard gDt3 dtSpId) true
  let deathtouchOk := ssHandHas gDtDone ⟨0⟩ "Petalmane Baku Test"
  -- (v) Sacrifice
  let gSac0 := addPermanent (addToGraveyard ssMain ssSpiritMv2 ⟨0⟩) ssThiefOfHope ⟨0⟩ ⟨0⟩
  let sacSpId := (namedGraveyardCard gSac0 ⟨0⟩ "Petalmane Baku Test").id
  let sacThiefId := (namedPermanent gSac0 "Thief of Hope Test").id
  let gSacDone := ssResolveOptional (ssChooseTargetCard (ssSacPermanent gSac0 sacThiefId) sacSpId) true
  let sacOk := ssHandHas gSacDone ⟨0⟩ "Petalmane Baku Test"
  -- (vi) Legend rule SBA (CR 704.5j): second copy enters, first goes to graveyard -> triggers Soulshift!
  let gLeg0 := addToHand (ssEveryColor (addPermanent (addToGraveyard ssMain ssSpiritMv1 ⟨0⟩)
    ssLegendSpirit ⟨0⟩ ⟨0⟩) ⟨0⟩ 6) ssLegendSpirit ⟨0⟩
  let legSpId := (namedGraveyardCard gLeg0 ⟨0⟩ "Lantern Kami Test").id
  let legCardId := (handCardNamed gLeg0 ⟨0⟩ "Kuro's Lantern Test").id
  let gLeg1 := ssResolveTopToPrompt (mustApply (mustApply gLeg0 ⟨0⟩ (.cast legCardId)) ⟨0⟩ .pay)
  let gLeg2 :=
    match gLeg1.pending with
    | .chooseLegend p _ cands =>
      match cands[0]? with
      | some keepId => mustApply gLeg1 p (.keepLegend keepId)
      | none => gLeg1
    | _ => gLeg1
  let gLegDone := ssResolveOptional (ssChooseTargetCard gLeg2 legSpId) true
  let legendRuleOk := ssHandHas gLegDone ⟨0⟩ "Lantern Kami Test"
  priorityWindowOk && acceptOk && declineOk && lethalDmgOk && zeroToughnessOk &&
    deathtouchOk && sacOk && legendRuleOk

-- 2b. Mana value boundary (`≤ N` vs. `> N`), empty graveyard (CR 603.3d), and `Soulshift 0`!
#guard
  -- Empty graveyard -> Soulshift 2 has no legal target -> removed from stack (CR 603.3d)
  let gEmpty0 := addPermanent ssMain ssThiefOfHope ⟨0⟩ ⟨0⟩
  let gEmpty1 := ssKillToGraveyard gEmpty0 (namedPermanent gEmpty0 "Thief of Hope Test").id
  let emptyGyOk := gEmpty1.stack.isEmpty && gEmpty1.pending == .none
  -- Graveyard has MV 0, MV 1, MV 2, MV 3 Spirits + MV 1 Human + MV 1 Artifact:
  -- Soulshift 2 can target ONLY MV 0, 1, 2 Spirits (NOT MV 3 Spirit, NOT Human, NOT Artifact)!
  let gMv0 := addPermanent
    (addToGraveyard (addToGraveyard (addToGraveyard (addToGraveyard (addToGraveyard
      (addToGraveyard ssMain ssSpiritMv0 ⟨0⟩) ssSpiritMv1 ⟨0⟩) ssSpiritMv2 ⟨0⟩)
      ssSpiritMv3 ⟨0⟩) ssNonSpiritHumanMv1 ⟨0⟩) ssNonSpiritArtifactMv1 ⟨0⟩)
    ssThiefOfHope ⟨0⟩ ⟨0⟩
  let id0 := (namedGraveyardCard gMv0 ⟨0⟩ "Zero-Cost Wisp Test").id
  let id1 := (namedGraveyardCard gMv0 ⟨0⟩ "Lantern Kami Test").id
  let id2 := (namedGraveyardCard gMv0 ⟨0⟩ "Petalmane Baku Test").id
  let id3 := (namedGraveyardCard gMv0 ⟨0⟩ "Baku Elder Test").id
  let idHum := (namedGraveyardCard gMv0 ⟨0⟩ "Mortal Squire Test").id
  let idArt := (namedGraveyardCard gMv0 ⟨0⟩ "Bronze Bell Test").id
  let gMv1 := ssKillToGraveyard gMv0 (namedPermanent gMv0 "Thief of Hope Test").id
  let cands := ssLegalTargetIds gMv1
  let mvBoundaryOk :=
    cands.contains id0 && cands.contains id1 && cands.contains id2 &&
    !cands.contains id3 && !cands.contains idHum && !cands.contains idArt &&
    cands.size == 3
  -- `Soulshift 0`: targets MV 0 Spirit, CANNOT target MV 1 Spirit; removed per CR 603.3d if only MV 1 exists!
  let gZ0 := addPermanent (addToGraveyard (addToGraveyard ssMain ssSpiritMv0 ⟨0⟩) ssSpiritMv1 ⟨0⟩)
    ssZero ⟨0⟩ ⟨0⟩
  let zId0 := (namedGraveyardCard gZ0 ⟨0⟩ "Zero-Cost Wisp Test").id
  let zId1 := (namedGraveyardCard gZ0 ⟨0⟩ "Lantern Kami Test").id
  let gZ1 := ssKillToGraveyard gZ0 (namedPermanent gZ0 "Empty Lantern Kami Test").id
  -- Only one legal target (Zero-Cost Wisp Test, MV 0); verify MV 1 is NOT legal and MV 0 returns!
  let gZDone := ssResolveOptional (ssChooseTargetCard gZ1 zId0) true
  let zeroTargetsMv0Ok :=
    (gZ1.pending == .none || ssLegalTargetIds gZ1 == #[zId0]) &&
    !(ssLegalTargetIds gZ1).contains zId1 &&
    ssHandHas gZDone ⟨0⟩ "Zero-Cost Wisp Test" &&
    ssGyHas gZDone ⟨0⟩ "Lantern Kami Test"
  let gZMiss0 := addPermanent (addToGraveyard ssMain ssSpiritMv1 ⟨0⟩) ssZero ⟨0⟩ ⟨0⟩
  let gZMiss1 := ssKillToGraveyard gZMiss0 (namedPermanent gZMiss0 "Empty Lantern Kami Test").id
  let zeroNoMv0Ok := gZMiss1.stack.isEmpty && gZMiss1.pending == .none
  emptyGyOk && mvBoundaryOk && zeroTargetsMv0Ok && zeroNoMv0Ok

-- 2c. What counts as a `"Spirit card"` in your graveyard:
-- Kindred Spirit (CR 308), Changeling creature & Changeling Kindred (CR 702.73a / 604.3),
-- Hexproof/Shroud/Protection Spirit (CR 702.11b / 702.18a / 702.16b), Spirit token exclusion
-- (CR 108.2b / 111.6 / 704.5d), `{X}` off-stack MV = 0 (CR 202.3e), Split combined MV
-- (CR 202.3d / 709.4b), DFC front-face-only & back-face look-back (CR 712.6a / 712.6d / 603.10a),
-- and Adventurer normal-face-only MV (CR 716.4)!
#guard
  -- (i) Kindred Instant — Spirit, Changeling creature, Changeling Kindred, and Protected Spirit are ALL legal!
  let gK0 := addPermanent
    (addToGraveyard (addToGraveyard (addToGraveyard
      (addToGraveyard ssMain ssKindredSpiritInstantMv2 ⟨0⟩)
      ssChangelingCreatureMv2 ⟨0⟩) ssChangelingKindredMv2 ⟨0⟩) ssProtectedSpiritMv2 ⟨0⟩)
    ssThiefOfHope ⟨0⟩ ⟨0⟩
  let kindId := (namedGraveyardCard gK0 ⟨0⟩ "Spirit Invocation Test").id
  let chCrId := (namedGraveyardCard gK0 ⟨0⟩ "Shifting Form Test").id
  let chKnId := (namedGraveyardCard gK0 ⟨0⟩ "Nameless Shifting Test").id
  let protId := (namedGraveyardCard gK0 ⟨0⟩ "Warded Kami Test").id
  let gK1 := ssKillToGraveyard gK0 (namedPermanent gK0 "Thief of Hope Test").id
  let kCands := ssLegalTargetIds gK1
  let kindredChangelingProtOk :=
    kCands.size == 4 &&
    kCands.contains kindId && kCands.contains chCrId &&
    kCands.contains chKnId && kCands.contains protId &&
    ssHandHas (ssResolveOptional (ssChooseTargetCard gK1 kindId) true) ⟨0⟩ "Spirit Invocation Test" &&
    ssHandHas (ssResolveOptional (ssChooseTargetCard gK1 chCrId) true) ⟨0⟩ "Shifting Form Test" &&
    ssHandHas (ssResolveOptional (ssChooseTargetCard gK1 chKnId) true) ⟨0⟩ "Nameless Shifting Test" &&
    ssHandHas (ssResolveOptional (ssChooseTargetCard gK1 protId) true) ⟨0⟩ "Warded Kami Test"
  -- (ii) Spirit token dying simultaneously with Soulshift creature: SBA removes token (CR 704.5d)
  -- and tokens aren't cards (CR 108.2b / 111.6) -> no legal target!
  let gTok0 := addToHand (ssEveryColor (addPermanent ssMain ssThiefOfHope ⟨0⟩ ⟨0⟩) ⟨0⟩ 4)
    ssPlainSpiritTokenMaker ⟨0⟩
  let gTok1 := Idle.settle (mustApply (mustApply gTok0 ⟨0⟩ (.cast (handCardNamed gTok0 ⟨0⟩ "Plain Spirit Token Maker Test").id)) ⟨0⟩ .pay) 20
  let tokId := (gTok1.battlefield.find? fun o => o.printed.isToken && gTok1.hasSubtype o .spirit).get!.id
  let thiefTokId := (namedPermanent gTok1 "Thief of Hope Test").id
  let gTok2 := (gTok1.withBatchCore (cause := some (.oneShotEffect none none (some ⟨0⟩))) fun g =>
    let g := g.destroyPermanent (g.object! tokId) (cause := some (.oneShotEffect none none (some ⟨0⟩)))
    g.destroyPermanent (g.object! thiefTokId) (cause := some (.oneShotEffect none none (some ⟨0⟩)))).receivePriority ⟨0⟩
  let tokenExcludedOk := gTok2.stack.isEmpty && gTok2.pending == .none
  -- (iii) `{X}{W}` Spirit cast with X = 5: on stack MV = 6, in graveyard X = 0 -> MV = 1 (CR 202.3e)!
  let gX0 := addToHand (ssEveryColor ssMain ⟨0⟩ 10) ssXCostSpirit ⟨0⟩
  let xCardId := (handCardNamed gX0 ⟨0⟩ "Starlight Kami Test").id
  let gX1 := Idle.settle (mustApply (mustApply (mustApply gX0 ⟨0⟩ (.cast xCardId)) ⟨0⟩ (.chooseX 5)) ⟨0⟩ .pay) 20
  let xPermId := (namedPermanent gX1 "Starlight Kami Test").id
  let gX2 := Idle.settle (ssKillToGraveyard gX1 xPermId) 20
  let xGyId := (namedGraveyardCard gX2 ⟨0⟩ "Starlight Kami Test").id
  -- Kill a Soulshift 1 creature (MV 1 ≤ 1!): can target Starlight Kami Test!
  let ss1Card : CardDef := fromOracle ["Pure SS1 Test", "{2}{W}", "Creature — Spirit", "2/2", "Soulshift 1"]
  let gX4 := addPermanent gX2 ss1Card ⟨0⟩ ⟨0⟩
  let gXDone := ssKillAndResolve gX4 (namedPermanent gX4 "Pure SS1 Test").id xGyId true
  let xCostMvOk := ssHandHas gXDone ⟨0⟩ "Starlight Kami Test"
  -- (iv) Split Spirit card ({1}{W} // {2}{B}, combined MV = 5 per CR 202.3d / 709.4b):
  -- Soulshift 4 CANNOT target it; Soulshift 5 CAN target it!
  let ss4Card : CardDef := fromOracle ["Pure SS4 Test", "{5}{W}", "Creature — Human", "4/4", "Soulshift 4"]
  let ss5Card : CardDef := fromOracle ["Pure SS5 Test", "{6}{W}", "Creature — Human", "5/5", "Soulshift 5"]
  let gSp4 := addPermanent (addToGraveyard ssMain ssSplitSpiritMv5 ⟨0⟩) ss4Card ⟨0⟩ ⟨0⟩
  let gSp4Dead := ssKillToGraveyard gSp4 (namedPermanent gSp4 "Pure SS4 Test").id
  let gSp5 := addPermanent (addToGraveyard ssMain ssSplitSpiritMv5 ⟨0⟩) ss5Card ⟨0⟩ ⟨0⟩
  let sp5Id := (namedGraveyardCard gSp5 ⟨0⟩ "Waxing Spirit").id
  let gSp5Done := ssKillAndResolve gSp5 (namedPermanent gSp5 "Pure SS5 Test").id sp5Id true
  let splitMvOk := gSp4Dead.stack.isEmpty && gSp4Dead.pending == .none && ssHandHas gSp5Done ⟨0⟩ "Waxing Spirit"
  -- (v) DFCs (CR 712.6a / 712.6d / 603.10a):
  --   (a) Front = Spirit (MV 2), Back = Demon -> dies transformed -> front face in graveyard -> legal for Soulshift 2!
  let gDfcA0 := addPermanent (addPermanent ssMain ssDfcFrontSpiritBackDemon ⟨0⟩ ⟨0⟩) ssThiefOfHope ⟨0⟩ ⟨0⟩
  let dfcAId := (namedPermanent gDfcA0 "Wandering Kami Test").id
  let gDfcA1 := gDfcA0.transformPermanent ⟨0⟩ (some dfcAId)
  let gDfcA2 := Idle.settle (ssKillToGraveyard gDfcA1 dfcAId) 20
  let dfcAGyId := (namedGraveyardCard gDfcA2 ⟨0⟩ "Wandering Kami Test").id
  let gDfcADone := ssKillAndResolve gDfcA2 (namedPermanent gDfcA2 "Thief of Hope Test").id dfcAGyId true
  let dfcFrontSpiritOk := ssHandHas gDfcADone ⟨0⟩ "Wandering Kami Test"
  --   (b) Front = Human (MV 2, no Soulshift), Back = Spirit (Soulshift 2):
  --       - Dying transformed back-face-up TRIGGERS Soulshift 2 (look-back sees back face per CR 712.6d / 603.10a),
  --         AND cannot target itself in graveyard because front face is Human, not Spirit (CR 712.6a)!
  --       - Dying front-face-up does NOT trigger Soulshift 2!
  let gDfcB0 := addPermanent (addToGraveyard ssMain ssSpiritMv1 ⟨0⟩) ssDfcFrontHumanBackSpirit ⟨0⟩ ⟨0⟩
  let dfcBId := (namedPermanent gDfcB0 "Possessed Monk Test").id
  let dfcBSpId := (namedGraveyardCard gDfcB0 ⟨0⟩ "Lantern Kami Test").id
  let gDfcBFrontDead := ssKillToGraveyard gDfcB0 dfcBId
  let gDfcBTrans := gDfcB0.transformPermanent ⟨0⟩ (some dfcBId)
  let gDfcBBackTrig := ssKillToGraveyard gDfcBTrans dfcBId
  let gDfcBBackDone := ssResolveOptional (ssChooseTargetCard gDfcBBackTrig dfcBSpId) true
  -- Verify transformed back-face Spirit in graveyard alone has NO legal target (front face is Human!)
  let gDfcBAlone0 := addPermanent ssMain ssDfcFrontHumanBackSpirit ⟨0⟩ ⟨0⟩
  let dfcBAloneId := (namedPermanent gDfcBAlone0 "Possessed Monk Test").id
  let gDfcBAlone1 := ssKillToGraveyard (gDfcBAlone0.transformPermanent ⟨0⟩ (some dfcBAloneId)) dfcBAloneId
  let dfcBackSoulshiftOk :=
    gDfcBFrontDead.stack.isEmpty &&
    ssHandHas gDfcBBackDone ⟨0⟩ "Lantern Kami Test" &&
    gDfcBAlone1.stack.isEmpty && gDfcBAlone1.pending == .none
  -- (vi) Adventurer card (CR 716.4): main face = Spirit MV 3, Adventure = MV 1 -> in graveyard MV is 3!
  -- Soulshift 2 CANNOT target it; Soulshift 3 CAN target it!
  let gAdv2 := addPermanent (addToGraveyard ssMain ssAdventureSpirit ⟨0⟩) ssThiefOfHope ⟨0⟩ ⟨0⟩
  let gAdv2Dead := ssKillToGraveyard gAdv2 (namedPermanent gAdv2 "Thief of Hope Test").id
  let gAdv3 := addPermanent (addToGraveyard ssMain ssAdventureSpirit ⟨0⟩) ssBigSpiritSoulshift3 ⟨0⟩ ⟨0⟩
  let advGyId := (namedGraveyardCard gAdv3 ⟨0⟩ "Questing Kami Test").id
  let gAdv3Done := ssKillAndResolve gAdv3 (namedPermanent gAdv3 "Elder Pine Test").id advGyId true
  let adventureOk := gAdv2Dead.stack.isEmpty && gAdv2Dead.pending == .none && ssHandHas gAdv3Done ⟨0⟩ "Questing Kami Test"
  kindredChangelingProtOk && tokenExcludedOk && xCostMvOk && splitMvOk &&
    dfcFrontSpiritOk && dfcBackSoulshiftOk && adventureOk

-- 2d. Self-targeting (dying Spirit with MV ≤ N targets itself!) & simultaneous deaths (board wipe + APNAP)!
#guard
  -- (i) Self-targeting: Self-Shifting Spirit Test (Spirit, MV 2, Soulshift 3) dies with empty graveyard ->
  -- ALREADY in graveyard when Soulshift 3 goes on stack -> targets ITSELF and returns itself to hand!
  let gSelf0 := addPermanent ssMain ssSelfTargetSpirit ⟨0⟩ ⟨0⟩
  let selfId := (namedPermanent gSelf0 "Self-Shifting Spirit Test").id
  let gSelf1 := ssKillToGraveyard gSelf0 selfId
  let selfGyId := (namedGraveyardCard gSelf1 ⟨0⟩ "Self-Shifting Spirit Test").id
  let gSelfDone := ssResolveOptional (ssChooseTargetCard gSelf1 selfGyId) true
  let selfTargetOk :=
    ssHandHas gSelfDone ⟨0⟩ "Self-Shifting Spirit Test" &&
    !ssGyHas gSelfDone ⟨0⟩ "Self-Shifting Spirit Test"
  -- (ii) Elder Pine Test (Spirit, MV 4, Soulshift 3) dies with empty graveyard -> MV 4 > 3 -> CANNOT target itself!
  let gNoSelf0 := addPermanent ssMain ssBigSpiritSoulshift3 ⟨0⟩ ⟨0⟩
  let gNoSelf1 := ssKillToGraveyard gNoSelf0 (namedPermanent gNoSelf0 "Elder Pine Test").id
  let noSelfHighMvOk := gNoSelf1.stack.isEmpty && gNoSelf1.pending == .none
  -- (iii) Simultaneous death: Spirit MV 2 and Elder Pine (MV 4, Soulshift 3) die together ->
  -- Spirit MV 2 is ALREADY in graveyard when Soulshift 3 chooses targets -> CAN target it!
  let gSim0 := addPermanent (addPermanent ssMain ssSpiritMv2 ⟨0⟩ ⟨0⟩) ssBigSpiritSoulshift3 ⟨0⟩ ⟨0⟩
  let simSpId := (namedPermanent gSim0 "Petalmane Baku Test").id
  let simElderId := (namedPermanent gSim0 "Elder Pine Test").id
  let gSim1 := (gSim0.withBatchCore (cause := some (.oneShotEffect none none (some ⟨0⟩))) fun g =>
    let g := g.destroyPermanent (g.object! simSpId) (cause := some (.oneShotEffect none none (some ⟨0⟩)))
    g.destroyPermanent (g.object! simElderId) (cause := some (.oneShotEffect none none (some ⟨0⟩)))).receivePriority ⟨0⟩
  let simSpGyId := (namedGraveyardCard gSim1 ⟨0⟩ "Petalmane Baku Test").id
  let gSimDone := ssResolveOptional (ssChooseTargetCard gSim1 simSpGyId) true
  let simultaneousOtherSpiritOk := ssHandHas gSimDone ⟨0⟩ "Petalmane Baku Test"
  -- (iv) Simultaneous death of Soulshift-granting lord and buffed creature -> CR 603.10a look-back still triggers!
  let gLord0 := addPermanent (addPermanent (addToGraveyard ssMain ssSpiritMv2 ⟨0⟩)
    ssStaticLord ⟨0⟩ ⟨0⟩) ssVanilla22 ⟨0⟩ ⟨0⟩
  let lordId := (namedPermanent gLord0 "Spirit Shrine Test").id
  let bearId := (namedPermanent gLord0 "Vanilla Bear Test").id
  let lordSpGyId := (namedGraveyardCard gLord0 ⟨0⟩ "Petalmane Baku Test").id
  let gLord1 := (gLord0.withBatchCore (cause := some (.oneShotEffect none none (some ⟨0⟩))) fun g =>
    let g := g.destroyPermanent (g.object! lordId) (cause := some (.oneShotEffect none none (some ⟨0⟩)))
    g.destroyPermanent (g.object! bearId) (cause := some (.oneShotEffect none none (some ⟨0⟩)))).receivePriority ⟨0⟩
  let gLordDone := ssResolveOptional (ssChooseTargetCard gLord1 lordSpGyId) true
  let simultaneousLordOk := ssHandHas gLordDone ⟨0⟩ "Petalmane Baku Test"
  -- (v) Simultaneous death across both players (CR 603.3b APNAP order):
  -- P0 (active) and P1 (nonactive) each control a Soulshift 2 creature with a Spirit in their own graveyard.
  -- P0 puts trigger on bottom of stack first, P1 puts trigger on top (resolves first)!
  let gAp0 := addPermanent (addPermanent (addToGraveyard (addToGraveyard ssMain ssSpiritMv1 ⟨0⟩)
    ssSpiritMv2 ⟨1⟩) ssThiefOfHope ⟨0⟩ ⟨0⟩) ssBigSpiritSoulshift3 ⟨1⟩ ⟨1⟩
  let p0Perm := (namedPermanent gAp0 "Thief of Hope Test").id
  let p1Perm := (namedPermanent gAp0 "Elder Pine Test").id
  let p0GySp := (namedGraveyardCard gAp0 ⟨0⟩ "Lantern Kami Test").id
  let p1GySp := (namedGraveyardCard gAp0 ⟨1⟩ "Petalmane Baku Test").id
  let gAp1 := (gAp0.withBatchCore (cause := some (.oneShotEffect none none (some ⟨0⟩))) fun g =>
    let g := g.destroyPermanent (g.object! p0Perm) (cause := some (.oneShotEffect none none (some ⟨0⟩)))
    g.destroyPermanent (g.object! p1Perm) (cause := some (.oneShotEffect none none (some ⟨0⟩)))).receivePriority ⟨0⟩
  let gAp2 := ssChooseTargetCard (ssChooseTargetCard gAp1 p0GySp) p1GySp
  let apnapOrderOk :=
    gAp2.stack.size == 2 &&
    gAp2.stack[0]!.controller == ⟨0⟩ &&
    gAp2.stack[1]!.controller == ⟨1⟩
  -- Resolve top (P1) first: P1 gets Petalmane Baku while P0's trigger is still on stack
  let gApMid := ssResolveTopToPrompt gAp2
  let gApAfterP1 :=
    match gApMid.pending with
    | .resolutionChoice p _ => mustApply gApMid p .accept
    | _ => gApMid
  let p1FirstOk :=
    ssHandHas gApAfterP1 ⟨1⟩ "Petalmane Baku Test" &&
    !ssHandHas gApAfterP1 ⟨0⟩ "Lantern Kami Test" &&
    gApAfterP1.stack.size == 1
  let gApDone := ssResolveOptional gApAfterP1 true
  let bothResolvedOk :=
    ssHandHas gApDone ⟨1⟩ "Petalmane Baku Test" &&
    ssHandHas gApDone ⟨0⟩ "Lantern Kami Test"
  selfTargetOk && noSelfHighMvOk && simultaneousOtherSpiritOk && simultaneousLordOk &&
    apnapOrderOk && p1FirstOk && bothResolvedOk

/-! ### 3. Non-Trigger Guards, Noncreature/Token/Stolen Permanents & Mid-Stack Edge Cases -/

-- 3a. Non-graveyard leaves (exile, bounce, tuck, finality counter, Rest in Peace),
-- non-battlefield graveyard moves (discard, mill, countered spell), and phasing out (CR 702.26d)!
#guard
  let gBase := addPermanent (addToGraveyard ssMain ssSpiritMv1 ⟨0⟩) ssThiefOfHope ⟨0⟩ ⟨0⟩
  let baseId := (namedPermanent gBase "Thief of Hope Test").id
  -- Exile from battlefield -> no trigger
  let gEx := (gBase.withBatchCore (cause := some (.oneShotEffect none none (some ⟨0⟩))) fun g =>
    (g.move baseId .exile none (cause := some (.oneShotEffect none none (some ⟨0⟩)))).1).receivePriority ⟨0⟩
  let exileOk := gEx.stack.isEmpty && gEx.pending == .none
  -- Bounce to hand -> no trigger
  let gBnc := (gBase.withBatchCore (cause := some (.oneShotEffect none none (some ⟨0⟩))) fun g =>
    (g.move baseId (.hand ⟨0⟩) none (cause := some (.oneShotEffect none none (some ⟨0⟩)))).1).receivePriority ⟨0⟩
  let bounceOk := gBnc.stack.isEmpty && gBnc.pending == .none
  -- Tuck to library -> no trigger
  let gTuck := (gBase.withBatchCore (cause := some (.oneShotEffect none none (some ⟨0⟩))) fun g =>
    (g.move baseId (.library ⟨0⟩) none (cause := some (.oneShotEffect none none (some ⟨0⟩)))).1).receivePriority ⟨0⟩
  let tuckOk := gTuck.stack.isEmpty && gTuck.pending == .none
  -- Finality counter -> exiled instead of graveyard -> no trigger
  let gFin0 := gBase.addCounters (gBase.object! baseId) .finality 1
  let gFin1 := ssKillToGraveyard gFin0 baseId
  let finalityOk := gFin1.stack.isEmpty && gFin1.pending == .none
  -- Rest in Peace -> exiled instead of graveyard -> no trigger
  let gRip0 := addPermanent gBase ssRestInPeace ⟨0⟩ ⟨0⟩
  let gRip1 := ssKillToGraveyard gRip0 baseId
  let ripOk := gRip1.stack.isEmpty && gRip1.pending == .none
  -- Phasing out (CR 702.26d) -> no trigger
  let gPh := (gBase.withBatchCore (cause := some (.oneShotEffect none none (some ⟨0⟩))) fun g =>
    g.phaseOut (g.object! baseId)).receivePriority ⟨0⟩
  let phaseOutOk := gPh.stack.isEmpty && gPh.pending == .none
  -- Discard from hand -> no trigger
  let gDisc0 := addToHand (addToGraveyard ssMain ssSpiritMv1 ⟨0⟩) ssThiefOfHope ⟨0⟩
  let discId := (handCardNamed gDisc0 ⟨0⟩ "Thief of Hope Test").id
  let gDisc1 := (gDisc0.withBatchCore (cause := some (.oneShotEffect none none (some ⟨0⟩))) fun g =>
    (g.move discId (.graveyard ⟨0⟩) none (cause := some (.oneShotEffect none none (some ⟨0⟩)))).1).receivePriority ⟨0⟩
  let discardOk := gDisc1.stack.isEmpty && gDisc1.pending == .none
  -- Mill from library -> no trigger
  let gMill0 := addToLibraryTop (addToGraveyard ssMain ssSpiritMv1 ⟨0⟩) ssThiefOfHope ⟨0⟩
  let gMill1 := (gMill0.withBatchCore (cause := some (.oneShotEffect none none (some ⟨0⟩))) fun g =>
    g.mill ⟨0⟩ 1 (cause := some (.oneShotEffect none none (some ⟨0⟩)))).receivePriority ⟨0⟩
  let millOk := gMill1.stack.isEmpty && gMill1.pending == .none
  -- Countered on stack -> no trigger
  let gCtr0 := addToHand (addToHand (ssEveryColor (ssEveryColor (addToGraveyard ssMain ssSpiritMv1 ⟨0⟩) ⟨0⟩ 4) ⟨1⟩ 4)
    ssThiefOfHope ⟨0⟩) ssCounterspell ⟨1⟩
  let cThief := (handCardNamed gCtr0 ⟨0⟩ "Thief of Hope Test").id
  let cSpell := (handCardNamed gCtr0 ⟨1⟩ "Counterspell Test").id
  let gCtr1 := mustApply (mustApply (mustApply gCtr0 ⟨0⟩ (.cast cThief)) ⟨0⟩ .pay) ⟨0⟩ .pass
  let cThiefStackId := gCtr1.stack[0]!.objectId
  let gCtr2 := mustApply (proposeTargeted gCtr1 ⟨1⟩ cSpell (.card cThiefStackId)) ⟨1⟩ .pay
  let gCtr3 := ssResolveTopToPrompt gCtr2
  let counteredOk := gCtr3.stack.isEmpty && gCtr3.pending == .none
  exileOk && bounceOk && tuckOk && finalityOk && ripOk && phaseOutOk &&
    discardOk && millOk && counteredOk

-- 3b. Noncreature permanent (`"this permanent"`), Token permanent with Soulshift (CR 603.6c / 704.5d),
-- and Stolen permanent controlled by opponent (CR 400.3 / 603.3a / 603.10a / 109.5)!
#guard
  -- (i) Noncreature Artifact with Soulshift 3 dies -> triggers and returns Spirit MV 3!
  let gArt0 := addPermanent (addToGraveyard ssMain ssSpiritMv3 ⟨0⟩) ssNoncreatureArtifact ⟨0⟩ ⟨0⟩
  let artSpId := (namedGraveyardCard gArt0 ⟨0⟩ "Baku Elder Test").id
  let gArtDone := ssKillAndResolve gArt0 (namedPermanent gArt0 "Shrine Lantern Test").id artSpId true
  let noncreatureOk := ssHandHas gArtDone ⟨0⟩ "Baku Elder Test"
  -- (ii) Token permanent with Soulshift 2 dies -> triggers (CR 603.6c / 603.10a), token ceases
  -- to exist in SBA (CR 704.5d), trigger returns Spirit card from graveyard (cannot target token)!
  let gTok0 := addToHand (ssEveryColor (addToGraveyard ssMain ssSpiritMv2 ⟨0⟩) ⟨0⟩ 4) ssTokenMaker ⟨0⟩
  let tokSpId := (namedGraveyardCard gTok0 ⟨0⟩ "Petalmane Baku Test").id
  let gTok1 := Idle.settle (mustApply (mustApply gTok0 ⟨0⟩ (.cast (handCardNamed gTok0 ⟨0⟩ "Kami Summoning Test").id)) ⟨0⟩ .pay) 20
  let ssTokId := (gTok1.battlefield.find? fun o => o.printed.isToken && gTok1.hasSubtype o .spirit).get!.id
  let gTokTrig := ssKillToGraveyard gTok1 ssTokId
  let gTokDone := ssResolveOptional (ssChooseTargetCard gTokTrig tokSpId) true
  let tokenSoulshiftOk :=
    !(ssLegalTargetIds gTokTrig).contains ssTokId &&
    ssHandHas gTokDone ⟨0⟩ "Petalmane Baku Test"
  -- (iii) Stolen permanent (owner P0, controller P1): Self-Shifting Spirit Test (MV 2, Soulshift 3)
  -- dies under P1's control -> goes to P0's graveyard (CR 400.3), P1 controls trigger (CR 603.3a / 603.10a),
  -- targets Spirit in P1's graveyard (NOT P0's graveyard and NOT itself in P0's graveyard!)!
  let gStolen0 := addPermanent (addToGraveyard (addToGraveyard ssMain ssSpiritMv1 ⟨0⟩) ssSpiritMv2 ⟨1⟩)
    ssSelfTargetSpirit ⟨0⟩ ⟨1⟩
  let p0SpId := (namedGraveyardCard gStolen0 ⟨0⟩ "Lantern Kami Test").id
  let p1SpId := (namedGraveyardCard gStolen0 ⟨1⟩ "Petalmane Baku Test").id
  let gStolenTrig := ssKillToGraveyard gStolen0 (namedPermanent gStolen0 "Self-Shifting Spirit Test").id
  let gStolenDone := ssResolveOptional (ssChooseTargetCard gStolenTrig p1SpId) true
  let stolenTargetsCtrlGyOk :=
    !(ssLegalTargetIds gStolenTrig).contains p0SpId &&
    ssGyHas gStolenDone ⟨0⟩ "Self-Shifting Spirit Test" &&
    ssGyHas gStolenDone ⟨0⟩ "Lantern Kami Test" &&
    ssHandHas gStolenDone ⟨1⟩ "Petalmane Baku Test" &&
    !ssHandHas gStolenDone ⟨0⟩ "Lantern Kami Test"
  -- Stolen permanent dies when P1 has NO Spirits in P1's graveyard (even though P0 has Spirits!) -> CR 603.3d removed!
  let gStolenEmpty0 := addPermanent (addToGraveyard ssMain ssSpiritMv1 ⟨0⟩) ssSelfTargetSpirit ⟨0⟩ ⟨1⟩
  let gStolenEmpty1 := ssKillToGraveyard gStolenEmpty0 (namedPermanent gStolenEmpty0 "Self-Shifting Spirit Test").id
  let stolenEmptyCtrlGyOk := gStolenEmpty1.stack.isEmpty && gStolenEmpty1.pending == .none
  noncreatureOk && tokenSoulshiftOk && stolenTargetsCtrlGyOk && stolenEmptyCtrlGyOk

-- 3c. Mid-stack edge cases: target exiled in response (CR 608.2b fizzle without `"you may"` prompt),
-- CR 400.7 target leaves graveyard and returns to graveyard as a new object (still fizzles!),
-- *Stifle* countering Soulshift, and *Grafdigger's Cage* NOT stopping Soulshift!
#guard
  -- (i) Target exiled in response -> trigger fizzles (CR 608.2b) with NO `"you may"` prompt!
  let gEx0 := addToHand (ssEveryColor (addPermanent (addToGraveyard ssMain ssSpiritMv2 ⟨0⟩)
    ssThiefOfHope ⟨0⟩ ⟨0⟩) ⟨1⟩ 4) ssExileGyCard ⟨1⟩
  let exSpId := (namedGraveyardCard gEx0 ⟨0⟩ "Petalmane Baku Test").id
  let purgeId := (handCardNamed gEx0 ⟨1⟩ "Soul Purge Test").id
  let gEx1 := ssChooseTargetCard (ssKillToGraveyard gEx0 (namedPermanent gEx0 "Thief of Hope Test").id) exSpId
  let gEx2 := mustApply gEx1 ⟨0⟩ .pass
  let gEx3 := mustApply (proposeTargeted gEx2 ⟨1⟩ purgeId (.card exSpId)) ⟨1⟩ .pay
  let gExAfterPurge := ssResolveTopToPrompt gEx3 -- Soul Purge resolves, exiling Petalmane Baku
  let gExDone := ssResolveTopToPrompt gExAfterPurge -- Soulshift fizzles with no prompt!
  let exileResponseFizzleOk :=
    gExDone.stack.isEmpty && gExDone.pending == .none &&
    !ssHandHas gExDone ⟨0⟩ "Petalmane Baku Test" &&
    !ssGyHas gExDone ⟨0⟩ "Petalmane Baku Test"
  -- (ii) CR 400.7: target moves from graveyard to hand and back to graveyard in response ->
  -- new object ID -> original Soulshift trigger STILL fizzles (CR 608.2b)!
  let g400_0 := addPermanent (addToGraveyard ssMain ssSpiritMv2 ⟨0⟩) ssThiefOfHope ⟨0⟩ ⟨0⟩
  let sp400Id := (namedGraveyardCard g400_0 ⟨0⟩ "Petalmane Baku Test").id
  let g400_1 := ssChooseTargetCard (ssKillToGraveyard g400_0 (namedPermanent g400_0 "Thief of Hope Test").id) sp400Id
  let (g400_2, handNewId) := g400_1.move sp400Id (.hand ⟨0⟩) none
  let (g400_3, gyNewId) := g400_2.move handNewId (.graveyard ⟨0⟩) none
  let g400_Done := ssResolveTopToPrompt g400_3
  let cr4007FizzleOk :=
    gyNewId != sp400Id &&
    g400_Done.stack.isEmpty && g400_Done.pending == .none &&
    ssGyHas g400_Done ⟨0⟩ "Petalmane Baku Test" &&
    !ssHandHas g400_Done ⟨0⟩ "Petalmane Baku Test"
  -- (iii) Stifle counters Soulshift trigger -> Spirit stays in graveyard!
  let gSt0 := addToHand (ssEveryColor (addPermanent (addToGraveyard ssMain ssSpiritMv2 ⟨0⟩)
    ssThiefOfHope ⟨0⟩ ⟨0⟩) ⟨1⟩ 4) ssStifle ⟨1⟩
  let stSpId := (namedGraveyardCard gSt0 ⟨0⟩ "Petalmane Baku Test").id
  let stifleId := (handCardNamed gSt0 ⟨1⟩ "Stifle Test").id
  let gSt1 := ssChooseTargetCard (ssKillToGraveyard gSt0 (namedPermanent gSt0 "Thief of Hope Test").id) stSpId
  let trigObjId := gSt1.stack[0]!.objectId
  let gSt2 := mustApply gSt1 ⟨0⟩ .pass
  let gSt3 := mustApply (proposeTargeted gSt2 ⟨1⟩ stifleId (.card trigObjId)) ⟨1⟩ .pay
  let gStDone := Idle.settle gSt3 20
  let stifleOk := ssGyHas gStDone ⟨0⟩ "Petalmane Baku Test" && !ssHandHas gStDone ⟨0⟩ "Petalmane Baku Test"
  -- (iv) Non-hand cast lock (Drannith Magistrate) does NOT stop Soulshift (returning to hand is not casting)!
  let gLock0 := addPermanent (addPermanent (addToGraveyard ssMain ssSpiritMv2 ⟨0⟩)
    ssDrannithLock ⟨1⟩ ⟨1⟩) ssThiefOfHope ⟨0⟩ ⟨0⟩
  let lockSpId := (namedGraveyardCard gLock0 ⟨0⟩ "Petalmane Baku Test").id
  let gLockDone := ssKillAndResolve gLock0 (namedPermanent gLock0 "Thief of Hope Test").id lockSpId true
  let lockAllowsOk := ssHandHas gLockDone ⟨0⟩ "Petalmane Baku Test"
  exileResponseFizzleOk && cr4007FizzleOk && stifleOk && lockAllowsOk

/-! ### 4. CR 702.46b: Cumulative Multiple Instances -/

#guard
  -- (i) Printed duplicate `Soulshift 4, soulshift 4` (Forked-Branch Garami):
  -- triggers TWICE; targeting two distinct Spirits returns BOTH to hand!
  let gDup0 := addPermanent (addToGraveyard (addToGraveyard ssMain ssSpiritMv2 ⟨0⟩) ssSpiritMv4 ⟨0⟩)
    ssForkedBranchGarami ⟨0⟩ ⟨0⟩
  let dId2 := (namedGraveyardCard gDup0 ⟨0⟩ "Petalmane Baku Test").id
  let dId4 := (namedGraveyardCard gDup0 ⟨0⟩ "Great Kami Test").id
  let gDup1 := ssKillToGraveyard gDup0 (namedPermanent gDup0 "Forked-Branch Garami Test").id
  -- Order waiting triggers (if prompted) and choose two distinct targets
  let gDup2 :=
    match gDup1.pending with
    | .chooseTriggerToStack _ => applyIdle gDup1
    | _ => gDup1
  let gDup3 := ssChooseTargetCard gDup2 dId2
  let gDup4 :=
    match gDup3.pending with
    | .chooseTriggerToStack _ => applyIdle gDup3
    | _ => gDup3
  let gDup5 := ssChooseTargetCard gDup4 dId4
  let dupTwoOnStack := gDup5.stack.size == 2
  let gDupAfter1 :=
    match (ssResolveTopToPrompt gDup5).pending with
    | .resolutionChoice p _ => mustApply (ssResolveTopToPrompt gDup5) p .accept
    | _ => ssResolveTopToPrompt gDup5
  let gDupDone := ssResolveOptional gDupAfter1 true
  let dupBothReturnedOk :=
    dupTwoOnStack &&
    ssHandHas gDupDone ⟨0⟩ "Petalmane Baku Test" &&
    ssHandHas gDupDone ⟨0⟩ "Great Kami Test"
  -- (ii) Both instances target the SAME Spirit card: first resolves and returns it,
  -- second fizzles (CR 608.2b) without prompting!
  let gSame0 := addPermanent (addToGraveyard ssMain ssSpiritMv4 ⟨0⟩) ssForkedBranchGarami ⟨0⟩ ⟨0⟩
  let sameSpId := (namedGraveyardCard gSame0 ⟨0⟩ "Great Kami Test").id
  let gSame1 := ssKillToGraveyard gSame0 (namedPermanent gSame0 "Forked-Branch Garami Test").id
  let gSame2 :=
    match gSame1.pending with
    | .chooseTriggerToStack _ => applyIdle gSame1
    | _ => gSame1
  let gSame3 := ssChooseTargetCard gSame2 sameSpId
  let gSame4 :=
    match gSame3.pending with
    | .chooseTriggerToStack _ => applyIdle gSame3
    | _ => gSame3
  let gSame5 := ssChooseTargetCard gSame4 sameSpId
  let gSameMid := ssResolveTopToPrompt gSame5
  let gSameAfter1 :=
    match gSameMid.pending with
    | .resolutionChoice p _ => mustApply gSameMid p .accept
    | _ => gSameMid
  let gSameDone := ssResolveTopToPrompt gSameAfter1 -- second trigger fizzles cleanly!
  let sameTargetSecondFizzlesOk :=
    gSame5.stack.size == 2 &&
    gSameDone.stack.isEmpty && gSameDone.pending == .none &&
    ssHandCount gSameDone ⟨0⟩ "Great Kami Test" == 1
  -- (iii) Stifle counters one of the two Soulshift 4 triggers while the other still resolves!
  let gStif0 := addToHand (ssEveryColor gDup5 ⟨1⟩ 4) ssStifle ⟨1⟩
  let stifleCardId := (handCardNamed gStif0 ⟨1⟩ "Stifle Test").id
  let topTrigId := gStif0.stack[1]!.objectId
  let gStif1 := mustApply gStif0 ⟨0⟩ .pass
  let gStif2 := mustApply (proposeTargeted gStif1 ⟨1⟩ stifleCardId (.card topTrigId)) ⟨1⟩ .pay
  let gStifAfterCounter := ssResolveTopToPrompt gStif2 -- Stifle counters top trigger
  let gStifDone := ssResolveOptional gStifAfterCounter true -- bottom trigger still resolves!
  let stifleOneOk :=
    ssHandHas gStifDone ⟨0⟩ "Petalmane Baku Test" &&
    ssGyHas gStifDone ⟨0⟩ "Great Kami Test"
  -- (iv) Mixed `Soulshift 1, soulshift 3` with ONLY an MV-3 Spirit in graveyard:
  -- Soulshift 1 has no legal target (CR 603.3d removed); Soulshift 3 stacks and returns it!
  let gMix0 := addPermanent (addToGraveyard ssMain ssSpiritMv3 ⟨0⟩) ssMixedSoulshift ⟨0⟩ ⟨0⟩
  let mixSpId := (namedGraveyardCard gMix0 ⟨0⟩ "Baku Elder Test").id
  let gMix1 := ssKillToGraveyard gMix0 (namedPermanent gMix0 "Twin-Tier Kami Test").id
  let gMix2 :=
    match gMix1.pending with
    | .chooseTriggerToStack _ => applyIdle gMix1
    | _ => gMix1
  let gMix3 := ssChooseTargetCard gMix2 mixSpId
  let gMixDone := ssResolveOptional gMix3 true
  let mixedPartialLegalOk :=
    gMix3.stack.size == 1 &&
    ssHandHas gMixDone ⟨0⟩ "Baku Elder Test"
  -- (v) Temporary `"Creatures you control gain soulshift 2 until end of turn."` (CR 611.2c locking
  -- + cumulative with printed Soulshift 2 + cleanup expiry CR 514.2)!
  let gTmp0 := addToHand (ssEveryColor (addPermanent (addToGraveyard (addToGraveyard ssMain ssSpiritMv1 ⟨0⟩)
    ssSpiritMv2 ⟨0⟩) ssThiefOfHope ⟨0⟩ ⟨0⟩) ⟨0⟩ 6) ssTempGrant ⟨0⟩
  let tmpSp1 := (namedGraveyardCard gTmp0 ⟨0⟩ "Lantern Kami Test").id
  let tmpSp2 := (namedGraveyardCard gTmp0 ⟨0⟩ "Petalmane Baku Test").id
  let tmpSpellId := (handCardNamed gTmp0 ⟨0⟩ "Spirit Guide Chant Test").id
  let gTmp1 := Idle.settle (mustApply (mustApply gTmp0 ⟨0⟩ (.cast tmpSpellId)) ⟨0⟩ .pay) 20
  -- Creature entering AFTER Spirit Guide Chant resolved does NOT get Soulshift 2 (CR 611.2c)
  let gTmpLate := addPermanent gTmp1 ssVanilla22 ⟨0⟩ ⟨0⟩
  let gLateDead := ssKillToGraveyard gTmpLate (namedPermanent gTmpLate "Vanilla Bear Test").id
  let lockedNoLateGrantOk := gLateDead.stack.isEmpty && gLateDead.pending == .none
  -- Thief of Hope (printed Soulshift 2 + granted Soulshift 2) triggers TWICE!
  let gTmpTrig := ssKillToGraveyard gTmp1 (namedPermanent gTmp1 "Thief of Hope Test").id
  let gTmpT1 :=
    match gTmpTrig.pending with
    | .chooseTriggerToStack _ => applyIdle gTmpTrig
    | _ => gTmpTrig
  let gTmpT2 := ssChooseTargetCard gTmpT1 tmpSp1
  let gTmpT3 :=
    match gTmpT2.pending with
    | .chooseTriggerToStack _ => applyIdle gTmpT2
    | _ => gTmpT2
  let gTmpT4 := ssChooseTargetCard gTmpT3 tmpSp2
  let gTmpMid := ssResolveTopToPrompt gTmpT4
  let gTmpA1 :=
    match gTmpMid.pending with
    | .resolutionChoice p _ => mustApply gTmpMid p .accept
    | _ => gTmpMid
  let gTmpDone := ssResolveOptional gTmpA1 true
  let tempCumulativeOk :=
    gTmpT4.stack.size == 2 &&
    ssHandHas gTmpDone ⟨0⟩ "Lantern Kami Test" &&
    ssHandHas gTmpDone ⟨0⟩ "Petalmane Baku Test"
  -- On next turn after cleanup (CR 514.2), temporary Soulshift grant has expired (only printed 1 trigger)!
  let gExp0 := addToHand (ssEveryColor (addPermanent (addToGraveyard ssMain ssSpiritMv1 ⟨0⟩)
    ssVanilla22 ⟨0⟩ ⟨0⟩) ⟨0⟩ 6) ssTempGrant ⟨0⟩
  let gExp1 := Idle.settle (mustApply (mustApply gExp0 ⟨0⟩ (.cast (handCardNamed gExp0 ⟨0⟩ "Spirit Guide Chant Test").id)) ⟨0⟩ .pay) 20
  let gExpNext := ssNextMainOf gExp1 ⟨1⟩
  let gExpDead := ssKillToGraveyard gExpNext (namedPermanent gExpNext "Vanilla Bear Test").id
  let cleanupExpiryOk := gExpDead.stack.isEmpty && gExpDead.pending == .none
  dupBothReturnedOk && sameTargetSecondFizzlesOk && stifleOneOk && mixedPartialLegalOk &&
    lockedNoLateGrantOk && tempCumulativeOk && cleanupExpiryOk

/-! ### 5. CR 613 Layers 1a, 3, and 6 & Face-Down Morph Masking (CR 708.2a / 708.8 / 708.9) -/

-- 5a. Layer 1a Copies (CR 707.2) & Layer 3 Text-Change Immunity (CR 612.1 / 612.2 / 207.2a / 702.1)
#guard
  -- (i) Clone entering as a copy of Thief of Hope (Soulshift 2) gains Soulshift 2 and triggers on death;
  -- a Layer 6 granted Soulshift 2 on Vanilla Bear is NOT copiable (CR 707.2), so Clone copying it does NOT trigger;
  -- and Vanilla Bear becoming a Layer 1a copy of Self-Shifting Spirit (MV 2, Soulshift 3) triggers Soulshift 3 on death
  -- while reverting to Bear (not Spirit) in the graveyard so it cannot target itself!
  let gCp0 := addPermanent (addToHand (ssEveryColor (addToGraveyard ssMain ssSpiritMv1 ⟨0⟩) ⟨0⟩ 6)
    ssClone ⟨0⟩) ssThiefOfHope ⟨0⟩ ⟨0⟩
  let origId := (namedPermanent gCp0 "Thief of Hope Test").id
  let cpSpId := (namedGraveyardCard gCp0 ⟨0⟩ "Lantern Kami Test").id
  let cloneCardId := (handCardNamed gCp0 ⟨0⟩ "Clone Test").id
  let gCpCast := mustApply (mustApply gCp0 ⟨0⟩ (.cast cloneCardId)) ⟨0⟩ .pay
  let gCpPrompt := mustApply (mustApply gCpCast ⟨0⟩ .pass) ⟨1⟩ .pass
  let gCpEntered : Game :=
    match gCpPrompt.pending with
    | .chooseReplacement p choices =>
      match choices.find? (fun c : ReplacementId => c.kind == .entersAsCopy && c.grantor == some origId) with
      | some cid => Idle.settle (mustApply gCpPrompt p (.chooseReplacement cid)) 20
      | none => Idle.settle gCpPrompt 20
    | _ => Idle.settle gCpPrompt 20
  let clonePerm? := gCpEntered.battlefield.find? fun o => o.id != origId && gCpEntered.name o == "Thief of Hope Test"
  let copyGainsOk :=
    match clonePerm? with
    | some cl =>
      ssHandHas (ssKillAndResolve gCpEntered cl.id cpSpId true) ⟨0⟩ "Lantern Kami Test"
    | none => false
  -- Clone copying Vanilla Bear with a non-copiable Layer 6 Soulshift 2 grant does NOT get Soulshift (CR 707.2)
  let gNc0 := addPermanent (addToHand (ssEveryColor (addToGraveyard ssMain ssSpiritMv1 ⟨0⟩) ⟨0⟩ 6)
    ssClone ⟨0⟩) ssVanilla22 ⟨0⟩ ⟨0⟩
  let ncBearId := (namedPermanent gNc0 "Vanilla Bear Test").id
  let gNc1 := gNc0.createEffect
    (.layered (.objects #[ncBearId]) (.abilities { keywords := #[.counted .soulshift 2] } .none) .untilEndOfTurn)
  let ncClCard := (handCardNamed gNc1 ⟨0⟩ "Clone Test").id
  let gNcPrompt := mustApply (mustApply (mustApply (mustApply gNc1 ⟨0⟩ (.cast ncClCard)) ⟨0⟩ .pay) ⟨0⟩ .pass) ⟨1⟩ .pass
  let gNcEnt : Game :=
    match gNcPrompt.pending with
    | .chooseReplacement p choices =>
      match choices.find? (fun c : ReplacementId => c.kind == .entersAsCopy && c.grantor == some ncBearId) with
      | some cid => Idle.settle (mustApply gNcPrompt p (.chooseReplacement cid)) 20
      | none => Idle.settle gNcPrompt 20
    | _ => Idle.settle gNcPrompt 20
  let ncClone? := gNcEnt.battlefield.find? fun o => o.id != ncBearId && gNcEnt.name o == "Vanilla Bear Test"
  let nonCopiableL6Ok :=
    match ncClone? with
    | some cl => (ssKillToGraveyard gNcEnt cl.id).stack.isEmpty
    | none => false
  -- Layer 1a copy effect on Vanilla Bear copying Self-Shifting Spirit (MV 2, Soulshift 3):
  -- triggers Soulshift 3 on death, reverts to Bear (not Spirit) in graveyard -> cannot target itself, CAN target Lantern Kami!
  let gL1a0 := addPermanent (addToGraveyard ssMain ssSpiritMv1 ⟨0⟩) ssVanilla22 ⟨0⟩ ⟨0⟩
  let l1aBearId := (namedPermanent gL1a0 "Vanilla Bear Test").id
  let l1aSpId := (namedGraveyardCard gL1a0 ⟨0⟩ "Lantern Kami Test").id
  let gL1a1 := gL1a0.createEffect (.layered (.objects #[l1aBearId]) (.copy ssSelfTargetSpirit) .untilEndOfTurn)
  let gL1aTrig := ssKillToGraveyard gL1a1 l1aBearId
  let l1aBearGyId := (namedGraveyardCard gL1aTrig ⟨0⟩ "Vanilla Bear Test").id
  let l1aCopyRevertsInGyOk :=
    !(ssLegalTargetIds gL1aTrig).contains l1aBearGyId &&
    ssHandHas (ssResolveOptional (ssChooseTargetCard gL1aTrig l1aSpId) true) ⟨0⟩ "Lantern Kami Test"
  -- (ii) Thief of Hope copied over as Vanilla Bear loses Soulshift 2 and does NOT trigger!
  let gOver0 := addPermanent (addToGraveyard ssMain ssSpiritMv1 ⟨0⟩) ssThiefOfHope ⟨0⟩ ⟨0⟩
  let overId := (namedPermanent gOver0 "Thief of Hope Test").id
  let gOver1 := gOver0.createEffect (.layered (.objects #[overId]) (.copy ssVanilla22) .untilEndOfTurn)
  let gOverDead := ssKillToGraveyard gOver1 overId
  let copyOverLosesOk := gOverDead.stack.isEmpty && gOverDead.pending == .none
  -- (iii) Layer 3 Text-Change immunity (CR 612.1 / 612.2 / 207.2a / 702.1):
  -- Replacing `Spirit → Goblin` on Thief of Hope changes its battlefield subtype to Goblin,
  -- but does NOT alter `Soulshift 2` — on death it STILL targets Spirit (NOT Goblin)!
  let gTc0 := addPermanent (addToGraveyard (addToGraveyard ssMain ssSpiritMv1 ⟨0⟩) ssNonSpiritGoblinMv1 ⟨0⟩)
    ssThiefOfHope ⟨0⟩ ⟨0⟩
  let tcId := (namedPermanent gTc0 "Thief of Hope Test").id
  let tcSpId := (namedGraveyardCard gTc0 ⟨0⟩ "Lantern Kami Test").id
  let tcGobId := (namedGraveyardCard gTc0 ⟨0⟩ "Tiny Goblin Test").id
  let gTc1 := gTc0.createEffect (.layered (.objects #[tcId]) (.text (.replaceCreatureType .spirit .goblin)) .untilEndOfTurn)
  let tcTypeChangedOnBf :=
    gTc1.hasSubtype (gTc1.object! tcId) .goblin &&
    !gTc1.hasSubtype (gTc1.object! tcId) .spirit
  let gTcTrig := ssKillToGraveyard gTc1 tcId
  let gTcDone := ssResolveOptional (ssChooseTargetCard gTcTrig tcSpId) true
  let textChangeImmuneOk :=
    tcTypeChangedOnBf &&
    !(ssLegalTargetIds gTcTrig).contains tcGobId &&
    ssHandHas gTcDone ⟨0⟩ "Lantern Kami Test" &&
    ssGyHas gTcDone ⟨0⟩ "Tiny Goblin Test"
  copyGainsOk && nonCopiableL6Ok && l1aCopyRevertsInGyOk && copyOverLosesOk && textChangeImmuneOk

-- 5b. Layer 6 Grants: Equipment, Aura, Emblem, `Max speed —` (incl. CR 702.178b non-battlefield guard),
-- `Solved —`, `∞ —`, and `Backup 1`!
#guard
  -- Equipment
  let gEq0 := addPermanent (addPermanent (ssEveryColor (addToGraveyard ssMain ssSpiritMv3 ⟨0⟩) ⟨0⟩ 4)
    ssVanilla22 ⟨0⟩ ⟨0⟩) ssEquipment ⟨0⟩ ⟨0⟩
  let eqBearId := (namedPermanent gEq0 "Vanilla Bear Test").id
  let eqId := (namedPermanent gEq0 "Kami Talisman Test").id
  let eqSpId := (namedGraveyardCard gEq0 ⟨0⟩ "Baku Elder Test").id
  let gEq1 := Idle.settle (mustApply (mustApply (mustApply gEq0 ⟨0⟩ (.activate eqId 0)) ⟨0⟩ (.target (.permanent eqBearId))) ⟨0⟩ .pay) 20
  let equipGrantOk := ssHandHas (ssKillAndResolve gEq1 eqBearId eqSpId true) ⟨0⟩ "Baku Elder Test"
  -- Aura
  let gAu0 := addPermanent (addToGraveyard ssMain ssSpiritMv2 ⟨0⟩) ssVanilla22 ⟨0⟩ ⟨0⟩
  let auBear := namedPermanent gAu0 "Vanilla Bear Test"
  let auSpId := (namedGraveyardCard gAu0 ⟨0⟩ "Petalmane Baku Test").id
  let gAu1 := addAttachedAura gAu0 ssAura auBear ⟨0⟩ ⟨0⟩
  let auraGrantOk := ssHandHas (ssKillAndResolve gAu1 auBear.id auSpId true) ⟨0⟩ "Petalmane Baku Test"
  -- Emblem
  let emblemDef : CardDef := {
    name := "Soulshift Emblem"
    types := #[]
    staticAbilities := ssStaticLord.staticAbilities
  }
  let gEmb0 := (addPermanent (addToGraveyard ssMain ssSpiritMv2 ⟨0⟩) ssVanilla22 ⟨0⟩ ⟨0⟩).createCommandObject ⟨0⟩ emblemDef
  let embBearId := (namedPermanent gEmb0 "Vanilla Bear Test").id
  let embSpId := (namedGraveyardCard gEmb0 ⟨0⟩ "Petalmane Baku Test").id
  let emblemGrantOk := ssHandHas (ssKillAndResolve gEmb0 embBearId embSpId true) ⟨0⟩ "Petalmane Baku Test"
  -- Max speed — (including CR 702.178b non-battlefield guard: hand/graveyard card does NOT gain Soulshift!)
  let gMs0 := addToHand (addToGraveyard (addPermanent (addToGraveyard ssMain ssSpiritMv2 ⟨0⟩)
    ssMaxSpeedCard ⟨0⟩ ⟨0⟩) ssMaxSpeedCard ⟨0⟩) ssMaxSpeedCard ⟨0⟩
  let msId := (namedPermanent gMs0 "Speed Kami Test").id
  let msSpId := (namedGraveyardCard gMs0 ⟨0⟩ "Petalmane Baku Test").id
  let gMs3 := gMs0.record (GameEvent.speedSet gMs0.turnNumber ⟨0⟩ 3 (cause := .gameRule .speedIncrease))
  let gMs4 := gMs0.record (GameEvent.speedSet gMs0.turnNumber ⟨0⟩ 4 (cause := .gameRule .speedIncrease))
  let msHandObj := handCardNamed gMs4 ⟨0⟩ "Speed Kami Test"
  let msGyObj := namedGraveyardCard gMs4 ⟨0⟩ "Speed Kami Test"
  let maxSpeedOk :=
    (ssKillToGraveyard gMs3 msId).stack.isEmpty &&
    ssHandHas (ssKillAndResolve gMs4 msId msSpId true) ⟨0⟩ "Petalmane Baku Test" &&
    !(gMs4.effectiveKeywords msHandObj).contains (.counted .soulshift 2) &&
    !(gMs4.effectiveKeywords msGyObj).contains (.counted .soulshift 2)
  -- Solved —
  let gSol0 := addPermanent (addToGraveyard ssMain ssSpiritMv2 ⟨0⟩) ssSolvedCase ⟨0⟩ ⟨0⟩
  let solId := (namedPermanent gSol0 "Case of the Shifting Kami Test").id
  let solSpId := (namedGraveyardCard gSol0 ⟨0⟩ "Petalmane Baku Test").id
  let gSol1 := gSol0.applyAbilityEffect ⟨0⟩ { body := .permanent (.setDesignation .this .solved true) } #[] (some solId)
  let solvedOk :=
    (ssKillToGraveyard gSol0 solId).stack.isEmpty &&
    ssHandHas (ssKillAndResolve gSol1 solId solSpId true) ⟨0⟩ "Petalmane Baku Test"
  -- ∞ — (Infinity / Harnessed)
  let gInf0 := addPermanent (addToGraveyard ssMain ssSpiritMv2 ⟨0⟩) ssInfinityCard ⟨0⟩ ⟨0⟩
  let infId := (namedPermanent gInf0 "Harnessed Kami Test").id
  let infSpId := (namedGraveyardCard gInf0 ⟨0⟩ "Petalmane Baku Test").id
  let gInf1 := gInf0.applyAbilityEffect ⟨0⟩ { body := .permanent (.setDesignation .this .harnessed true) } #[] (some infId)
  let infinityOk :=
    (ssKillToGraveyard gInf0 infId).stack.isEmpty &&
    ssHandHas (ssKillAndResolve gInf1 infId infSpId true) ⟨0⟩ "Petalmane Baku Test"
  -- Backup 1
  let gBk0 := addPermanent (addToHand (ssEveryColor (addToGraveyard ssMain ssSpiritMv2 ⟨0⟩) ⟨0⟩ 6)
    ssBackupCard ⟨0⟩) ssVanilla22 ⟨0⟩ ⟨0⟩
  let bkBearId := (namedPermanent gBk0 "Vanilla Bear Test").id
  let bkSpId := (namedGraveyardCard gBk0 ⟨0⟩ "Petalmane Baku Test").id
  let bkCardId := (handCardNamed gBk0 ⟨0⟩ "Kami Mentor Test").id
  let gBkCast := mustApply (mustApply gBk0 ⟨0⟩ (.cast bkCardId)) ⟨0⟩ .pay
  let gBkEtb := mustApply (mustApply gBkCast ⟨0⟩ .pass) ⟨1⟩ .pass
  let gBkResolved :=
    match gBkEtb.pending with
    | .chooseTargets p => Idle.settle (mustApply gBkEtb p (.target (.permanent bkBearId))) 20
    | _ => Idle.settle gBkEtb 20
  let backupOk := ssHandHas (ssKillAndResolve gBkResolved bkBearId bkSpId true) ⟨0⟩ "Petalmane Baku Test"
  equipGrantOk && auraGrantOk && emblemGrantOk && maxSpeedOk && solvedOk && infinityOk && backupOk

-- 5c. Layer 6 Removals, Timestamps (CR 613.7a), `cantHaveKeywords` (CR 101.2),
-- Dependencies (CR 613.8), `"with"`/`"without soulshift"` predicates, and Morph (CR 708.2a / 708.8 / 708.9)!
#guard
  let gRem0 := addPermanent (ssEveryColor (addToGraveyard (addToGraveyard ssMain ssSpiritMv1 ⟨0⟩)
    ssSpiritMv2 ⟨0⟩) ⟨0⟩ 6) ssMixedSoulshift ⟨0⟩ ⟨0⟩
  let remId := (namedPermanent gRem0 "Twin-Tier Kami Test").id
  let rId2 := (namedGraveyardCard gRem0 ⟨0⟩ "Petalmane Baku Test").id
  -- `loseAllAbilities` before death suppresses both Soulshift instances!
  let gLoseAll := gRem0.createEffect (.layered (.objects #[remId]) (.abilities {} .all) .untilEndOfTurn)
  let loseAllOk := (ssKillToGraveyard gLoseAll remId).stack.isEmpty
  -- Selective `loseKeywords` removes Soulshift 2 while preserving Soulshift 1 on a `Soulshift 1 + Soulshift 2` creature!
  let ss12 : CardDef := fromOracle ["Dual12 Test", "{3}{W}", "Creature — Spirit", "2/2", "Soulshift 1", "Soulshift 2"]
  let gSel0 := addToHand (addPermanent (ssEveryColor (addToGraveyard ssMain ssSpiritMv2 ⟨0⟩) ⟨0⟩ 6) ss12 ⟨0⟩ ⟨0⟩)
    ssLoseSoulshift2 ⟨0⟩
  let selId := (namedPermanent gSel0 "Dual12 Test").id
  let selSpell := (handCardNamed gSel0 ⟨0⟩ "Sever Soulshift Test").id
  let gSel1 := Idle.settle (mustApply (proposeTargeted gSel0 ⟨0⟩ selSpell (.permanent selId)) ⟨0⟩ .pay) 20
  -- With only MV 2 Spirit in graveyard: Soulshift 2 was removed and Soulshift 1 can't target MV 2 -> no trigger!
  let gSel2Miss := ssKillToGraveyard gSel1 selId
  -- With MV 1 Spirit in graveyard: remaining Soulshift 1 DOES trigger and returns MV 1 Spirit!
  let gSelWith1 := addToGraveyard gSel1 ssSpiritMv1 ⟨0⟩
  let selSp1 := (namedGraveyardCard gSelWith1 ⟨0⟩ "Lantern Kami Test").id
  let selectiveLoseOk :=
    gSel2Miss.stack.isEmpty &&
    ssHandHas (ssKillAndResolve gSelWith1 selId selSp1 true) ⟨0⟩ "Lantern Kami Test"
  -- Timestamp ordering (CR 613.7a): lose-all THEN grant -> triggers; grant THEN lose-all -> does not!
  let gTsA := gLoseAll.createEffect
    (.layered (.objects #[remId]) (.abilities { keywords := #[.counted .soulshift 2] } .none) .untilEndOfTurn)
  let tsLoseThenGrantOk := ssHandHas (ssKillAndResolve gTsA remId rId2 true) ⟨0⟩ "Petalmane Baku Test"
  let gTsB0 := addPermanent (addToGraveyard ssMain ssSpiritMv2 ⟨0⟩) ssVanilla22 ⟨0⟩ ⟨0⟩
  let tsBId := (namedPermanent gTsB0 "Vanilla Bear Test").id
  let gTsB1 := gTsB0.createEffect
    (.layered (.objects #[tsBId]) (.abilities { keywords := #[.counted .soulshift 2] } .none) .untilEndOfTurn)
  let gTsB2 := gTsB1.createEffect (.layered (.objects #[tsBId]) (.abilities {} .all) .untilEndOfTurn)
  let tsGrantThenLoseOk := (ssKillToGraveyard gTsB2 tsBId).stack.isEmpty
  -- CR 101.2 `cantHaveKeywords`: suppresses opponent's Soulshift 1 (printed & later-granted), keeps Soulshift 3!
  let gCh0 := addPermanent (addPermanent (addToGraveyard (addToGraveyard ssMain ssSpiritMv1 ⟨0⟩)
    ssSpiritMv3 ⟨0⟩) ssMixedSoulshift ⟨0⟩ ⟨0⟩) ssCantHaveSoulshift1 ⟨1⟩ ⟨1⟩
  let chId := (namedPermanent gCh0 "Twin-Tier Kami Test").id
  let chSp3 := (namedGraveyardCard gCh0 ⟨0⟩ "Baku Elder Test").id
  let gCh1 := gCh0.createEffect
    (.layered (.objects #[chId]) (.abilities { keywords := #[.counted .soulshift 1] } .none) .untilEndOfTurn)
  let gChTrig := ssKillToGraveyard gCh1 chId
  let gChStacked := ssChooseTargetCard gChTrig chSp3
  let cantHaveOk :=
    gChStacked.stack.size == 1 &&
    ssHandHas (ssResolveOptional gChStacked true) ⟨0⟩ "Baku Elder Test"
  -- CR 613.8 Layer 6 dependency: `"Creatures with soulshift have lifelink."` + `"Creatures you control have soulshift 2."`
  let gDepA := addPermanent (addPermanent (addPermanent ssMain ssPredicateDepLifelink ⟨0⟩ ⟨0⟩)
    ssStaticLord ⟨0⟩ ⟨0⟩) ssVanilla22 ⟨0⟩ ⟨0⟩
  let gDepB := addPermanent (addPermanent (addPermanent ssMain ssStaticLord ⟨0⟩ ⟨0⟩)
    ssPredicateDepLifelink ⟨0⟩ ⟨0⟩) ssVanilla22 ⟨0⟩ ⟨0⟩
  let depOk :=
    gDepA.hasLifelink (namedPermanent gDepA "Vanilla Bear Test") &&
    gDepB.hasLifelink (namedPermanent gDepB "Vanilla Bear Test")
  -- `"with soulshift"` / `"without soulshift"` predicates on battlefield & in graveyard!
  let gPred := addPermanent (addPermanent (addPermanent (addPermanent ssMain ssPredicateBuff ⟨0⟩ ⟨0⟩)
    ssZero ⟨0⟩ ⟨0⟩) ssThiefOfHope ⟨0⟩ ⟨0⟩) ssVanilla22 ⟨0⟩ ⟨0⟩
  let gNoBlk := addPermanent (addPermanent (addPermanent ssMain ssWithoutCantBlock ⟨0⟩ ⟨0⟩)
    ssZero ⟨1⟩ ⟨1⟩) ssVanilla22 ⟨1⟩ ⟨1⟩
  let gGyKw := addToGraveyard ssMain ssThiefOfHope ⟨0⟩
  let gyKwObj := namedGraveyardCard gGyKw ⟨0⟩ "Thief of Hope Test"
  let predOk :=
    gPred.power (namedPermanent gPred "Empty Lantern Kami Test") == 2 &&
    gPred.power (namedPermanent gPred "Thief of Hope Test") == 3 &&
    gPred.power (namedPermanent gPred "Vanilla Bear Test") == 2 &&
    gNoBlk.mayDeclareAsBlocker (namedPermanent gNoBlk "Empty Lantern Kami Test") &&
    !gNoBlk.mayDeclareAsBlocker (namedPermanent gNoBlk "Vanilla Bear Test") &&
    (gGyKw.effectiveKeywords gyKwObj).any (fun k => k.matchesTag (.param (.counted .soulshift)))
  -- Face-down Morph masking (CR 708.2a / 708.8 / 708.9):
  -- (a) Cast face down for {3} -> dying face down does NOT trigger printed Soulshift 2;
  -- (b) Once in graveyard it is face up (CR 708.9) -> another creature's Soulshift 2 CAN target it!
  -- (c) Turned face up before dying -> DOES trigger printed Soulshift 2!
  -- (d) Granted Soulshift 2 in Layer 6 while face down -> DOES trigger when dying face down!
  let gM0 := addToHand (ssEveryColor (addToGraveyard ssMain ssSpiritMv1 ⟨0⟩) ⟨0⟩ 10) ssMorphSpirit ⟨0⟩
  let mCardId := (handCardNamed gM0 ⟨0⟩ "Veiled Kami Test").id
  let mSpId := (namedGraveyardCard gM0 ⟨0⟩ "Lantern Kami Test").id
  let gMFaceDown := Idle.settle (mustApply (mustApply (mustApply gM0 ⟨0⟩ (.cast mCardId)) ⟨0⟩ (.announceAlternativeCast true)) ⟨0⟩ .pay) 20
  let mPermId := (gMFaceDown.battlefield.find? (·.status.faceDown)).get!.id
  let gMDeadFaceDown := ssKillToGraveyard gMFaceDown mPermId
  let morphHiddenOk := gMDeadFaceDown.stack.isEmpty && gMDeadFaceDown.pending == .none
  -- Now Veiled Kami Test (Spirit, MV 2) is face up in graveyard -> Thief of Hope's Soulshift 2 CAN target it!
  let mGyId := (namedGraveyardCard gMDeadFaceDown ⟨0⟩ "Veiled Kami Test").id
  let gMTarget := addPermanent gMDeadFaceDown ssThiefOfHope ⟨0⟩ ⟨0⟩
  let morphGyFaceUpTargetOk :=
    ssHandHas (ssKillAndResolve gMTarget (namedPermanent gMTarget "Thief of Hope Test").id mGyId true) ⟨0⟩ "Veiled Kami Test"
  -- Turned face up before dying -> triggers Soulshift 2!
  let gMTurnedUp := Idle.settle (mustApply (mustApply gMFaceDown ⟨0⟩ (.activate mPermId 0)) ⟨0⟩ .pay) 20
  let morphTurnedUpOk := ssHandHas (ssKillAndResolve gMTurnedUp mPermId mSpId true) ⟨0⟩ "Lantern Kami Test"
  -- Granted Soulshift 2 while face down -> triggers when dying face down!
  let gMGranted := gMFaceDown.createEffect
    (.layered (.objects #[mPermId]) (.abilities { keywords := #[.counted .soulshift 2] } .none) .untilEndOfTurn)
  let morphGrantedOk := ssHandHas (ssKillAndResolve gMGranted mPermId mSpId true) ⟨0⟩ "Lantern Kami Test"
  loseAllOk && selectiveLoseOk && tsLoseThenGrantOk && tsGrantThenLoseOk && cantHaveOk &&
    depOk && predOk && morphHiddenOk && morphGyFaceUpTargetOk && morphTurnedUpOk && morphGrantedOk

/-! ### 6. CR 603.2d Trigger Doubling, 3-Player FFA, Two-Headed Giant & Replay Determinism -/

#guard
  -- (i) Teysa Karlov doubles creature Soulshift 2 (2 triggers -> returns 2 Spirits!),
  -- but does NOT double noncreature Artifact Soulshift 3 (1 trigger)!
  let gTey0 := addPermanent (addPermanent (addToGraveyard (addToGraveyard ssMain ssSpiritMv1 ⟨0⟩)
    ssSpiritMv2 ⟨0⟩) ssTeysa ⟨0⟩ ⟨0⟩) ssThiefOfHope ⟨0⟩ ⟨0⟩
  let tSp1 := (namedGraveyardCard gTey0 ⟨0⟩ "Lantern Kami Test").id
  let tSp2 := (namedGraveyardCard gTey0 ⟨0⟩ "Petalmane Baku Test").id
  let gTeyTrig := ssKillToGraveyard gTey0 (namedPermanent gTey0 "Thief of Hope Test").id
  let gTey1 :=
    match gTeyTrig.pending with
    | .chooseTriggerToStack _ => applyIdle gTeyTrig
    | _ => gTeyTrig
  let gTey2 := ssChooseTargetCard gTey1 tSp1
  let gTey3 :=
    match gTey2.pending with
    | .chooseTriggerToStack _ => applyIdle gTey2
    | _ => gTey2
  let gTey4 := ssChooseTargetCard gTey3 tSp2
  let gTeyMid := ssResolveTopToPrompt gTey4
  let gTeyAfter1 :=
    match gTeyMid.pending with
    | .resolutionChoice p _ => mustApply gTeyMid p .accept
    | _ => gTeyMid
  let gTeyDone := ssResolveOptional gTeyAfter1 true
  let teysaCreatureOk :=
    gTey4.stack.size == 2 &&
    ssHandHas gTeyDone ⟨0⟩ "Lantern Kami Test" &&
    ssHandHas gTeyDone ⟨0⟩ "Petalmane Baku Test"
  let gTeyArt0 := addPermanent (addPermanent (addToGraveyard (addToGraveyard ssMain ssSpiritMv1 ⟨0⟩)
    ssSpiritMv2 ⟨0⟩) ssTeysa ⟨0⟩ ⟨0⟩) ssNoncreatureArtifact ⟨0⟩ ⟨0⟩
  let tArtSp := (namedGraveyardCard gTeyArt0 ⟨0⟩ "Lantern Kami Test").id
  let gTeyArtTrig := ssKillToGraveyard gTeyArt0 (namedPermanent gTeyArt0 "Shrine Lantern Test").id
  let gTeyArtStacked := ssChooseTargetCard gTeyArtTrig tArtSp
  let teysaNoncreatureOk :=
    gTeyArtStacked.stack.size == 1 &&
    ssHandHas (ssResolveOptional gTeyArtStacked true) ⟨0⟩ "Lantern Kami Test"
  -- (ii) Panharmonicon (ETB-only doubler) does NOT double Soulshift!
  let gPan0 := addPermanent (addPermanent (addToGraveyard (addToGraveyard ssMain ssSpiritMv1 ⟨0⟩)
    ssSpiritMv2 ⟨0⟩) ssPanharmonicon ⟨0⟩ ⟨0⟩) ssThiefOfHope ⟨0⟩ ⟨0⟩
  let panSp := (namedGraveyardCard gPan0 ⟨0⟩ "Lantern Kami Test").id
  let gPanStacked := ssChooseTargetCard (ssKillToGraveyard gPan0 (namedPermanent gPan0 "Thief of Hope Test").id) panSp
  let panharmoniconNoDoubleOk := gPanStacked.stack.size == 1
  -- (iii) 3-player FFA: nonactive player P1 returns Spirit from their own graveyard;
  -- if P1 concedes while Soulshift trigger is on stack (CR 800.4a), trigger ceases to exist!
  let g3p0 := skipTo miniThreePlayer .precombatMain 40
  let ap3 := g3p0.activePlayer
  let opp3A := (g3p0.livingOpponents ap3)[0]!.id
  let g3p1 := addPermanent (addToGraveyard (emptyHand g3p0 opp3A) ssSpiritMv2 opp3A) ssThiefOfHope opp3A opp3A
  let ffaSpId := (namedGraveyardCard g3p1 opp3A "Petalmane Baku Test").id
  let ffaThiefId := (namedPermanent g3p1 "Thief of Hope Test").id
  let g3pTrig := ssChooseTargetCard (ssKillToGraveyard g3p1 ffaThiefId) ffaSpId
  let g3pDone := ssResolveOptional g3pTrig true
  let g3pConcede := mustApply g3pTrig opp3A .concede
  let ffaOk :=
    g3pTrig.stack.size == 1 &&
    g3pTrig.stack[0]!.controller == opp3A &&
    ssHandHas g3pDone opp3A "Petalmane Baku Test" &&
    g3pConcede.stack.isEmpty
  -- (iv) Two-Headed Giant (CR 810.5): per-head graveyard isolation!
  -- P0's teammate has a Spirit in teammate's graveyard while P0 has none -> Soulshift has NO legal target (CR 603.3d)!
  -- When P0 has a Spirit in P0's own graveyard, P0 returns ONLY from P0's own graveyard to P0's hand!
  let g2h0 := skipTo miniTwoHeadedGiant .precombatMain 40
  let p0 := g2h0.activePlayer
  let mate := (g2h0.livingPlayers.find? fun pl => pl.id != p0 && g2h0.areTeammates p0 pl.id).get!.id
  let g2hMateOnly := addPermanent (addToGraveyard (emptyHand (emptyHand g2h0 p0) mate) ssSpiritMv1 mate)
    ssThiefOfHope p0 p0
  let g2hMateOnlyDead := ssKillToGraveyard g2hMateOnly (namedPermanent g2hMateOnly "Thief of Hope Test").id
  let g2hOwn := addPermanent (addToGraveyard (addToGraveyard (emptyHand (emptyHand g2h0 p0) mate)
    ssSpiritMv1 mate) ssSpiritMv2 p0) ssThiefOfHope p0 p0
  let p0SpId := (namedGraveyardCard g2hOwn p0 "Petalmane Baku Test").id
  let mateSpId := (namedGraveyardCard g2hOwn mate "Lantern Kami Test").id
  let g2hOwnTrig := ssKillToGraveyard g2hOwn (namedPermanent g2hOwn "Thief of Hope Test").id
  let g2hOwnDone := ssResolveOptional (ssChooseTargetCard g2hOwnTrig p0SpId) true
  let twoHgOk :=
    g2hMateOnlyDead.stack.isEmpty && g2hMateOnlyDead.pending == .none &&
    !(ssLegalTargetIds g2hOwnTrig).contains mateSpId &&
    ssHandHas g2hOwnDone p0 "Petalmane Baku Test" &&
    ssGyHas g2hOwnDone mate "Lantern Kami Test" &&
    !ssHandHas g2hOwnDone mate "Lantern Kami Test"
  -- (v) Deterministic `Game.replayEvents` replay preserves Soulshift return to hand!
  let gRp0 := addPermanent (addToGraveyard ssMain ssSpiritMv2 ⟨0⟩) ssThiefOfHope ⟨0⟩ ⟨0⟩
  let rpSpId := (namedGraveyardCard gRp0 ⟨0⟩ "Petalmane Baku Test").id
  let gRp1 := ssKillAndResolve gRp0 (namedPermanent gRp0 "Thief of Hope Test").id rpSpId true
  let replayed := gRp0.replayEvents (gRp1.events.extract gRp0.events.size gRp1.events.size)
  let replayOk :=
    ssHandHas replayed ⟨0⟩ "Petalmane Baku Test" &&
    !ssGyHas replayed ⟨0⟩ "Petalmane Baku Test" &&
    ssGyHas replayed ⟨0⟩ "Thief of Hope Test"
  teysaCreatureOk && teysaNoncreatureOk && panharmoniconNoDoubleOk && ffaOk && twoHgOk && replayOk

end Mtg.Engine.Tests
