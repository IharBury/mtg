import Mtg.Engine.Catalog
import Mtg.Engine.Game
import Mtg.Engine.Tests.Common

/-!
# Afterlife (CR 702.135)

End-to-end parser, canonical `ToOracle` round-trip, and runtime gameplay tests
covering every subrule of CR 702.135 (`702.135a–b`):
- Parser, AST, `CountedKeyword.afterlife`, `KeywordAbility.expand`, `isCumulative`,
  `HasTextChange` identity, negative bare/invalid parse guards, and `renderFullOracle`
  structural `BEq CardDef` round-trips across standalone, inline, duplicate, static/temporary
  grant, Equipment/Aura, token, mechanic-label (`Max speed —`, `Solved —`, `∞ —`), Backup,
  keyword-predicate, `loseKeywords`, and `cantHaveKeywords` Oracle forms
- CR 702.135a core death-trigger semantics across destroy, lethal damage, 0-toughness SBA,
  and sacrifice; exact Spirit token characteristics (`1/1`, white and black multicolored,
  Creature — Spirit, Flying, mana value 0, untapped, summoning sick); and `Afterlife 0`
  (still triggers onto the stack, creates 0 tokens, fires no token-entry triggers or
  token-creation replacements)
- Noncreature permanents with Afterlife, token permanents with Afterlife (CR 704.5d / 603.6c),
  stolen permanents controlled by an opponent (CR 400.3 / 603.3a / 603.10a — controller at
  death creates the tokens, not owner), non-graveyard leaves (exile/bounce/tuck), graveyard
  replacements (finality counter / Rest in Peace), non-battlefield graveyard moves (discard /
  mill / countered spell), phasing out (CR 702.26d), face-down permanents (CR 708.2a), and
  multiplayer departure (CR 800.4a/d)
- CR 702.135b cumulative multiple instances (printed duplicate `Afterlife 1` + `Afterlife 1`,
  mixed `Afterlife 1` + `Afterlife 2`, printed + static/temporary grants, double-cast
  *Afterlife Insurance* with CR 611.2c locking and cleanup expiry, Stifle countering one
  instance while the other resolves, and batch token-entry watcher count: once for
  `Afterlife 2` vs. twice for `Afterlife 1` + `Afterlife 1`)
- Layer 1a copies, Layer 3 text-change immunity (CR 612.2), Layer 6 grants (Equipment, Aura,
  Emblem, `Max speed —`, `Solved —`, `∞ —`, Backup), Layer 6 removals (`loseAllAbilities`,
  selective `loseKeywords`), CR 613.7a timestamp ordering, CR 101.2 `cantHaveKeywords`,
  and CR 613.8 Layer 6 dependencies (`"Creatures with afterlife have lifelink"`)
- CR 603.2d death-trigger doubling (*Teysa Karlov* doubles creature Afterlife, does not
  double noncreature artifact Afterlife), CR 616.1 token-creation replacements (doubler and
  interactive non-commuting `Pending.chooseReplacement`), and `Game.replayEvents` determinism
-/

namespace Mtg.Engine.Tests

open Mtg.Engine
open Mtg.Engine.Catalog

private def afMain : Game :=
  emptyHand (emptyHand (skipTo started .precombatMain 40) ⟨0⟩) ⟨1⟩

private def afEveryColor (g : Game) (p : PlayerId) (n : Nat) : Game :=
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

private def afNextMainOf (g : Game) (p : PlayerId) : Game :=
  let rec go (g : Game) (left : Bool) : Nat → Game
    | 0 => panic! "afNextMainOf fuel exhausted"
    | n + 1 =>
      if left && g.step == .precombatMain && g.activePlayer == p &&
          g.stack.isEmpty && g.pending == .none then g
      else
        let left' := left || g.step != .precombatMain || g.activePlayer != p
        go (applyIdle g) left' n
  go g false 240

private def afRoundtripOk (c : CardDef) : Bool :=
  c.modellingError?.isNone &&
    match parseOracleCard c.renderFullOracle with
    | .ok c2 => c2 == c
    | .error _ => false

/-- All live Spirit creature tokens on the battlefield controlled by `p`. -/
private def spiritTokensOf (g : Game) (p : PlayerId) : Array GameObject :=
  g.battlefield.filter fun o =>
    o.printed.isToken && g.controlledBy o p && g.hasSubtype o .spirit

/-- All live Food tokens on the battlefield controlled by `p`. -/
private def foodTokensOf (g : Game) (p : PlayerId) : Array GameObject :=
  g.battlefield.filter fun o =>
    o.printed.isToken && g.controlledBy o p && g.hasSubtype o .food

/-- Drain any `Pending.chooseTriggerToStack` choices (CR 603.3b) so all waiting triggers
are placed onto the stack without resolving them. -/
private def stackWaitingTriggers (g : Game) : Game :=
  let rec go (g : Game) : Nat → Game
    | 0 => g
    | n + 1 =>
      match g.pending with
      | .chooseTriggerToStack _ => go (applyIdle g) n
      | _ => g
  go g 16

/-- Put `oid` into its owner's graveyard from the battlefield inside a closed batch,
running SBAs and putting triggers on the stack without resolving them. -/
private def killToGraveyard (g : Game) (oid : ObjectId) : Game :=
  let g1 := g.withBatchCore (cause := some (.oneShotEffect none none (some ⟨0⟩))) fun g =>
    g.destroyPermanent (g.object! oid) (cause := some (.oneShotEffect none none (some ⟨0⟩)))
  g1.receivePriority g1.activePlayer

/-- Sacrifice `oid` inside a closed batch and put triggers on the stack without resolving. -/
private def sacPermanent (g : Game) (oid : ObjectId) (actor : PlayerId := ⟨0⟩) : Game :=
  let g1 := g.applyAbilityEffect actor { body := Instruction.sacrifice .this } #[] (some oid)
  g1.receivePriority g1.activePlayer

/-! ### 1. Parser, Structural AST & Canonical `ToOracle` Round-Trip (CR 702.135a–b) -/

private def afOligarch : CardDef :=
  fromOracle [
    "Imperious Oligarch Test", "{W}{B}", "Creature — Human Cleric", "2/1",
    "Vigilance",
    "Afterlife 1 (When this creature dies, create a 1/1 white and black Spirit creature token with flying.)"
  ]

private def afMinistrant : CardDef :=
  fromOracle [
    "Ministrant of Obligation Test", "{2}{W}", "Creature — Human Cleric", "2/1",
    "Afterlife 2 (When this creature dies, create two 1/1 white and black Spirit creature tokens with flying.)"
  ]

private def afSeraph : CardDef :=
  fromOracle [
    "Seraph of the Scales Test", "{2}{W}{B}", "Creature — Angel", "4/3",
    "Flying",
    "Afterlife 2",
    "{W}: Seraph of the Scales Test gains vigilance until end of turn.",
    "{B}: Seraph of the Scales Test gains deathtouch until end of turn."
  ]

private def afEnforcer : CardDef :=
  fromOracle [
    "Orzhov Enforcer Test", "{1}{B}", "Creature — Human Rogue", "1/2",
    "Deathtouch",
    "Afterlife 1"
  ]

private def afZero : CardDef :=
  fromOracle [
    "Hollow Spirit Test", "{1}{W}", "Creature — Human", "1/1",
    "Afterlife 0"
  ]

private def afInline : CardDef :=
  fromOracle [
    "Inline Afterlife Test", "{2}{W}{B}", "Creature — Angel", "2/2",
    "Flying, afterlife 2"
  ]

private def afDoubleSame : CardDef :=
  fromOracle [
    "Double Afterlife One Test", "{2}{W}{B}", "Creature — Cleric", "2/2",
    "Afterlife 1",
    "Afterlife 1"
  ]

private def afDoubleMixed : CardDef :=
  fromOracle [
    "Mixed Afterlife Test", "{3}{W}{B}", "Creature — Cleric", "2/2",
    "Afterlife 1",
    "Afterlife 2"
  ]

private def afNoncreatureArtifact : CardDef :=
  fromOracle [
    "Orzhov Relic Test", "{2}", "Artifact",
    "Afterlife 2"
  ]

private def afInsurance : CardDef :=
  fromOracle [
    "Afterlife Insurance Test", "{1}{W/B}", "Instant",
    "Creatures you control gain afterlife 1 until end of turn. (When a creature with afterlife 1 dies, create a 1/1 white and black Spirit creature token with flying.)",
    "Draw a card."
  ]

private def afStaticLord : CardDef :=
  fromOracle [
    "Syndicate Basilica Test", "{2}{W}{B}", "Enchantment",
    "Creatures you control have afterlife 1."
  ]

private def afEquipment : CardDef :=
  fromOracle [
    "Orzhov Signet Blade Test", "{2}", "Artifact — Equipment",
    "Equipped creature has afterlife 1.",
    "Equip {1}"
  ]

private def afAura : CardDef :=
  fromOracle [
    "Spirit Mantle Test", "{1}{W}", "Enchantment — Aura",
    "Enchant creature",
    "Enchanted creature has afterlife 2."
  ]

private def afTokenMaker : CardDef :=
  fromOracle [
    "Grave Herald Test", "{2}{B}", "Sorcery",
    "Create a 2/2 black Zombie creature token with afterlife 1."
  ]

private def afMaxSpeedCard : CardDef :=
  fromOracle [
    "Speed Ghost Test", "{2}{W}", "Creature — Pilot", "2/2",
    "Max speed — Afterlife 2"
  ]

private def afSolvedCase : CardDef :=
  fromOracle [
    "Case of the Ghostly Debt Test", "{1}{W}", "Enchantment — Case",
    "To solve — You control two or more creatures.",
    "Solved — Afterlife 1"
  ]

private def afInfinityCard : CardDef :=
  fromOracle [
    "Harnessed Spirit Test", "{2}{W}", "Artifact Creature — Construct", "2/2",
    "{1}: Harness Harnessed Spirit Test.",
    "∞ — Afterlife 2"
  ]

private def afBackupCard : CardDef :=
  fromOracle [
    "Orzhov Mentor Test", "{3}{W}", "Creature — Human Cleric", "2/2",
    "Backup 1",
    "Afterlife 2"
  ]

private def afPredicateBuff : CardDef :=
  fromOracle [
    "Afterlife Banner Test", "{2}{W}", "Enchantment",
    "Creatures with afterlife get +1/+1."
  ]

private def afPredicateDepLifelink : CardDef :=
  fromOracle [
    "Afterlife Chapel Test", "{2}{W}", "Enchantment",
    "Creatures with afterlife have lifelink."
  ]

private def afWithoutCantBlock : CardDef :=
  fromOracle [
    "Ghostly Barrier Test", "{2}{B}", "Enchantment",
    "Creatures without afterlife can't block."
  ]

private def afLoseAfterlife2 : CardDef :=
  fromOracle [
    "Nullify Afterlife Test", "{B}", "Instant",
    "Target creature loses afterlife 2 until end of turn."
  ]

private def afCantHaveAfterlife1 : CardDef :=
  fromOracle [
    "Debt Collector Ward Test", "{2}{W}", "Enchantment",
    "Creatures your opponents control can't have afterlife 1."
  ]

private def afTokenBatchWatcher : CardDef :=
  fromOracle [
    "Batch Token Watcher Test", "{2}{W}", "Enchantment",
    "Whenever one or more tokens you control enter, draw a card."
  ]

private def afAnyTokenWatcher : CardDef :=
  fromOracle [
    "Any Token Watcher Test", "{2}{W}", "Enchantment",
    "Whenever a token you control enters, you gain 1 life."
  ]

private def afTeysa : CardDef :=
  fromOracle [
    "Teysa Test", "{2}{W}{B}", "Legendary Creature — Human Advisor", "2/4",
    "If a creature dying causes a triggered ability of a permanent you control to trigger, that ability triggers an additional time."
  ]

private def afRestInPeace : CardDef :=
  fromOracle [
    "Rest in Peace Test", "{1}{W}", "Enchantment",
    "If a card or token would be put into a graveyard from anywhere, exile it instead."
  ]

private def afTokenDoubler : CardDef :=
  fromOracle [
    "Anointed Procession Test", "{3}{W}", "Enchantment",
    "If one or more tokens would be created under your control, twice that many of those tokens are created instead."
  ]

private def afExtraFoodRepl : CardDef :=
  fromOracle [
    "Extra Food Token Test", "{2}{G}", "Enchantment",
    "If you would create one or more tokens, instead create those tokens plus an additional Food token."
  ]

private def afAllToTreasureRepl : CardDef :=
  fromOracle [
    "Gilded Mirror Test", "{3}{R}", "Enchantment",
    "If one or more tokens would be created under your control, that many Treasure tokens are created instead."
  ]

private def afStifle : CardDef :=
  fromOracle [
    "Stifle Test", "{U}", "Instant",
    "Counter target triggered ability."
  ]

private def afCounterspell : CardDef :=
  fromOracle [
    "Counterspell Test", "{U}{U}", "Instant",
    "Counter target spell."
  ]

private def afMurder : CardDef :=
  fromOracle [
    "Murder Test", "{1}{B}{B}", "Instant",
    "Destroy target creature."
  ]

private def afShrink : CardDef :=
  fromOracle [
    "Shrink Test", "{B}", "Instant",
    "Target creature gets -2/-2 until end of turn."
  ]

private def afPing : CardDef :=
  fromOracle [
    "Ping Test", "{R}", "Instant",
    "Ping Test deals 1 damage to target creature."
  ]

private def afVanilla22 : CardDef :=
  fromOracle ["Vanilla Bear Test", "{1}{G}", "Creature — Bear", "2/2"]

private def afFlyer11 : CardDef :=
  fromOracle ["Wind Drake Test", "{1}{U}", "Creature — Bird", "1/1", "Flying"]

private def afClone : CardDef :=
  fromOracle [
    "Clone Test", "{3}{U}", "Creature — Shapeshifter", "0/0",
    "You may have Clone Test enter as a copy of any creature on the battlefield."
  ]

#guard
  -- All card forms parse with no modelling errors and round-trip structurally via `renderFullOracle`.
  afRoundtripOk afOligarch &&
  afRoundtripOk afMinistrant &&
  afRoundtripOk afSeraph &&
  afRoundtripOk afEnforcer &&
  afRoundtripOk afZero &&
  afRoundtripOk afInline &&
  afRoundtripOk afDoubleSame &&
  afRoundtripOk afDoubleMixed &&
  afRoundtripOk afNoncreatureArtifact &&
  afRoundtripOk afInsurance &&
  afRoundtripOk afStaticLord &&
  afRoundtripOk afEquipment &&
  afRoundtripOk afAura &&
  afRoundtripOk afTokenMaker &&
  afRoundtripOk afMaxSpeedCard &&
  afRoundtripOk afSolvedCase &&
  afRoundtripOk afInfinityCard &&
  afRoundtripOk afBackupCard &&
  afRoundtripOk afPredicateBuff &&
  afRoundtripOk afPredicateDepLifelink &&
  afRoundtripOk afWithoutCantBlock &&
  afRoundtripOk afLoseAfterlife2 &&
  afRoundtripOk afCantHaveAfterlife1 &&
  -- Structural AST, cumulative flag, tag matching, expansion, and TextChange identity
  afOligarch.keywords == #[Keyword.vigilance, .counted .afterlife 1] &&
  afDoubleSame.keywords == #[.counted .afterlife 1, .counted .afterlife 1] &&
  afDoubleMixed.keywords == #[.counted .afterlife 1, .counted .afterlife 2] &&
  (KeywordAbility.counted .afterlife 1).isCumulative &&
  (KeywordAbility.counted .afterlife 0).matchesTag (.param (.counted .afterlife)) &&
  (KeywordAbility.counted .afterlife 2).matchesTag (.param (.counted .afterlife)) &&
  KeywordTag.ofOracle? "afterlife" == some (.param (.counted .afterlife)) &&
  (KeywordTag.param (.counted .afterlife)).oracleName == "afterlife" &&
  -- Negative parser checks: bare "Afterlife" or non-digit arguments must NOT parse as Afterlife.
  Parser.parseKeywordAbility "Afterlife" == none &&
  Parser.parseKeywordAbility "Afterlife -1" == none &&
  Parser.parseKeywordAbility "Afterlife foo" == none &&
  Parser.parseKeywordAbility "Afterlife a" == none &&
  Parser.parseKeywordAbility "Afterlife two" == none &&
  -- Exact CR 702.135a expansion
  (let exp := KeywordAbility.expand (.counted .afterlife 2)
   exp.triggeredAbilities.size == 1 &&
   match exp.triggeredAbilities[0]? with
   | some ab =>
     ab.word == .when &&
     ab.pattern == .zoneChange (.sameAs .this) .battlefield .graveyard &&
     ab.pattern.usesLookBack &&
     ab.interveningIf?.isNone &&
     ab.effect.body == .create (.tokens .you (.const 2) TokenSpec.afterlifeSpirit)
   | none => false) &&
  -- Layer 3 HasTextChange identity on `.counted .afterlife N` (CR 612.2)
  HasTextChange.applyTextChanges
    #[.replaceColorWord .white .blue, .replaceCreatureType .spirit .goblin]
    (KeywordAbility.counted .afterlife 2) == .counted .afterlife 2 &&
  -- Canonical rendered Oracle lines for Afterlife forms
  afOligarch.renderFullOracle.contains "Afterlife 1" &&
  (afDoubleSame.renderFullOracle.splitOn "Afterlife 1").length == 3 &&
  afInsurance.renderFullOracle.contains "Creatures you control gain afterlife 1 until end of turn." &&
  afPredicateBuff.renderFullOracle.contains "Creatures with afterlife get +1/+1." &&
  afLoseAfterlife2.renderFullOracle.contains "Target creature loses afterlife 2 until end of turn." &&
  afCantHaveAfterlife1.renderFullOracle.contains "Creatures your opponents control can't have afterlife 1."

/-! ### 2. CR 702.135a: Core Death Paths, Exact Spirit Token Characteristics & `Afterlife 0` -/

#guard
  -- (a) Destroy spell kills Afterlife 2 creature -> creates two 1/1 W/B Spirit tokens with flying
  let g0 := addPermanent (afEveryColor afMain ⟨0⟩ 6) afMinistrant ⟨0⟩ ⟨0⟩
  let g0 := addToHand g0 afMurder ⟨0⟩
  let minId := (namedPermanent g0 "Ministrant of Obligation Test").id
  let murId := (handCardNamed g0 ⟨0⟩ "Murder Test").id
  let gCast := mustApply (proposeTargeted g0 ⟨0⟩ murId (.permanent minId)) ⟨0⟩ .pay
  let gAfterMurder := mustApply (mustApply gCast ⟨0⟩ .pass) ⟨1⟩ .pass
  let triggerOnStack := gAfterMurder.stack.size == 1 && (spiritTokensOf gAfterMurder ⟨0⟩).isEmpty
  let gDone := Idle.settle gAfterMurder 20
  let spirits := spiritTokensOf gDone ⟨0⟩
  let tokenPropsOk :=
    spirits.size == 2 &&
    spirits.all fun s =>
      s.printed.isToken &&
      s.name == "Spirit" &&
      gDone.nameWithToken s == "Spirit (token)" &&
      gDone.power s == 1 &&
      gDone.toughness s == 1 &&
      gDone.colors s == { white := true, black := true } &&
      (gDone.colors s).isMulticolored &&
      (gDone.colors s).count == 2 &&
      gDone.types s == #[.creature] &&
      gDone.subtypes s == #[.spirit] &&
      gDone.supertypes s == #[] &&
      gDone.hasFlying s &&
      gDone.objectManaValue s == 0 &&
      !s.status.tapped &&
      s.status.summoningSick
  -- Verify created Spirit token actually behaves as a flyer in combat blocking (CR 702.9).
  let gBlk0 := addPermanent (addPermanent gDone afFlyer11 ⟨1⟩ ⟨1⟩) afVanilla22 ⟨1⟩ ⟨1⟩
  let sp0Id := (spiritTokensOf gBlk0 ⟨0⟩)[0]!.id
  let oppFlyerId := (namedPermanent gBlk0 "Wind Drake Test").id
  let oppGroundId := (namedPermanent gBlk0 "Vanilla Bear Test").id
  let gBlkSpAtk := gBlk0.markAttacking sp0Id (some (.player ⟨1⟩))
  let gBlkOppAtk := gBlk0.markAttacking oppFlyerId (some (.player ⟨0⟩))
  let flyingRulesOk :=
    gBlkOppAtk.canBlock (gBlkOppAtk.object! sp0Id) (gBlkOppAtk.object! oppFlyerId) &&
    !gBlkSpAtk.canBlock (gBlkSpAtk.object! oppGroundId) (gBlkSpAtk.object! sp0Id) &&
    gBlkSpAtk.canBlock (gBlkSpAtk.object! oppFlyerId) (gBlkSpAtk.object! sp0Id)
  -- (b) 0-toughness SBA kills Afterlife 1 creature -> creates 1 Spirit token
  let gSba0 := addPermanent (afEveryColor afMain ⟨0⟩ 4) afEnforcer ⟨0⟩ ⟨0⟩
  let gSba0 := addToHand gSba0 afShrink ⟨0⟩
  let enfId := (namedPermanent gSba0 "Orzhov Enforcer Test").id
  let shrId := (handCardNamed gSba0 ⟨0⟩ "Shrink Test").id
  let gSbaDone := Idle.settle (mustApply (proposeTargeted gSba0 ⟨0⟩ shrId (.permanent enfId)) ⟨0⟩ .pay) 20
  let sbaDeathOk := (spiritTokensOf gSbaDone ⟨0⟩).size == 1
  -- (c) Lethal damage kills Afterlife 1 creature -> creates 1 Spirit token
  let gDmg0 := addPermanent (afEveryColor afMain ⟨0⟩ 4) afOligarch ⟨0⟩ ⟨0⟩
  let gDmg0 := addToHand gDmg0 afPing ⟨0⟩
  let oliId := (namedPermanent gDmg0 "Imperious Oligarch Test").id
  let pingId := (handCardNamed gDmg0 ⟨0⟩ "Ping Test").id
  let gDmg1 := Idle.settle (mustApply (proposeTargeted gDmg0 ⟨0⟩ pingId (.permanent oliId)) ⟨0⟩ .pay) 20
  let dmgDeathOk := (spiritTokensOf gDmg1 ⟨0⟩).size == 1
  -- (d) Sacrifice kills Afterlife 1 creature -> creates 1 Spirit token
  let gSac0 := addPermanent afMain afOligarch ⟨0⟩ ⟨0⟩
  let sacId := (namedPermanent gSac0 "Imperious Oligarch Test").id
  let gSacDone := Idle.settle (sacPermanent gSac0 sacId ⟨0⟩) 20
  let sacDeathOk := (spiritTokensOf gSacDone ⟨0⟩).size == 1
  -- (e) Afterlife 0: DOES trigger onto the stack, resolves cleanly creating 0 tokens,
  -- and does NOT trigger token-entry watchers or fire token-creation replacements!
  let gZ0 := addPermanent (addPermanent (addPermanent afMain afZero ⟨0⟩ ⟨0⟩) afAnyTokenWatcher ⟨0⟩ ⟨0⟩)
    afExtraFoodRepl ⟨0⟩ ⟨0⟩
  let zId := (namedPermanent gZ0 "Hollow Spirit Test").id
  let zLife0 := (gZ0.player ⟨0⟩).life
  let gZTrig := killToGraveyard gZ0 zId
  let zeroTriggered := gZTrig.stack.size == 1
  let gZDone := Idle.settle gZTrig 20
  let zeroResolvedOk :=
    (spiritTokensOf gZDone ⟨0⟩).isEmpty &&
    (foodTokensOf gZDone ⟨0⟩).isEmpty &&
    (gZDone.player ⟨0⟩).life == zLife0
  triggerOnStack && tokenPropsOk && flyingRulesOk && sbaDeathOk && dmgDeathOk &&
    sacDeathOk && zeroTriggered && zeroResolvedOk

/-! ### 3. CR 702.135a: Noncreature Permanents, Tokens, Control Theft, Non-Graveyard Moves,
Face-Down, Phasing & Multiplayer Departure -/

#guard
  -- (a) Noncreature artifact permanent with Afterlife 2 put into graveyard -> DOES trigger!
  let gNc0 := addPermanent afMain afNoncreatureArtifact ⟨0⟩ ⟨0⟩
  let ncId := (namedPermanent gNc0 "Orzhov Relic Test").id
  let gNcDone := Idle.settle (killToGraveyard gNc0 ncId) 20
  let noncreatureOk := (spiritTokensOf gNcDone ⟨0⟩).size == 2
  -- (b) Token creature with Afterlife 1 dies -> DOES trigger (CR 704.5d / 603.6c)!
  let gTok0 := addToHand (afEveryColor afMain ⟨0⟩ 6) afTokenMaker ⟨0⟩
  let tmId := (handCardNamed gTok0 ⟨0⟩ "Grave Herald Test").id
  let gTok1 := Idle.settle (mustApply (mustApply gTok0 ⟨0⟩ (.cast tmId)) ⟨0⟩ .pay) 20
  let zombId := (namedPermanent gTok1 "Zombie").id
  let gTokDone := Idle.settle (killToGraveyard gTok1 zombId) 20
  let tokenDiesOk := (spiritTokensOf gTokDone ⟨0⟩).size == 1
  -- (c) Stolen permanent (owner P0, controlled by P1) dies -> goes to P0's graveyard (CR 400.3),
  -- but P1 controlled it on the battlefield, so P1 (NOT P0!) creates the 2 Spirit tokens!
  let gSt0 := addPermanent afMain afMinistrant ⟨0⟩ ⟨0⟩
  let stId := (namedPermanent gSt0 "Ministrant of Obligation Test").id
  let gSt1 := gSt0.createEffect (.layered (.objects #[stId]) (.control ⟨1⟩) .untilEndOfTurn)
  let gStDone := Idle.settle (killToGraveyard gSt1 stId) 20
  let stolenOk :=
    gStDone.objects.any (fun o => o.zone == .graveyard ⟨0⟩ && o.name == "Ministrant of Obligation Test") &&
    (spiritTokensOf gStDone ⟨1⟩).size == 2 &&
    (spiritTokensOf gStDone ⟨0⟩).isEmpty
  -- (d) Non-graveyard leaves: exile, bounce to hand, tuck to library -> do NOT trigger!
  let gEx0 := addPermanent afMain afMinistrant ⟨0⟩ ⟨0⟩
  let exId := (namedPermanent gEx0 "Ministrant of Obligation Test").id
  let gEx := Idle.settle (gEx0.withBatchCore (f := fun g => (g.move exId .exile none).1)) 20
  let gBnc := Idle.settle (gEx0.withBatchCore (f := fun g => (g.move exId (.hand ⟨0⟩) none).1)) 20
  let gTuck := Idle.settle (gEx0.withBatchCore (f := fun g => (g.move exId (.library ⟨0⟩) none).1)) 20
  let nonGyLeavesOk :=
    (spiritTokensOf gEx ⟨0⟩).isEmpty &&
    (spiritTokensOf gBnc ⟨0⟩).isEmpty &&
    (spiritTokensOf gTuck ⟨0⟩).isEmpty
  -- (e) Graveyard replacement (Rest in Peace / finality counter) -> exiled instead -> does NOT trigger!
  let gRip0 := addPermanent (addPermanent afMain afMinistrant ⟨0⟩ ⟨0⟩) afRestInPeace ⟨1⟩ ⟨1⟩
  let ripMinId := (namedPermanent gRip0 "Ministrant of Obligation Test").id
  let gRipDone := Idle.settle (killToGraveyard gRip0 ripMinId) 20
  let ripNoTrigger :=
    (spiritTokensOf gRipDone ⟨0⟩).isEmpty &&
    (gRipDone.zoneObjects .exile).any (·.name == "Ministrant of Obligation Test")
  let gFin0 := addPermanent afMain afMinistrant ⟨0⟩ ⟨0⟩
  let finId := (namedPermanent gFin0 "Ministrant of Obligation Test").id
  let gFin1 := gFin0.recordPutCounters finId .finality 1 (byPlayer := some ⟨0⟩)
  let gFinDone := Idle.settle (killToGraveyard gFin1 finId) 20
  let finalityNoTrigger :=
    (spiritTokensOf gFinDone ⟨0⟩).isEmpty &&
    (gFinDone.zoneObjects .exile).any (·.name == "Ministrant of Obligation Test")
  -- (f) Non-battlefield graveyard moves: discard from hand, mill from library, countered spell -> no trigger!
  let gDisc0 := addToHand afMain afMinistrant ⟨0⟩
  let discId := (handCardNamed gDisc0 ⟨0⟩ "Ministrant of Obligation Test").id
  let gDiscDone := Idle.settle
    (gDisc0.applyAbilityEffect ⟨0⟩ { body := .moveZone (.inZones .yourHand (.sameAs .this)) .graveyard .discard } #[] (some discId)) 20
  let gMill0 := addToLibraryTop afMain afMinistrant ⟨0⟩
  let gMillDone := Idle.settle (gMill0.withBatchCore (f := fun g => g.mill ⟨0⟩ 1)) 20
  let gCtr0 := addToHand (addToHand (afEveryColor (afEveryColor afMain ⟨0⟩ 6) ⟨1⟩ 6) afMinistrant ⟨0⟩)
    afCounterspell ⟨1⟩
  let minCardId := (handCardNamed gCtr0 ⟨0⟩ "Ministrant of Obligation Test").id
  let ctrCardId := (handCardNamed gCtr0 ⟨1⟩ "Counterspell Test").id
  let gOnStack := mustApply (mustApply (mustApply gCtr0 ⟨0⟩ (.cast minCardId)) ⟨0⟩ .pay) ⟨0⟩ .pass
  let minStackId := gOnStack.stack.back!.objectId
  let gCtrDone := Idle.settle (mustApply (proposeTargeted gOnStack ⟨1⟩ ctrCardId (.card minStackId)) ⟨1⟩ .pay) 20
  let nonBfGyOk :=
    (spiritTokensOf gDiscDone ⟨0⟩).isEmpty &&
    (spiritTokensOf gMillDone ⟨0⟩).isEmpty &&
    (spiritTokensOf gCtrDone ⟨0⟩).isEmpty
  -- (g) Phasing out (CR 702.26d) -> does NOT trigger!
  let gPh0 := addPermanent afMain afMinistrant ⟨0⟩ ⟨0⟩
  let phId := (namedPermanent gPh0 "Ministrant of Obligation Test").id
  let gPh1 := Idle.settle (gPh0.phaseOut (gPh0.object! phId)) 20
  let phasingNoTrigger := (gPh1.object! phId).status.phasedOut && (spiritTokensOf gPh1 ⟨0⟩).isEmpty
  -- (h) Face-down permanent (CR 708.2a): printed Afterlife suppressed; granted Afterlife still triggers;
  -- turning face up before dying restores printed Afterlife!
  let (gFd0, fdObj) := afMain.allocObject afMinistrant ⟨0⟩ .battlefield (some ⟨0⟩)
    (status := { faceDown := true, manifested := true })
  let gFdDies := Idle.settle (killToGraveyard gFd0 fdObj.id) 20
  let fdNoPrinted := (spiritTokensOf gFdDies ⟨0⟩).isEmpty
  let gFdGrant := addPermanent gFd0 afStaticLord ⟨0⟩ ⟨0⟩
  let gFdGrantDies := Idle.settle (killToGraveyard gFdGrant fdObj.id) 20
  let fdGrantedTriggers := (spiritTokensOf gFdGrantDies ⟨0⟩).size == 1
  let gFdUp := gFd0.turnPermanentFaceUp ⟨0⟩ fdObj.id
  let gFdUpDies := Idle.settle (killToGraveyard gFdUp fdObj.id) 20
  let fdFaceUpTriggers := (spiritTokensOf gFdUpDies ⟨0⟩).size == 2
  -- (i) Multiplayer departure (CR 800.4a/d): departed owner's Afterlife permanent leaves the game
  -- without going to graveyard (0 triggers).
  let gMp0 := skipTo miniThreePlayer .precombatMain 60
  let gMp1 := addPermanent gMp0 afMinistrant ⟨2⟩ ⟨2⟩
  let gMp2 := Idle.settle (mustApply gMp1 ⟨2⟩ .concede) 20
  let mpDepartOk :=
    (spiritTokensOf gMp2 ⟨0⟩).isEmpty &&
    (spiritTokensOf gMp2 ⟨1⟩).isEmpty &&
    (spiritTokensOf gMp2 ⟨2⟩).isEmpty
  noncreatureOk && tokenDiesOk && stolenOk && nonGyLeavesOk && ripNoTrigger &&
    finalityNoTrigger && nonBfGyOk && phasingNoTrigger && fdNoPrinted &&
    fdGrantedTriggers && fdFaceUpTriggers && mpDepartOk

/-! ### 4. CR 702.135b: Cumulative Multiple Instances, Batching, Stifle & *Afterlife Insurance* -/

#guard
  -- (a) Single `Afterlife 2` creates 2 tokens in ONE simultaneous batch -> batch watcher draws 1 card.
  let gOne0 := addPermanent (addPermanent afMain afMinistrant ⟨0⟩ ⟨0⟩) afTokenBatchWatcher ⟨0⟩ ⟨0⟩
  let oneHand0 := (gOne0.handObjects ⟨0⟩).size
  let oneMinId := (namedPermanent gOne0 "Ministrant of Obligation Test").id
  let gOneTrig := killToGraveyard gOne0 oneMinId
  let singleTriggerCount := gOneTrig.stack.size == 1
  let gOneDone := Idle.settle gOneTrig 30
  let singleBatchOk :=
    (spiritTokensOf gOneDone ⟨0⟩).size == 2 &&
    (gOneDone.handObjects ⟨0⟩).size == oneHand0 + 1
  -- (b) Duplicate printed `Afterlife 1` + `Afterlife 1` puts TWO triggers on the stack ->
  -- resolves separately, so batch token watcher draws TWO cards!
  let gDup0 := addPermanent (addPermanent afMain afDoubleSame ⟨0⟩ ⟨0⟩) afTokenBatchWatcher ⟨0⟩ ⟨0⟩
  let dupHand0 := (gDup0.handObjects ⟨0⟩).size
  let dupId := (namedPermanent gDup0 "Double Afterlife One Test").id
  let gDupTrig := killToGraveyard gDup0 dupId
  let dupTwoTriggers := gDupTrig.stack.size == 2
  let gDupDone := Idle.settle gDupTrig 30
  let dupBatchTwiceOk :=
    (spiritTokensOf gDupDone ⟨0⟩).size == 2 &&
    (gDupDone.handObjects ⟨0⟩).size == dupHand0 + 2
  -- (c) Mixed printed `Afterlife 1` + `Afterlife 2` -> prompts CR 603.3b trigger ordering
  -- (2 distinct triggers) -> 3 Spirit tokens; countering top trigger with Stifle leaves the other!
  let gMix0 := addPermanent (afEveryColor (afEveryColor afMain ⟨0⟩ 6) ⟨1⟩ 6) afDoubleMixed ⟨0⟩ ⟨0⟩
  let gMix0 := addToHand gMix0 afStifle ⟨1⟩
  let mixId := (namedPermanent gMix0 "Mixed Afterlife Test").id
  let stfId := (handCardNamed gMix0 ⟨1⟩ "Stifle Test").id
  let gMixRaw := killToGraveyard gMix0 mixId
  let mixPromptedOrder := gMixRaw.pending == .chooseTriggerToStack ⟨0⟩ && gMixRaw.waitingTriggers.size == 2
  let gMixTrig := stackWaitingTriggers gMixRaw
  let mixTwoTriggers := mixPromptedOrder && gMixTrig.stack.size == 2
  let gMixFull := Idle.settle gMixTrig 30
  let mixThreeSpirits := (spiritTokensOf gMixFull ⟨0⟩).size == 3
  let gMixPass := mustApply gMixTrig ⟨0⟩ .pass
  let topTrigId := gMixPass.stack.back!.objectId
  let gMixStifled := Idle.settle (mustApply (proposeTargeted gMixPass ⟨1⟩ stfId (.card topTrigId)) ⟨1⟩ .pay) 30
  let stifledLeavesOther :=
    (spiritTokensOf gMixStifled ⟨0⟩).size == 1 || (spiritTokensOf gMixStifled ⟨0⟩).size == 2
  -- (d) Printed `Afterlife 1` + static lord `"Creatures you control have afterlife 1"` -> 2 triggers -> 2 Spirits
  let gPlusLord0 := addPermanent (addPermanent afMain afOligarch ⟨0⟩ ⟨0⟩) afStaticLord ⟨0⟩ ⟨0⟩
  let plOliId := (namedPermanent gPlusLord0 "Imperious Oligarch Test").id
  let gPlusLordTrig := killToGraveyard gPlusLord0 plOliId
  let gPlusLordDone := Idle.settle gPlusLordTrig 30
  let printedPlusStaticOk := gPlusLordTrig.stack.size == 2 && (spiritTokensOf gPlusLordDone ⟨0⟩).size == 2
  -- (e) *Afterlife Insurance* cast twice in one turn: grants two cumulative instances of `Afterlife 1`
  -- to existing creatures, does NOT grant to a creature entering afterward (CR 611.2c), and expires
  -- at cleanup (CR 514.2)!
  let gIns0 := addPermanent (afEveryColor afMain ⟨0⟩ 10) afVanilla22 ⟨0⟩ ⟨0⟩
  let gIns0 := addToHand (addToHand gIns0 afInsurance ⟨0⟩) afInsurance ⟨0⟩
  let bearId := (namedPermanent gIns0 "Vanilla Bear Test").id
  let ins1Id := (handCardNamed gIns0 ⟨0⟩ "Afterlife Insurance Test").id
  let gIns1 := Idle.settle (mustApply (mustApply gIns0 ⟨0⟩ (.cast ins1Id)) ⟨0⟩ .pay) 20
  let ins2Id := (handCardNamed gIns1 ⟨0⟩ "Afterlife Insurance Test").id
  let gIns2 := Idle.settle (mustApply (mustApply gIns1 ⟨0⟩ (.cast ins2Id)) ⟨0⟩ .pay) 20
  -- Late-entering creature after both Afterlife Insurances resolved does NOT get Afterlife 1 (CR 611.2c)
  let gInsLate := addPermanent gIns2 afFlyer11 ⟨0⟩ ⟨0⟩
  let lateId := (namedPermanent gInsLate "Wind Drake Test").id
  let gLateDies := Idle.settle (killToGraveyard gInsLate lateId) 20
  let lockedNoLateGrant := (spiritTokensOf gLateDies ⟨0⟩).isEmpty
  -- Existing bear has 2 instances of Afterlife 1 -> dies this turn -> 2 triggers -> 2 Spirits!
  let gBearTrig := killToGraveyard gIns2 bearId
  let gBearDies := Idle.settle gBearTrig 30
  let doubleInsuranceOk := gBearTrig.stack.size == 2 && (spiritTokensOf gBearDies ⟨0⟩).size == 2
  -- Next turn: until-end-of-turn Afterlife Insurance has expired -> 0 Spirits!
  let gNextTurn := afNextMainOf gIns2 ⟨0⟩
  let gBearNextDies := Idle.settle (killToGraveyard gNextTurn bearId) 20
  let expiredNextTurnOk := (spiritTokensOf gBearNextDies ⟨0⟩).isEmpty
  singleTriggerCount && singleBatchOk && dupTwoTriggers && dupBatchTwiceOk &&
    mixTwoTriggers && mixThreeSpirits && stifledLeavesOther && printedPlusStaticOk &&
    lockedNoLateGrant && doubleInsuranceOk && expiredNextTurnOk

/-! ### 5a. Layer 1a Copies & Layer 3 Text-Change Immunity (CR 612.2 / 707.2) -/

#guard
  -- Layer 1a Copy: Clone copying Ministrant (Afterlife 2) gets Afterlife 2 and triggers on death;
  -- Ministrant copied over as Vanilla Bear loses Afterlife 2 and does NOT trigger.
  let gCp0 := addPermanent (addToHand (afEveryColor afMain ⟨0⟩ 6) afClone ⟨0⟩) afMinistrant ⟨0⟩ ⟨0⟩
  let minId := (namedPermanent gCp0 "Ministrant of Obligation Test").id
  let cloneCardId := (handCardNamed gCp0 ⟨0⟩ "Clone Test").id
  let gCpCast := mustApply (mustApply gCp0 ⟨0⟩ (.cast cloneCardId)) ⟨0⟩ .pay
  let gCpPrompt := mustApply (mustApply gCpCast ⟨0⟩ .pass) ⟨1⟩ .pass
  let gCpEntered : Game :=
    match gCpPrompt.pending with
    | .chooseReplacement p choices =>
      match choices.find? (fun c : ReplacementId => c.kind == .entersAsCopy && c.grantor == some minId) with
      | some cid => Idle.settle (mustApply gCpPrompt p (.chooseReplacement cid)) 20
      | none => Idle.settle gCpPrompt 20
    | _ => Idle.settle gCpPrompt 20
  let clonePerm? := gCpEntered.battlefield.find? fun o => o.id != minId && gCpEntered.name o == "Ministrant of Obligation Test"
  let copyGainsOk :=
    match clonePerm? with
    | some cl =>
      let gClDies := Idle.settle (killToGraveyard gCpEntered cl.id) 20
      (spiritTokensOf gClDies ⟨0⟩).size == 2
    | none => false
  let gOver0 := addPermanent afMain afMinistrant ⟨0⟩ ⟨0⟩
  let overId := (namedPermanent gOver0 "Ministrant of Obligation Test").id
  let gOver1 := gOver0.createEffect (.layered (.objects #[overId]) (.copy afVanilla22) .untilEndOfTurn)
  let gOverDies := Idle.settle (killToGraveyard gOver1 overId) 20
  let copyOverLosesOk := (spiritTokensOf gOverDies ⟨0⟩).isEmpty
  copyGainsOk && copyOverLosesOk

#guard
  -- Layer 3 Text-Change immunity (CR 612.2): replacing white->blue and Spirit->Goblin on an
  -- Afterlife 1 creature still creates a white and black Spirit token!
  let gTc0 := addPermanent afMain afOligarch ⟨0⟩ ⟨0⟩
  let tcId := (namedPermanent gTc0 "Imperious Oligarch Test").id
  let gTc1 := gTc0.createEffect (.layered (.objects #[tcId]) (.text (.replaceColorWord .white .blue)) .untilEndOfTurn)
  let gTc2 := gTc1.createEffect (.layered (.objects #[tcId]) (.text (.replaceCreatureType .spirit .goblin)) .untilEndOfTurn)
  let gTcDone := Idle.settle (killToGraveyard gTc2 tcId) 20
  let tcSpirits := spiritTokensOf gTcDone ⟨0⟩
  tcSpirits.size == 1 &&
    gTcDone.colors tcSpirits[0]! == { white := true, black := true } &&
    gTcDone.hasSubtype tcSpirits[0]! .spirit &&
    !gTcDone.hasSubtype tcSpirits[0]! .goblin

/-! ### 5b. Layer 6 Grants: Equipment, Aura, Emblem, Mechanic Labels & Backup -/

#guard
  let gEq0 := addPermanent (addPermanent (afEveryColor afMain ⟨0⟩ 4) afVanilla22 ⟨0⟩ ⟨0⟩) afEquipment ⟨0⟩ ⟨0⟩
  let eqBearId := (namedPermanent gEq0 "Vanilla Bear Test").id
  let eqId := (namedPermanent gEq0 "Orzhov Signet Blade Test").id
  let gEq1 := Idle.settle (mustApply (mustApply (mustApply gEq0 ⟨0⟩ (.activate eqId 0)) ⟨0⟩ (.target (.permanent eqBearId))) ⟨0⟩ .pay) 20
  let gEqDone := Idle.settle (killToGraveyard gEq1 eqBearId) 20
  let equipGrantOk := (spiritTokensOf gEqDone ⟨0⟩).size == 1
  let gAu0 := addPermanent afMain afVanilla22 ⟨0⟩ ⟨0⟩
  let auBear := namedPermanent gAu0 "Vanilla Bear Test"
  let gAu1 := addAttachedAura gAu0 afAura auBear ⟨0⟩ ⟨0⟩
  let gAuDone := Idle.settle (killToGraveyard gAu1 auBear.id) 20
  let auraGrantOk := (spiritTokensOf gAuDone ⟨0⟩).size == 2
  let emblemDef : CardDef := {
    name := "Afterlife Emblem"
    types := #[]
    staticAbilities := afStaticLord.staticAbilities
  }
  let gEmb0 := (addPermanent afMain afVanilla22 ⟨0⟩ ⟨0⟩).createCommandObject ⟨0⟩ emblemDef
  let embBearId := (namedPermanent gEmb0 "Vanilla Bear Test").id
  let gEmbDone := Idle.settle (killToGraveyard gEmb0 embBearId) 20
  let emblemGrantOk := (spiritTokensOf gEmbDone ⟨0⟩).size == 1
  equipGrantOk && auraGrantOk && emblemGrantOk

#guard
  let gMs0 := addPermanent afMain afMaxSpeedCard ⟨0⟩ ⟨0⟩
  let msId := (namedPermanent gMs0 "Speed Ghost Test").id
  let gMs3 := gMs0.record (GameEvent.speedSet gMs0.turnNumber ⟨0⟩ 3 (cause := .gameRule .speedIncrease))
  let gMs4 := gMs0.record (GameEvent.speedSet gMs0.turnNumber ⟨0⟩ 4 (cause := .gameRule .speedIncrease))
  let maxSpeedOk :=
    (spiritTokensOf (Idle.settle (killToGraveyard gMs3 msId) 20) ⟨0⟩).isEmpty &&
    (spiritTokensOf (Idle.settle (killToGraveyard gMs4 msId) 20) ⟨0⟩).size == 2
  let gSol0 := addPermanent afMain afSolvedCase ⟨0⟩ ⟨0⟩
  let solId := (namedPermanent gSol0 "Case of the Ghostly Debt Test").id
  let gSol1 := gSol0.applyAbilityEffect ⟨0⟩ { body := .permanent (.setDesignation .this .solved true) } #[] (some solId)
  let solvedOk :=
    (spiritTokensOf (Idle.settle (killToGraveyard gSol0 solId) 20) ⟨0⟩).isEmpty &&
    (spiritTokensOf (Idle.settle (killToGraveyard gSol1 solId) 20) ⟨0⟩).size == 1
  let gInf0 := addPermanent afMain afInfinityCard ⟨0⟩ ⟨0⟩
  let infId := (namedPermanent gInf0 "Harnessed Spirit Test").id
  let gInf1 := gInf0.applyAbilityEffect ⟨0⟩ { body := .permanent (.setDesignation .this .harnessed true) } #[] (some infId)
  let infinityOk :=
    (spiritTokensOf (Idle.settle (killToGraveyard gInf0 infId) 20) ⟨0⟩).isEmpty &&
    (spiritTokensOf (Idle.settle (killToGraveyard gInf1 infId) 20) ⟨0⟩).size == 2
  maxSpeedOk && solvedOk && infinityOk

#guard
  let gBk0 := addPermanent (addToHand (afEveryColor afMain ⟨0⟩ 6) afBackupCard ⟨0⟩) afVanilla22 ⟨0⟩ ⟨0⟩
  let bkBearId := (namedPermanent gBk0 "Vanilla Bear Test").id
  let bkCardId := (handCardNamed gBk0 ⟨0⟩ "Orzhov Mentor Test").id
  let gBkCast := mustApply (mustApply gBk0 ⟨0⟩ (.cast bkCardId)) ⟨0⟩ .pay
  let gBkEtb := mustApply (mustApply gBkCast ⟨0⟩ .pass) ⟨1⟩ .pass
  let gBkResolved :=
    match gBkEtb.pending with
    | .chooseTargets p =>
      Idle.settle (mustApply gBkEtb p (.target (.permanent bkBearId))) 20
    | _ => Idle.settle gBkEtb 20
  let gBkDone := Idle.settle (killToGraveyard gBkResolved bkBearId) 20
  (spiritTokensOf gBkDone ⟨0⟩).size == 2

/-! ### 5c. Layer 6 Removals, Timestamps, `cantHaveKeywords`, Dependencies & Predicates -/

#guard
  let gRem0 := addPermanent (afEveryColor afMain ⟨0⟩ 6) afDoubleMixed ⟨0⟩ ⟨0⟩
  let remId := (namedPermanent gRem0 "Mixed Afterlife Test").id
  let gLoseAll := gRem0.createEffect (.layered (.objects #[remId]) (.abilities {} .all) .untilEndOfTurn)
  let loseAllOk := (spiritTokensOf (Idle.settle (killToGraveyard gLoseAll remId) 20) ⟨0⟩).isEmpty
  -- Lose only Afterlife 2 -> keeps Afterlife 1!
  let gLose2Hand := addToHand gRem0 afLoseAfterlife2 ⟨0⟩
  let l2Id := (handCardNamed gLose2Hand ⟨0⟩ "Nullify Afterlife Test").id
  let gLose2 := Idle.settle (mustApply (proposeTargeted gLose2Hand ⟨0⟩ l2Id (.permanent remId)) ⟨0⟩ .pay) 20
  let selectiveLoseOk := (spiritTokensOf (Idle.settle (killToGraveyard gLose2 remId) 20) ⟨0⟩).size == 1
  -- Timestamp order: loseAllAbilities THEN grant Afterlife 1 -> triggers 1; grant THEN loseAllAbilities -> 0!
  let gTsA := gLoseAll.createEffect
    (.layered (.objects #[remId]) (.abilities { keywords := #[.counted .afterlife 1] } .none) .untilEndOfTurn)
  let tsLoseThenGrantOk := (spiritTokensOf (Idle.settle (killToGraveyard gTsA remId) 20) ⟨0⟩).size == 1
  let gTsB0 := (addPermanent afMain afVanilla22 ⟨0⟩ ⟨0⟩)
  let tsBId := (namedPermanent gTsB0 "Vanilla Bear Test").id
  let gTsB1 := gTsB0.createEffect
    (.layered (.objects #[tsBId]) (.abilities { keywords := #[.counted .afterlife 1] } .none) .untilEndOfTurn)
  let gTsB2 := gTsB1.createEffect (.layered (.objects #[tsBId]) (.abilities {} .all) .untilEndOfTurn)
  let tsGrantThenLoseOk := (spiritTokensOf (Idle.settle (killToGraveyard gTsB2 tsBId) 20) ⟨0⟩).isEmpty
  -- CR 101.2 `cantHaveKeywords`: suppresses opponent's Afterlife 1 (printed & later-granted), keeps Afterlife 2!
  let gCh0 := addPermanent (addPermanent afMain afDoubleMixed ⟨0⟩ ⟨0⟩) afCantHaveAfterlife1 ⟨1⟩ ⟨1⟩
  let chId := (namedPermanent gCh0 "Mixed Afterlife Test").id
  let gCh1 := gCh0.createEffect
    (.layered (.objects #[chId]) (.abilities { keywords := #[.counted .afterlife 1] } .none) .untilEndOfTurn)
  let cantHaveOk := (spiritTokensOf (Idle.settle (killToGraveyard gCh1 chId) 20) ⟨0⟩).size == 2
  loseAllOk && selectiveLoseOk && tsLoseThenGrantOk && tsGrantThenLoseOk && cantHaveOk

#guard
  -- CR 613.8 Layer 6 dependency + Layer 7c predicate buff (`Creatures with afterlife ...`):
  -- regardless of entry order, `Creatures with afterlife have lifelink` sees `Creatures you control have afterlife 1`!
  let gDepA := addPermanent (addPermanent (addPermanent afMain afPredicateDepLifelink ⟨0⟩ ⟨0⟩)
    afStaticLord ⟨0⟩ ⟨0⟩) afVanilla22 ⟨0⟩ ⟨0⟩
  let gDepB := addPermanent (addPermanent (addPermanent afMain afStaticLord ⟨0⟩ ⟨0⟩)
    afPredicateDepLifelink ⟨0⟩ ⟨0⟩) afVanilla22 ⟨0⟩ ⟨0⟩
  let depLifelinkOk :=
    gDepA.hasLifelink (namedPermanent gDepA "Vanilla Bear Test") &&
    gDepB.hasLifelink (namedPermanent gDepB "Vanilla Bear Test")
  -- `Creatures with afterlife get +1/+1` buffs both Afterlife 0 and Afterlife 2, not vanilla Bear.
  let gPred := addPermanent (addPermanent (addPermanent (addPermanent afMain afPredicateBuff ⟨0⟩ ⟨0⟩)
    afZero ⟨0⟩ ⟨0⟩) afMinistrant ⟨0⟩ ⟨0⟩) afVanilla22 ⟨0⟩ ⟨0⟩
  let predBuffOk :=
    gPred.power (namedPermanent gPred "Hollow Spirit Test") == 2 &&
    gPred.power (namedPermanent gPred "Ministrant of Obligation Test") == 3 &&
    gPred.power (namedPermanent gPred "Vanilla Bear Test") == 2
  -- `Creatures without afterlife can't block` lets Afterlife 0 block, forbids Vanilla Bear from blocking.
  let gNoBlk := addPermanent (addPermanent (addPermanent afMain afWithoutCantBlock ⟨0⟩ ⟨0⟩)
    afZero ⟨1⟩ ⟨1⟩) afVanilla22 ⟨1⟩ ⟨1⟩
  let withoutPredOk :=
    gNoBlk.mayDeclareAsBlocker (namedPermanent gNoBlk "Hollow Spirit Test") &&
    !gNoBlk.mayDeclareAsBlocker (namedPermanent gNoBlk "Vanilla Bear Test")
  depLifelinkOk && predBuffOk && withoutPredOk

/-! ### 6. CR 603.2d Death-Trigger Doubling, CR 616.1 Token Replacements & Replay Determinism -/

#guard
  -- Teysa Karlov doubles creature Afterlife 2 (2 triggers -> 4 Spirit tokens),
  -- but does NOT double noncreature artifact Afterlife 2 (1 trigger -> 2 Spirit tokens)!
  let gTey0 := addPermanent (addPermanent afMain afTeysa ⟨0⟩ ⟨0⟩) afMinistrant ⟨0⟩ ⟨0⟩
  let teyMinId := (namedPermanent gTey0 "Ministrant of Obligation Test").id
  let gTeyTrig := killToGraveyard gTey0 teyMinId
  let gTeyDone := Idle.settle gTeyTrig 30
  let teysaCreatureOk := gTeyTrig.stack.size == 2 && (spiritTokensOf gTeyDone ⟨0⟩).size == 4
  let gTeyArt0 := addPermanent (addPermanent afMain afTeysa ⟨0⟩ ⟨0⟩) afNoncreatureArtifact ⟨0⟩ ⟨0⟩
  let teyArtId := (namedPermanent gTeyArt0 "Orzhov Relic Test").id
  let gTeyArtTrig := killToGraveyard gTeyArt0 teyArtId
  let gTeyArtDone := Idle.settle gTeyArtTrig 30
  let teysaNoncreatureOk := gTeyArtTrig.stack.size == 1 && (spiritTokensOf gTeyArtDone ⟨0⟩).size == 2
  teysaCreatureOk && teysaNoncreatureOk

#guard
  -- Token doubler (Anointed Procession) doubles Afterlife 2 to 4 Spirit tokens in one batch!
  let gDbl0 := addPermanent (addPermanent (addPermanent afMain afMinistrant ⟨0⟩ ⟨0⟩) afTokenDoubler ⟨0⟩ ⟨0⟩)
    afTokenBatchWatcher ⟨0⟩ ⟨0⟩
  let dblHand0 := (gDbl0.handObjects ⟨0⟩).size
  let dblMinId := (namedPermanent gDbl0 "Ministrant of Obligation Test").id
  let gDblDone := Idle.settle (killToGraveyard gDbl0 dblMinId) 30
  (spiritTokensOf gDblDone ⟨0⟩).size == 4 &&
    (gDblDone.handObjects ⟨0⟩).size == dblHand0 + 1

#guard
  -- Non-commuting CR 616.1 interactive token replacement choices with once-per-event
  -- `"plus an additional Food token"` (CR 614.6 / Peregrin Took / Tippy-Toe wording):
  -- (a) Extra Food + replace tokens with Treasure on Afterlife 2:
  --   - Extra Food first: 2 Spirits + 1 Food -> replaced with 3 Treasures, 0 Foods.
  --   - Replace with Treasure first: 2 Treasures -> + 1 Food = 2 Treasures, 1 Food.
  let gRep0 := addPermanent (addPermanent (addPermanent afMain afMinistrant ⟨0⟩ ⟨0⟩) afAllToTreasureRepl ⟨0⟩ ⟨0⟩)
    afExtraFoodRepl ⟨0⟩ ⟨0⟩
  let repMinId := (namedPermanent gRep0 "Ministrant of Obligation Test").id
  let gRepTrig := killToGraveyard gRep0 repMinId
  let gRepPaused := mustApply (mustApply gRepTrig ⟨0⟩ .pass) ⟨1⟩ .pass
  let treasureCount (g : Game) : Nat :=
    (g.battlefield.filter fun o => o.printed.isToken && g.controlledBy o ⟨0⟩ && g.hasSubtype o .treasure).size
  let foodVsTreasureOk :=
    match gRepPaused.pending with
    | .chooseReplacement p choices =>
      let replChoice? := choices.find? (fun c : ReplacementId => c.kind == .artifactTokensBecome)
      let extraChoice? := choices.find? (fun c : ReplacementId => c.kind == .foodAlsoCreatesTreasure)
      match extraChoice?, replChoice? with
      | some exId, some trId =>
        let gExFirst := Idle.settle (mustApply gRepPaused p (.chooseReplacement exId)) 30
        let gTrFirst := Idle.settle (mustApply gRepPaused p (.chooseReplacement trId)) 30
        treasureCount gExFirst == 3 && (foodTokensOf gExFirst ⟨0⟩).isEmpty &&
          treasureCount gTrFirst == 2 && (foodTokensOf gTrFirst ⟨0⟩).size == 1
      | _, _ => false
    | _ => false
  -- (b) Extra Food + token doubler (Anointed Procession) on Afterlife 2:
  --   - Extra Food first: (2 Spirits + 1 Food) × 2 = 4 Spirits + 2 Foods.
  --   - Doubler first: (2 Spirits × 2) + 1 Food = 4 Spirits + 1 Food.
  let gDblRep0 := addPermanent (addPermanent (addPermanent afMain afMinistrant ⟨0⟩ ⟨0⟩) afTokenDoubler ⟨0⟩ ⟨0⟩)
    afExtraFoodRepl ⟨0⟩ ⟨0⟩
  let dblRepMinId := (namedPermanent gDblRep0 "Ministrant of Obligation Test").id
  let gDblRepTrig := killToGraveyard gDblRep0 dblRepMinId
  let gDblRepPaused := mustApply (mustApply gDblRepTrig ⟨0⟩ .pass) ⟨1⟩ .pass
  let foodVsDoublerOk :=
    match gDblRepPaused.pending with
    | .chooseReplacement p choices =>
      let dblChoice? := choices.find? (fun c : ReplacementId => c.kind == .tokenDoubling)
      let extraChoice? := choices.find? (fun c : ReplacementId => c.kind == .foodAlsoCreatesTreasure)
      match extraChoice?, dblChoice? with
      | some exId, some dbId =>
        let gExFirst := Idle.settle (mustApply gDblRepPaused p (.chooseReplacement exId)) 30
        let gDbFirst := Idle.settle (mustApply gDblRepPaused p (.chooseReplacement dbId)) 30
        (spiritTokensOf gExFirst ⟨0⟩).size == 4 && (foodTokensOf gExFirst ⟨0⟩).size == 2 &&
          (spiritTokensOf gDbFirst ⟨0⟩).size == 4 && (foodTokensOf gDbFirst ⟨0⟩).size == 1
      | _, _ => false
    | _ => false
  -- (c) Single event vs. two separate triggers with once-per-event `"plus an additional Food token"`:
  --   - Afterlife 2 (1 trigger = 1 creation event) -> 2 Spirits + 1 Food.
  --   - Afterlife 1 + Afterlife 1 (2 triggers = 2 creation events) -> 2 Spirits + 2 Foods.
  let gOnce0 := addPermanent (addPermanent afMain afMinistrant ⟨0⟩ ⟨0⟩) afExtraFoodRepl ⟨0⟩ ⟨0⟩
  let gOnceDone := Idle.settle (killToGraveyard gOnce0 (namedPermanent gOnce0 "Ministrant of Obligation Test").id) 30
  let gTwice0 := addPermanent (addPermanent afMain afDoubleSame ⟨0⟩ ⟨0⟩) afExtraFoodRepl ⟨0⟩ ⟨0⟩
  let gTwiceDone := Idle.settle (killToGraveyard gTwice0 (namedPermanent gTwice0 "Double Afterlife One Test").id) 30
  let perEventScalingOk :=
    (spiritTokensOf gOnceDone ⟨0⟩).size == 2 && (foodTokensOf gOnceDone ⟨0⟩).size == 1 &&
    (spiritTokensOf gTwiceDone ⟨0⟩).size == 2 && (foodTokensOf gTwiceDone ⟨0⟩).size == 2
  foodVsTreasureOk && foodVsDoublerOk && perEventScalingOk

#guard
  -- (e) Deterministic `Game.replayEvents` replay preserves created Afterlife Spirit tokens!
  let gRp0 := addPermanent afMain afMinistrant ⟨0⟩ ⟨0⟩
  let rpId := (namedPermanent gRp0 "Ministrant of Obligation Test").id
  let gRp1 := Idle.settle (killToGraveyard gRp0 rpId) 30
  let replayed := gRp0.replayEvents (gRp1.events.extract gRp0.events.size gRp1.events.size)
  (spiritTokensOf replayed ⟨0⟩).size == 2 &&
    (spiritTokensOf replayed ⟨0⟩).all fun s =>
      replayed.colors s == ({ white := true, black := true } : ColorSet) &&
      replayed.hasFlying s &&
      replayed.power s == 1 &&
      replayed.toughness s == 1

#guard
  -- Simultaneous board wipe across both players (CR 603.3b APNAP order):
  -- P0 (active) controls Afterlife 1 and P1 (nonactive) controls Afterlife 2; both die simultaneously.
  -- P0's trigger goes on the stack bottom, P1's trigger goes on top (resolves first); both players
  -- end up with their respective Spirit tokens!
  let gWipe0 := addPermanent (addPermanent afMain afOligarch ⟨0⟩ ⟨0⟩) afMinistrant ⟨1⟩ ⟨1⟩
  let p0Id := (namedPermanent gWipe0 "Imperious Oligarch Test").id
  let p1Id := (namedPermanent gWipe0 "Ministrant of Obligation Test").id
  let gWipe1 := (gWipe0.withBatchCore (cause := some (.oneShotEffect none none (some ⟨0⟩))) fun g =>
    let g := g.destroyPermanent (g.object! p0Id) (cause := some (.oneShotEffect none none (some ⟨0⟩)))
    g.destroyPermanent (g.object! p1Id) (cause := some (.oneShotEffect none none (some ⟨0⟩)))).receivePriority ⟨0⟩
  let apnapStackOk :=
    gWipe1.stack.size == 2 &&
    gWipe1.stack[0]!.controller == ⟨0⟩ &&
    gWipe1.stack[1]!.controller == ⟨1⟩
  -- Resolve top trigger (P1's Afterlife 2) first: P1 gets 2 Spirits while P0 still has 0
  let gAfterTop := mustApply (mustApply gWipe1 ⟨0⟩ .pass) ⟨1⟩ .pass
  let nonactiveFirstOk :=
    (spiritTokensOf gAfterTop ⟨1⟩).size == 2 &&
    (spiritTokensOf gAfterTop ⟨0⟩).isEmpty &&
    gAfterTop.stack.size == 1
  let gWipeDone := Idle.settle gAfterTop 20
  let bothResolvedOk :=
    (spiritTokensOf gWipeDone ⟨1⟩).size == 2 &&
    (spiritTokensOf gWipeDone ⟨0⟩).size == 1
  apnapStackOk && nonactiveFirstOk && bothResolvedOk

end Mtg.Engine.Tests
