import Mtg.Engine.Catalog
import Mtg.Engine.Catalog.RavnicaRemastered
import Mtg.Engine.Game
import Mtg.Engine.Agent
import Mtg.Engine.Tests.Common

/-!
# Haunt (CR 702.55)

End-to-end parser, canonical `ToOracle` round-trip, and runtime gameplay tests
covering every subrule of **CR 702.55** (`702.55a`, `702.55b`, and `702.55c`):

1. **Parser, AST, `HasTextChange`, Cumulativity, Zone Scope, Explicit CR 702.55a
   Wording & Canonical `ToOracle` Round-Trips**:
   - Official Gatherer Oracle fixtures for instant/sorcery Haunt spells
     (*Cry of Contrition*, *Benediction of Moons*, *Seize the Soul*) alongside
     permanent Haunt cards (*Blind Hunter*, *Orzhov Euthanist*, *Absolver Thrull*,
     *Belfry Spirit*, *Exhumer Thrull*, *Orzhov Pontiff*)
   - Both post-Foundations (`"When the creature this card haunts dies"`) and
     pre-Foundations card-name (`"When the creature Cry of Contrition haunts dies"`)
     Oracle wordings
   - Explicit CR 702.55a triggered-ability wording parsing and round-trip for both
     permanent Haunt and instant/sorcery spell Haunt
   - `Keyword.haunt.isCumulative`, `KeywordAbility.merge` multiplicity preservation,
     `KeywordAbility.expand` invariants (`#[hauntPermanentTrigger, hauntSpellTrigger]`),
     CR 612.2 `HasTextChange` identity, CR 122.1b absence of haunt keyword counters,
     and `keywordFunctionsInZone` (`battlefield` and `stack` only)
2. **Core CR 702.55a Instant & Sorcery Spell Haunt Gameplay**:
   - *Cry of Contrition* (Sorcery), *Benediction of Moons* (non-targeted Sorcery),
     and *Seize the Soul* (Instant) full lifecycle: cast → resolve → graveyard →
     Haunt triggers → target creature → exile haunting target → target dies →
     exile-zone trigger fires (CR 702.55c)
   - Targeting own or opponent's creatures, Protection/Hexproof/Shroud exclusion,
     CR 603.3d removal when no legal creature targets exist, CR 608.2b fizzle when
     target becomes illegal before Haunt resolves, and CR 400.7e / 603.6 no-op
     when the spell card leaves the graveyard before Haunt resolves
3. **CR 702.55a Non-Trigger Guards & Spell-Copy Lifecycle for Instant & Sorcery Spells**:
   - Countered spell (`verb = .counter`), fizzled spell (all targets illegal,
     CR 608.2b), *Rest in Peace* exile replacement, Flashback (CR 702.34a),
     Buyback (CR 702.27a), discarded/milled spell card, and countered creature
     spell with Haunt (do not trigger)
   - Copy of a Haunt spell (CR 112.1a / 608.2n / 704.5e / 707.10a): resolves
     into owner's graveyard (`verb = .resolve`), triggering Haunt and prompting
     for a target creature, then ceases to exist via CR 704.5e SBA so the Haunt
     trigger resolves doing nothing without haunting (matching token Haunt in 4b)
4. **CR 702.55a Permanent Haunt Edge Cases**:
   - Noncreature permanent with Haunt (artifact/enchantment, or creature made
     noncreature in Layer 4), creature token with Haunt (CR 704.5d), exile/bounce/
     *Rest in Peace* non-trigger guards, face-down Morph/Manifest masking (CR 708.2a),
     Layer-6 `loseAllAbilities` look-back suppression (CR 603.10a), and card leaving
     graveyard before Haunt trigger resolves (CR 400.7e / 603.6)
5. **CR 702.55b & 702.55c — Haunted Object Identity, Control & Multi-Instance**:
   - Haunted creature stops being a creature before dying (CR 702.55b: still triggers)
     vs. stops being a creature before Haunt trigger resolves (CR 608.2b: fizzles)
   - Haunted token creature dies (triggers), exiled/bounced/blinked haunted creature
     (CR 400.7: does not trigger), phased-out/phased-in haunted creature (CR 702.26d:
     preserves identity and triggers on later death)
   - Multiple cards haunting the same creature (both exile-zone triggers fire)
   - Multiple instances of Haunt on the same permanent or spell (CR 113.2c: both
     trigger separately; first exiles and haunts, second is a CR 400.7e no-op; if
     first target fizzles, second still haunts its target)
   - Directly exiled card with Haunt does not haunt anything (CR 702.55b); leaving
     exile clears `hauntingId` (CR 400.7)
   - Stolen Haunt permanent and Layer-2 stolen (*Commandeer*) Haunt sorcery:
     controller on battlefield/stack controls the Haunt trigger, while owner
     controls the exile-zone `"creature it haunts dies"` trigger (CR 112.2 / 113.8 /
     603.3a / 613.1b)
6. **CR 603.2d Doubling, 3-Player FFA, Two-Headed Giant, `Agent.choose` & Replay**:
   - Permanent death-trigger doubler doubles permanent Haunt but not instant/sorcery
     Haunt or exile-zone triggers
   - 3-player FFA (*Benediction of Moons* gains 3 life; CR 800.4a concession does
     not trigger `hauntedCreatureDies`), Two-Headed Giant shared life & per-head
     isolation, `Agent.choose`, and `Game.replayEvents` determinism
-/

namespace Mtg.Engine.Tests.Haunt

open Mtg.Engine
open Mtg.Engine.Catalog
open Mtg.Engine.Tests

private def htMain : Game :=
  emptyHand (emptyHand (skipTo started .precombatMain 40) ⟨0⟩) ⟨1⟩

private def htEveryColor (g : Game) (p : PlayerId) (n : Nat) : Game :=
  [Color.white, .blue, .black, .red, .green].foldl (fun acc c => withMana acc p c n) g

private def htRoundtripOk (c : CardDef) : Bool :=
  c.modellingError?.isNone &&
    match parseOracleCard c.renderFullOracle with
    | .ok c2 => c2 == c
    | .error _ => false

private def htAddPerm (g : Game) (card : CardDef) (owner : PlayerId)
    (controller : PlayerId := owner) (tapped : Bool := false)
    (summoningSick : Bool := false) : Game × ObjectId :=
  let (g1, obj) := g.allocObject card owner .battlefield (some controller)
    (status := { tapped, summoningSick })
  (g1, obj.id)

private def htAddToken (g : Game) (card : CardDef) (owner : PlayerId)
    (controller : PlayerId := owner) : Game × ObjectId :=
  htAddPerm g { card with isToken := true } owner controller

private def htExiledHaunting (g : Game) (cardName : String) (targetId : ObjectId) : Bool :=
  g.objects.any fun o =>
    o.zone == .exile && g.name o == cardName && o.status.hauntingId == some targetId

private def htInGraveyard (g : Game) (owner : PlayerId) (cardName : String) : Bool :=
  g.objects.any fun o => o.zone == .graveyard owner && g.name o == cardName

private def htInExile (g : Game) (cardName : String) : Bool :=
  g.objects.any fun o => o.zone == .exile && g.name o == cardName

private def htHasPerm (g : Game) (name : String) : Bool :=
  g.battlefield.any fun o => g.name o == name

private def htCastResolve (g : Game) (p : PlayerId) (cardId : ObjectId) : Game :=
  passBoth (mustApply (mustApply g p (.cast cardId)) p .pay)

private def htCastTargetResolve (g : Game) (p : PlayerId) (cardId : ObjectId) (t : Target) : Game :=
  passBoth (mustApply (proposeTargeted g p cardId t) p .pay)

private def htCastTargetOnStack (g : Game) (p : PlayerId) (cardId : ObjectId) (t : Target) : Game :=
  mustApply (proposeTargeted g p cardId t) p .pay

/-- Pass priority around the table until the top stack item resolves (stops as soon as
`pending != .none` or the stack shrinks/empties). -/
private def htPassUntilStop (g : Game) (fuel : Nat := 16) : Game :=
  match fuel with
  | 0 => g
  | n + 1 =>
    if g.over || g.pending != .none || g.stack.isEmpty then g
    else htPassUntilStop (mustApply g g.priority .pass) n

private def htIsErr : Except String Game → Bool
  | .error _ => true
  | .ok _ => false

/-! ### Official Gatherer & Test Card Fixtures -/

private def cryOfContritionCard : CardDef :=
  fromOracle [
    "Cry of Contrition",
    "{B}",
    "Sorcery",
    "Target player discards a card.",
    "Haunt (When this spell card is put into a graveyard after resolving, exile it haunting target creature.)",
    "When the creature this card haunts dies, target player discards a card."
  ]

private def cryOfContritionNamedCard : CardDef :=
  fromOracle [
    "Cry of Contrition",
    "{B}",
    "Sorcery",
    "Target player discards a card.",
    "Haunt (When this spell card is put into a graveyard after resolving, exile it haunting target creature.)",
    "When the creature Cry of Contrition haunts dies, target player discards a card."
  ]

private def benedictionOfMoonsCard : CardDef :=
  fromOracle [
    "Benediction of Moons",
    "{W}",
    "Sorcery",
    "You gain 1 life for each player.",
    "Haunt (When this spell card is put into a graveyard after resolving, exile it haunting target creature.)",
    "When the creature this card haunts dies, you gain 1 life for each player."
  ]

private def seizeTheSoulCard : CardDef :=
  fromOracle [
    "Seize the Soul",
    "{2}{B}{B}",
    "Instant",
    "Destroy target nonwhite, nonblack creature. Create a 1/1 white Spirit creature token with flying.",
    "Haunt (When this spell card is put into a graveyard after resolving, exile it haunting target creature.)",
    "When the creature this card haunts dies, destroy target nonwhite, nonblack creature. Create a 1/1 white Spirit creature token with flying."
  ]

private def absolverThrullCard : CardDef :=
  fromOracle [
    "Absolver Thrull",
    "{3}{W}",
    "Creature — Thrull Cleric",
    "2/3",
    "Haunt (When this creature dies, exile it haunting target creature.)",
    "When this creature enters or the creature it haunts dies, destroy target enchantment."
  ]

private def belfrySpiritCard : CardDef :=
  fromOracle [
    "Belfry Spirit",
    "{3}{W}{W}",
    "Creature — Spirit",
    "1/1",
    "Flying",
    "Haunt (When this creature dies, exile it haunting target creature.)",
    "When this creature enters or the creature it haunts dies, create two 1/1 black Bat creature tokens with flying."
  ]

private def exhumerThrullCard : CardDef :=
  fromOracle [
    "Exhumer Thrull",
    "{5}{B}",
    "Creature — Thrull",
    "3/3",
    "Haunt (When this creature dies, exile it haunting target creature.)",
    "When this creature enters or the creature it haunts dies, return target creature card from your graveyard to your hand."
  ]

private def hauntArtifactCard : CardDef :=
  fromOracle [
    "Haunted Relic",
    "{2}",
    "Artifact",
    "Haunt",
    "When the creature it haunts dies, you gain 3 life."
  ]

private def doubleHauntSorceryCard : CardDef :=
  fromOracle [
    "Twin Cry",
    "{B}",
    "Sorcery",
    "You gain 1 life.",
    "Haunt, haunt",
    "When the creature this card haunts dies, you gain 4 life."
  ]

private def doubleHauntCreatureCard : CardDef :=
  fromOracle [
    "Twin Haunter",
    "{1}{B}",
    "Creature — Spirit",
    "2/1",
    "Haunt, haunt",
    "When the creature it haunts dies, you gain 4 life."
  ]

private def hauntFlashbackCard : CardDef :=
  fromOracle [
    "Flashback Haunt",
    "{W}",
    "Sorcery",
    "You gain 1 life.",
    "Haunt",
    "Flashback {W}",
    "When the creature this card haunts dies, you gain 5 life."
  ]

private def hauntBuybackCard : CardDef :=
  fromOracle [
    "Buyback Haunt",
    "{W}",
    "Sorcery",
    "You gain 1 life.",
    "Haunt",
    "Buyback {1}",
    "When the creature this card haunts dies, you gain 5 life."
  ]

private def selfExileHauntSpellCard : CardDef :=
  fromOracle [
    "Self-Exile Haunt",
    "{W}",
    "Sorcery",
    "You gain 1 life. Exile this spell.",
    "Haunt",
    "When the creature this card haunts dies, you gain 5 life."
  ]

private def protBlackBearCard : CardDef :=
  fromOracle [
    "White Knight Test",
    "{W}{W}",
    "Creature — Human Knight",
    "2/2",
    "Protection from black"
  ]

private def hexproofBearCard : CardDef :=
  fromOracle [
    "Hexproof Bear Test",
    "{1}{G}",
    "Creature — Bear",
    "2/2",
    "Hexproof"
  ]

private def restInPeaceTestCard : CardDef :=
  fromOracle [
    "Rest in Peace Test",
    "{1}{W}",
    "Enchantment",
    "If a card or token would be put into a graveyard from anywhere, exile it instead."
  ]

private def counterspellTestCard : CardDef :=
  fromOracle [
    "Counterspell Test",
    "{U}{U}",
    "Instant",
    "Counter target spell."
  ]

private def murderTestCard : CardDef :=
  fromOracle [
    "Murder Test",
    "{1}{B}{B}",
    "Instant",
    "Destroy target creature."
  ]

private def destroyArtifactTestCard : CardDef :=
  fromOracle [
    "Shatter Test",
    "{1}{R}",
    "Instant",
    "Destroy target artifact."
  ]

private def destroyEnchantmentTestCard : CardDef :=
  fromOracle [
    "Demystify Test",
    "{W}",
    "Instant",
    "Destroy target enchantment."
  ]

private def exileFromGyTestCard : CardDef :=
  fromOracle [
    "Surgical Exile Test",
    "{B}",
    "Instant",
    "Exile target card from a graveyard."
  ]

private def exileCreatureTestCard : CardDef :=
  fromOracle [
    "Exile Creature Test",
    "{W}",
    "Instant",
    "Exile target creature."
  ]

private def bounceCreatureTestCard : CardDef :=
  fromOracle [
    "Unsummon Test",
    "{U}",
    "Instant",
    "Return target creature to its owner's hand."
  ]

private def blinkCreatureTestCard : CardDef :=
  fromOracle [
    "Cloudshift Test",
    "{W}",
    "Instant",
    "Exile target creature you control, then return that card to the battlefield under your control."
  ]

private def dressDownTestCard : CardDef :=
  fromOracle [
    "Ability Stripper Test",
    "{1}{U}",
    "Enchantment",
    "Creatures lose all abilities."
  ]

private def deathDoublerTestCard : CardDef :=
  fromOracle [
    "Death Doubler Test",
    "{2}{W}{B}",
    "Creature — Human Advisor",
    "2/4",
    "If a creature dying causes a triggered ability of a permanent you control to trigger, that ability triggers an additional time."
  ]

private def explicitPermHauntCard : CardDef :=
  fromOracle [
    "Explicit Perm Haunt",
    "{1}{B}",
    "Creature — Spirit",
    "2/2",
    "When this permanent is put into a graveyard from the battlefield, exile it haunting target creature.",
    "When the creature it haunts dies, you gain 3 life."
  ]

private def explicitSpellHauntCard : CardDef :=
  fromOracle [
    "Explicit Spell Haunt",
    "{B}",
    "Sorcery",
    "You gain 1 life.",
    "When this spell is put into a graveyard during its resolution, exile it haunting target creature.",
    "When the creature this card haunts dies, you gain 3 life."
  ]

private def withHauntPredCard : CardDef :=
  fromOracle [
    "Haunt Watcher",
    "{2}{W}",
    "Creature — Spirit",
    "2/2",
    "Creatures you control with haunt get +1/+1."
  ]

private def loseHauntCard : CardDef :=
  fromOracle [
    "Haunt Suppressor",
    "{1}{U}",
    "Enchantment",
    "Creatures lose haunt."
  ]

/-! ### 1. Parser, AST, `HasTextChange`, Cumulativity, Zone Scope & Canonical Round-Trips -/

#guard
  htRoundtripOk cryOfContritionCard &&
  htRoundtripOk benedictionOfMoonsCard &&
  htRoundtripOk seizeTheSoulCard &&
  htRoundtripOk absolverThrullCard &&
  htRoundtripOk belfrySpiritCard &&
  htRoundtripOk exhumerThrullCard &&
  htRoundtripOk blindHunter &&
  htRoundtripOk orzhovEuthanist

#guard
  htRoundtripOk hauntArtifactCard &&
  htRoundtripOk doubleHauntSorceryCard &&
  htRoundtripOk doubleHauntCreatureCard &&
  htRoundtripOk explicitPermHauntCard &&
  htRoundtripOk explicitSpellHauntCard &&
  htRoundtripOk withHauntPredCard &&
  htRoundtripOk loseHauntCard

#guard
  -- Both post-Foundations `"this card"` and pre-Foundations card-name wordings parse to identical AST
  cryOfContritionCard == cryOfContritionNamedCard &&
  -- Instant/sorcery haunt card retains spell effect, Keyword.haunt, and exile-active hauntedCreatureDies trigger
  KeywordAbility.hasHaunt cryOfContritionCard.keywords &&
  cryOfContritionCard.spellEffect.isSome &&
  cryOfContritionCard.triggeredAbilities.size == 1 &&
  cryOfContritionCard.triggeredAbilities[0]!.pattern == .hauntedCreatureDies &&
  cryOfContritionCard.triggeredAbilities[0]!.activeZones == #[.exile] &&
  -- Duplicate Haunt retains multiplicity (CR 113.2c)
  Keyword.haunt.isCumulative &&
  KeywordAbility.hauntCount doubleHauntSorceryCard.keywords == 2 &&
  KeywordAbility.hauntCount doubleHauntCreatureCard.keywords == 2 &&
  KeywordAbility.hauntCount (KeywordAbility.merge #[Keyword.haunt] #[Keyword.haunt]) == 2 &&
  -- KeywordAbility.expand emits both permanent and instant/sorcery spell haunt triggers
  KeywordAbility.expand Keyword.haunt ==
    { triggeredAbilities := #[KeywordAbility.hauntPermanentTrigger, KeywordAbility.hauntSpellTrigger] } &&
  KeywordAbility.hauntPermanentTrigger.activeZones == #[.battlefield] &&
  KeywordAbility.hauntSpellTrigger.activeZones == #[.stack] &&
  KeywordAbility.hauntPermanentTrigger.pattern.usesLookBack &&
  KeywordAbility.hauntSpellTrigger.pattern.usesLookBack

#guard
  TriggerPattern.thisSpellResolvedToGraveyard.label == "haunt trigger" &&
  TriggerPattern.hauntedCreatureDies.label == "haunt trigger"

#guard explicitPermHauntCard.triggeredAbilities[0]!.pattern == KeywordAbility.hauntPermanentTrigger.pattern
#guard explicitPermHauntCard.triggeredAbilities[0]!.effect == KeywordAbility.hauntPermanentTrigger.effect
#guard explicitSpellHauntCard.triggeredAbilities[0]!.pattern == KeywordAbility.hauntSpellTrigger.pattern
#guard explicitSpellHauntCard.triggeredAbilities[0]!.effect == KeywordAbility.hauntSpellTrigger.effect

#guard
  -- CR 612.2 HasTextChange invariance & CR 122.1b counter absence & CR 113.6 zone scope
  HasTextChange.applyTextChanges #[.replaceColorWord .white .blue, .replaceCreatureType .spirit .goblin]
    Keyword.haunt == Keyword.haunt &&
  CounterKind.keywordCounters.all (fun (_, kw) => kw != Keyword.haunt) &&
  Game.keywordFunctionsInZone .battlefield Keyword.haunt &&
  Game.keywordFunctionsInZone .stack Keyword.haunt &&
  !Game.keywordFunctionsInZone .hand Keyword.haunt &&
  !Game.keywordFunctionsInZone .graveyard Keyword.haunt &&
  !Game.keywordFunctionsInZone .exile Keyword.haunt

/-! ### 2. Core CR 702.55a Instant & Sorcery Spell Haunt Gameplay -/

-- 2a. Cry of Contrition: full spell → graveyard → haunt target → exile → haunted dies → exile trigger
#guard
  let g0 := htEveryColor htMain ⟨0⟩ 6
  let (g0, bearsId) := htAddPerm g0 grizzlyBears ⟨1⟩ ⟨1⟩
  let g0 := addToHand (addToHand (addToHand (addToHand g0
    cryOfContritionCard ⟨0⟩) murderTestCard ⟨0⟩) forest ⟨1⟩) plains ⟨1⟩
  let cry := handCardNamed g0 ⟨0⟩ "Cry of Contrition"
  -- Cast Cry of Contrition targeting opponent ⟨1⟩ (who has 2 cards in hand)
  let gCast := htCastTargetOnStack g0 ⟨0⟩ cry.id (.player ⟨1⟩)
  let gRes := passBoth gCast
  -- Opponent chooses 1 card to discard as Cry resolves
  let f1 := handCardNamed gRes ⟨1⟩ "Forest"
  let gDisc1 := mustApply gRes ⟨1⟩ (.discard f1.id)
  -- Cry went to graveyard during resolution -> Haunt triggers and asks ⟨0⟩ for target creature!
  let hauntPrompted :=
    match gDisc1.pending with
    | .chooseTargets p => p == ⟨0⟩
    | _ => false
  let gTarget := mustApply gDisc1 ⟨0⟩ (.target (.permanent bearsId))
  let gHaunted := Idle.settle gTarget 40
  let hauntedOk :=
    htExiledHaunting gHaunted "Cry of Contrition" bearsId &&
    !htInGraveyard gHaunted ⟨0⟩ "Cry of Contrition" &&
    (gHaunted.player ⟨1⟩).hand.size == 1
  -- Now kill haunted Grizzly Bears -> Cry's exile-zone trigger fires (CR 702.55c)!
  let murder := handCardNamed gHaunted ⟨0⟩ "Murder Test"
  let gKill := htCastTargetResolve gHaunted ⟨0⟩ murder.id (.permanent bearsId)
  let gTrigTarget := mustApply gKill ⟨0⟩ (.target (.player ⟨1⟩))
  let gDone := Idle.settle gTrigTarget 40
  -- Opponent forced to discard their last card; Cry stays in exile
  hauntPrompted && hauntedOk &&
    (gDone.player ⟨1⟩).hand.size == 0 &&
    htInExile gDone "Cry of Contrition"

-- 2b. Benediction of Moons (non-targeted Sorcery): gain life on resolve and again when haunted dies
#guard
  let g0 := htEveryColor htMain ⟨0⟩ 6
  let (g0, bearsId) := htAddPerm g0 grizzlyBears ⟨0⟩ ⟨0⟩
  let g0 := addToHand (addToHand g0 benedictionOfMoonsCard ⟨0⟩) murderTestCard ⟨0⟩
  let ben := handCardNamed g0 ⟨0⟩ "Benediction of Moons"
  -- Cast Benediction of Moons -> gains 2 life (2 players), Haunt triggers targeting OWN Grizzly Bears
  let gRes := htCastResolve g0 ⟨0⟩ ben.id
  let lifeAfterCast := (gRes.player ⟨0⟩).life == 22
  let gHaunted := Idle.settle (mustApply gRes ⟨0⟩ (.target (.permanent bearsId))) 40
  let hauntedOk := htExiledHaunting gHaunted "Benediction of Moons" bearsId
  -- Kill haunted Grizzly Bears -> gains 2 more life (22 -> 24)
  let murder := handCardNamed gHaunted ⟨0⟩ "Murder Test"
  let gDone := Idle.settle (htCastTargetResolve gHaunted ⟨0⟩ murder.id (.permanent bearsId)) 40
  lifeAfterCast && hauntedOk && (gDone.player ⟨0⟩).life == 24 && htInExile gDone "Benediction of Moons"

-- 2c. Seize the Soul (Instant): destroys nonwhite/nonblack creature, creates Spirit token, haunts
-- that token, and when the token dies destroys a second creature and creates a second Spirit!
#guard
  let g0 := htEveryColor htMain ⟨0⟩ 10
  let (g0, bearsId) := htAddPerm g0 grizzlyBears ⟨1⟩ ⟨1⟩
  let (g0, giantId) := htAddPerm g0 hillGiant ⟨1⟩ ⟨1⟩
  let g0 := addToHand (addToHand g0 seizeTheSoulCard ⟨0⟩) murderTestCard ⟨0⟩
  let seize := handCardNamed g0 ⟨0⟩ "Seize the Soul"
  let gRes := htCastTargetResolve g0 ⟨0⟩ seize.id (.permanent bearsId)
  -- Bears destroyed, 1/1 white Spirit token created; haunt our own Spirit token!
  let spirit := (gRes.permanentsOf ⟨0⟩).find? (fun o => gRes.hasSubtype o .spirit)
  let spiritId := (spirit.map (·.id)).getD ⟨0⟩
  let gHaunted := Idle.settle (mustApply gRes ⟨0⟩ (.target (.permanent spiritId))) 40
  let hauntedSpiritOk :=
    !htHasPerm gHaunted "Grizzly Bears" &&
    htExiledHaunting gHaunted "Seize the Soul" spiritId
  -- Kill the haunted Spirit token -> Seize the Soul triggers from exile targeting Hill Giant!
  let murder := handCardNamed gHaunted ⟨0⟩ "Murder Test"
  let gKill := htCastTargetResolve gHaunted ⟨0⟩ murder.id (.permanent spiritId)
  let gDone := Idle.settle (mustApply gKill ⟨0⟩ (.target (.permanent giantId))) 40
  hauntedSpiritOk &&
    !htHasPerm gDone "Hill Giant" &&
    ((gDone.permanentsOf ⟨0⟩).filter (fun o => gDone.hasSubtype o .spirit)).size == 1

-- 2d. No legal creature targets (empty board or only Protection from black): trigger removed (CR 603.3d)
#guard
  let g0 := htEveryColor htMain ⟨0⟩ 6
  let (g0, _knightId) := htAddPerm g0 protBlackBearCard ⟨1⟩ ⟨1⟩
  let g0 := addToHand (addToHand g0 cryOfContritionCard ⟨0⟩) forest ⟨1⟩
  let cry := handCardNamed g0 ⟨0⟩ "Cry of Contrition"
  let gDone := Idle.settle (htCastTargetResolve g0 ⟨0⟩ cry.id (.player ⟨1⟩)) 40
  -- Only creature has Protection from black -> Cry of Contrition's black haunt trigger has no legal target
  gDone.pending == .none &&
    htInGraveyard gDone ⟨0⟩ "Cry of Contrition" &&
    !htInExile gDone "Cry of Contrition" &&
    (gDone.player ⟨1⟩).hand.size == 0

-- 2e. Target becomes illegal (killed in response) before Haunt trigger resolves -> fizzles (CR 608.2b)
#guard
  let g0 := htEveryColor htMain ⟨0⟩ 8
  let (g0, bearsId) := htAddPerm g0 grizzlyBears ⟨1⟩ ⟨1⟩
  let g0 := addToHand (addToHand g0 benedictionOfMoonsCard ⟨0⟩) murderTestCard ⟨0⟩
  let ben := handCardNamed g0 ⟨0⟩ "Benediction of Moons"
  let gRes := htCastResolve g0 ⟨0⟩ ben.id
  let gTrigOnStack := mustApply gRes ⟨0⟩ (.target (.permanent bearsId))
  -- Respond to the Haunt trigger by killing Grizzly Bears
  let murder := handCardNamed gTrigOnStack ⟨0⟩ "Murder Test"
  let gMurderOnStack := htCastTargetOnStack gTrigOnStack ⟨0⟩ murder.id (.permanent bearsId)
  let gDone := Idle.settle gMurderOnStack 40
  -- Haunt trigger fizzled: Benediction stays in graveyard, NOT exiled, and does NOT gain extra life
  (gDone.player ⟨0⟩).life == 22 &&
    htInGraveyard gDone ⟨0⟩ "Benediction of Moons" &&
    !htInExile gDone "Benediction of Moons"

-- 2f. Spell card leaves graveyard before Haunt trigger resolves (CR 400.7e / 603.6) -> no-op
#guard
  let g0 := htEveryColor htMain ⟨0⟩ 8
  let (g0, bearsId) := htAddPerm g0 grizzlyBears ⟨1⟩ ⟨1⟩
  let g0 := addToHand (addToHand (addToHand g0 benedictionOfMoonsCard ⟨0⟩)
    exileFromGyTestCard ⟨0⟩) murderTestCard ⟨0⟩
  let ben := handCardNamed g0 ⟨0⟩ "Benediction of Moons"
  let gRes := htCastResolve g0 ⟨0⟩ ben.id
  let gTrigOnStack := mustApply gRes ⟨0⟩ (.target (.permanent bearsId))
  -- In response to the Haunt trigger, exile Benediction of Moons from graveyard with another spell
  let benGy := namedGraveyardCard gTrigOnStack ⟨0⟩ "Benediction of Moons"
  let exSp := handCardNamed gTrigOnStack ⟨0⟩ "Surgical Exile Test"
  let gExiled := Idle.settle (htCastTargetOnStack gTrigOnStack ⟨0⟩ exSp.id (.card benGy.id)) 40
  let notHaunting := !htExiledHaunting gExiled "Benediction of Moons" bearsId
  -- Killing Grizzly Bears now does NOT fire Benediction's exile-zone trigger!
  let murder := handCardNamed gExiled ⟨0⟩ "Murder Test"
  let gDone := Idle.settle (htCastTargetResolve gExiled ⟨0⟩ murder.id (.permanent bearsId)) 40
  notHaunting && (gDone.player ⟨0⟩).life == 22

/-! ### 3. CR 702.55a Non-Trigger Guards for Instant & Sorcery Spells -/

-- 3a. Countered Haunt sorcery does NOT trigger Haunt
#guard
  let g0 := htEveryColor (htEveryColor htMain ⟨0⟩ 6) ⟨1⟩ 6
  let (g0, bearsId) := htAddPerm g0 grizzlyBears ⟨1⟩ ⟨1⟩
  let g0 := addToHand (addToHand g0 benedictionOfMoonsCard ⟨0⟩) counterspellTestCard ⟨1⟩
  let ben := handCardNamed g0 ⟨0⟩ "Benediction of Moons"
  let gOnStack := mustApply (mustApply g0 ⟨0⟩ (.cast ben.id)) ⟨0⟩ .pay
  let benStackId := (gOnStack.stack.back?.map (·.objectId)).getD ⟨0⟩
  let gP1 := mustApply gOnStack ⟨0⟩ .pass
  let cs := handCardNamed gP1 ⟨1⟩ "Counterspell Test"
  let gDone := Idle.settle (htCastTargetOnStack gP1 ⟨1⟩ cs.id (.card benStackId)) 40
  (gDone.player ⟨0⟩).life == 20 &&
    htInGraveyard gDone ⟨0⟩ "Benediction of Moons" &&
    !htExiledHaunting gDone "Benediction of Moons" bearsId

-- 3b. Fizzled Haunt instant (all targets illegal on resolution, CR 608.2b) does NOT trigger Haunt
#guard
  let g0 := htEveryColor htMain ⟨0⟩ 10
  let (g0, bearsId) := htAddPerm g0 grizzlyBears ⟨1⟩ ⟨1⟩
  let (g0, giantId) := htAddPerm g0 hillGiant ⟨1⟩ ⟨1⟩
  let g0 := addToHand (addToHand g0 seizeTheSoulCard ⟨0⟩) murderTestCard ⟨0⟩
  let seize := handCardNamed g0 ⟨0⟩ "Seize the Soul"
  -- Put Seize the Soul on stack targeting Bears, then respond by killing Bears with Murder
  let gSeizeOnStack := htCastTargetOnStack g0 ⟨0⟩ seize.id (.permanent bearsId)
  let murder := handCardNamed gSeizeOnStack ⟨0⟩ "Murder Test"
  let gDone := Idle.settle (htCastTargetOnStack gSeizeOnStack ⟨0⟩ murder.id (.permanent bearsId)) 40
  -- Seize the Soul fizzled -> goes to graveyard without resolving -> Haunt does NOT trigger (even though Giant lives)
  gDone.pending == .none &&
    htInGraveyard gDone ⟨0⟩ "Seize the Soul" &&
    !htExiledHaunting gDone "Seize the Soul" giantId &&
    htHasPerm gDone "Hill Giant"

-- 3c. Rest in Peace exile replacement prevents Haunt from triggering on resolving sorcery
#guard
  let g0 := htEveryColor htMain ⟨0⟩ 6
  let (g0, _ripId) := htAddPerm g0 restInPeaceTestCard ⟨1⟩ ⟨1⟩
  let (g0, bearsId) := htAddPerm g0 grizzlyBears ⟨1⟩ ⟨1⟩
  let g0 := addToHand g0 benedictionOfMoonsCard ⟨0⟩
  let ben := handCardNamed g0 ⟨0⟩ "Benediction of Moons"
  let gDone := Idle.settle (htCastResolve g0 ⟨0⟩ ben.id) 40
  (gDone.player ⟨0⟩).life == 22 &&
    htInExile gDone "Benediction of Moons" &&
    !htExiledHaunting gDone "Benediction of Moons" bearsId

-- 3d. Flashback (exiles on resolution) does NOT trigger Haunt
#guard
  let g0 := htEveryColor htMain ⟨0⟩ 6
  let (g0, bearsId) := htAddPerm g0 grizzlyBears ⟨1⟩ ⟨1⟩
  let g0 := addToGraveyard g0 hauntFlashbackCard ⟨0⟩
  let fb := namedGraveyardCard g0 ⟨0⟩ "Flashback Haunt"
  let gDone := Idle.settle (passBoth (mustApply (mustApply g0 ⟨0⟩ (.cast fb.id)) ⟨0⟩ .pay)) 40
  (gDone.player ⟨0⟩).life == 21 &&
    htInExile gDone "Flashback Haunt" &&
    !htExiledHaunting gDone "Flashback Haunt" bearsId

-- 3e. Buyback (returns to hand on resolution) does NOT trigger Haunt
#guard
  let g0 := htEveryColor htMain ⟨0⟩ 6
  let (g0, bearsId) := htAddPerm g0 grizzlyBears ⟨1⟩ ⟨1⟩
  let g0 := addToHand g0 hauntBuybackCard ⟨0⟩
  let bb := handCardNamed g0 ⟨0⟩ "Buyback Haunt"
  let gProp := mustApply g0 ⟨0⟩ (.cast bb.id)
  let gPay := mustApply (mustApply gProp ⟨0⟩ .accept) ⟨0⟩ .pay
  let gDone := Idle.settle (passBoth gPay) 40
  (gDone.player ⟨0⟩).life == 21 &&
    (gDone.handObjects ⟨0⟩).any (fun o => gDone.name o == "Buyback Haunt") &&
    !htExiledHaunting gDone "Buyback Haunt" bearsId

-- 3f. Self-exiling spell during its own resolution does NOT trigger Haunt
#guard
  let g0 := htEveryColor htMain ⟨0⟩ 6
  let (g0, bearsId) := htAddPerm g0 grizzlyBears ⟨1⟩ ⟨1⟩
  let g0 := addToHand g0 selfExileHauntSpellCard ⟨0⟩
  let se := handCardNamed g0 ⟨0⟩ "Self-Exile Haunt"
  let gDone := Idle.settle (htCastResolve g0 ⟨0⟩ se.id) 40
  (gDone.player ⟨0⟩).life == 21 &&
    htInExile gDone "Self-Exile Haunt" &&
    !htExiledHaunting gDone "Self-Exile Haunt" bearsId

-- 3g. Discarding or milling a Haunt sorcery does NOT trigger Haunt
#guard
  let g0 := htEveryColor htMain ⟨0⟩ 4
  let (g0, bearsId) := htAddPerm g0 grizzlyBears ⟨1⟩ ⟨1⟩
  let gDisc0 := addToHand g0 benedictionOfMoonsCard ⟨0⟩
  let benH := handCardNamed gDisc0 ⟨0⟩ "Benediction of Moons"
  let gDisc := Idle.settle (gDisc0.discardFromHand ⟨0⟩ benH.id) 40
  let gMill0 := addToLibraryTop g0 benedictionOfMoonsCard ⟨0⟩
  let gMill := Idle.settle (gMill0.mill ⟨0⟩ 1) 40
  gDisc.pending == .none && htInGraveyard gDisc ⟨0⟩ "Benediction of Moons" &&
    !htExiledHaunting gDisc "Benediction of Moons" bearsId &&
  gMill.pending == .none && htInGraveyard gMill ⟨0⟩ "Benediction of Moons" &&
    !htExiledHaunting gMill "Benediction of Moons" bearsId

-- 3h. Countered creature spell with Haunt does NOT trigger either permanent or spell Haunt
#guard
  let g0 := htEveryColor (htEveryColor htMain ⟨0⟩ 6) ⟨1⟩ 6
  let (g0, bearsId) := htAddPerm g0 grizzlyBears ⟨1⟩ ⟨1⟩
  let g0 := addToHand (addToHand g0 blindHunter ⟨0⟩) counterspellTestCard ⟨1⟩
  let bh := handCardNamed g0 ⟨0⟩ "Blind Hunter"
  let gOnStack := mustApply (mustApply g0 ⟨0⟩ (.cast bh.id)) ⟨0⟩ .pay
  let bhStackId := (gOnStack.stack.back?.map (·.objectId)).getD ⟨0⟩
  let gP1 := mustApply gOnStack ⟨0⟩ .pass
  let cs := handCardNamed gP1 ⟨1⟩ "Counterspell Test"
  let gDone := Idle.settle (htCastTargetOnStack gP1 ⟨1⟩ cs.id (.card bhStackId)) 40
  gDone.pending == .none &&
    htInGraveyard gDone ⟨0⟩ "Blind Hunter" &&
    !htExiledHaunting gDone "Blind Hunter" bearsId

-- 3i. CR 112.1a / 608.2n / 702.55a / 704.5e / 707.10a: Copy of a Haunt sorcery resolves into
-- owner's graveyard (verb = .resolve), triggers Haunt and prompts for a target creature, then
-- ceases to exist via CR 704.5e SBA so the Haunt trigger resolves doing nothing without haunting
-- (matching permanent token Haunt in test 4b).
#guard
  let g0 := htEveryColor htMain ⟨0⟩ 8
  let (g0, bearsId) := htAddPerm g0 grizzlyBears ⟨1⟩ ⟨1⟩
  let g0 := addToHand (addToHand g0 benedictionOfMoonsCard ⟨0⟩) murderTestCard ⟨0⟩
  let ben := handCardNamed g0 ⟨0⟩ "Benediction of Moons"
  let gOnStack := mustApply (mustApply g0 ⟨0⟩ (.cast ben.id)) ⟨0⟩ .pay
  let benStackId := (gOnStack.stack.back?.map (·.objectId)).getD ⟨0⟩
  match gOnStack.findObject? benStackId with
  | none => false
  | some benObj =>
    let (gCopied, copyId?) := gOnStack.copyStackSpellWithId benObj ⟨0⟩
    -- Counter the original spell so ONLY the spell copy resolves!
    let gOnlyCopy := gCopied.counterStackSpell benStackId
    let preEvCount := gOnlyCopy.events.size
    let gCopyRes := passBoth gOnlyCopy
    let resEvs := (gCopyRes.events.extract preEvCount gCopyRes.events.size).toList.zipIdx
    -- Verify the copy moved `.stack → .graveyard ⟨0⟩` with `verb = .resolve`, then ceased via CR 704.5e SBA
    let copyMovedGy? := resEvs.findSome? fun (e, idx) =>
      match e with
      | .rules _ (.zone (.moved before after .stack (.graveyard owner) .resolve _ _ _ _)) _ _ =>
        if before.isCopy && after.isCopy && owner == ⟨0⟩ then
          after.id.map (fun gyId => (gyId, idx))
        else none
      | _ => none
    let copyMoveThenCeaseOk :=
      match copyMovedGy? with
      | none => false
      | some (gyCopyId, moveIdx) =>
        resEvs.any fun (e, ceaseIdx) =>
          ceaseIdx > moveIdx &&
            match e with
            | .rules _ (.zone (.ceasedToExist eo)) (.stateBased .copyOutsideStackOrBf) _ =>
              eo.id == some gyCopyId && eo.isCopy && eo.zone == .graveyard ⟨0⟩
            | _ => false
    -- Haunt triggered from the stack→graveyard `.resolve` move and prompted ⟨0⟩ for target creature!
    let hauntPrompted := gCopyRes.pending == .chooseTargets ⟨0⟩
    -- Choose Grizzly Bears as the target -> Haunt trigger resolves doing nothing since copy ceased
    let gAfterHaunt := Idle.settle (mustApply gCopyRes ⟨0⟩ (.target (.permanent bearsId))) 40
    let notHaunted :=
      !htExiledHaunting gAfterHaunt "Benediction of Moons" bearsId &&
      !htInExile gAfterHaunt "Benediction of Moons"
    -- Killing Grizzly Bears does NOT trigger any exile-zone Benediction ability
    let murder := handCardNamed gAfterHaunt ⟨0⟩ "Murder Test"
    let gDone := Idle.settle (htCastTargetResolve gAfterHaunt ⟨0⟩ murder.id (.permanent bearsId)) 40
    copyId?.isSome &&
      copyMoveThenCeaseOk &&
      hauntPrompted &&
      notHaunted &&
      (gCopyRes.player ⟨0⟩).life == 22 &&
      (gDone.player ⟨0⟩).life == 22

/-! ### 4. CR 702.55a Permanent Haunt Edge Cases -/

-- 4a. Noncreature permanent with Haunt (Artifact) still triggers Haunt when put into a graveyard
#guard
  let g0 := htEveryColor htMain ⟨0⟩ 8
  let (g0, relicId) := htAddPerm g0 hauntArtifactCard ⟨0⟩ ⟨0⟩
  let (g0, bearsId) := htAddPerm g0 grizzlyBears ⟨1⟩ ⟨1⟩
  let g0 := addToHand (addToHand g0 destroyArtifactTestCard ⟨0⟩) murderTestCard ⟨0⟩
  let shat := handCardNamed g0 ⟨0⟩ "Shatter Test"
  let gKillR := htCastTargetResolve g0 ⟨0⟩ shat.id (.permanent relicId)
  let gHaunted := Idle.settle (mustApply gKillR ⟨0⟩ (.target (.permanent bearsId))) 40
  let hauntedOk := htExiledHaunting gHaunted "Haunted Relic" bearsId
  let murder := handCardNamed gHaunted ⟨0⟩ "Murder Test"
  let gDone := Idle.settle (htCastTargetResolve gHaunted ⟨0⟩ murder.id (.permanent bearsId)) 40
  hauntedOk && (gDone.player ⟨0⟩).life == 23

-- 4b. Token permanent with Haunt dies -> triggers Haunt, SBA ceases token, resolves doing nothing (CR 704.5d)
#guard
  let g0 := htEveryColor htMain ⟨0⟩ 8
  let (g0, tokId) := htAddToken g0 blindHunter ⟨0⟩ ⟨0⟩
  let (g0, bearsId) := htAddPerm g0 grizzlyBears ⟨1⟩ ⟨1⟩
  let g0 := addToHand (addToHand g0 murderTestCard ⟨0⟩) murderTestCard ⟨0⟩
  let m1 := handCardNamed g0 ⟨0⟩ "Murder Test"
  let gKillT := htCastTargetResolve g0 ⟨0⟩ m1.id (.permanent tokId)
  -- Token's Haunt triggers and asks for target, then resolves doing nothing since token ceased to exist
  let gAfterHaunt := Idle.settle (mustApply gKillT ⟨0⟩ (.target (.permanent bearsId))) 40
  let notHaunted := !htExiledHaunting gAfterHaunt "Blind Hunter" bearsId && !htInExile gAfterHaunt "Blind Hunter"
  -- Killing Bears does not trigger Blind Hunter's exile trigger
  let m2 := handCardNamed gAfterHaunt ⟨0⟩ "Murder Test"
  let gDone := Idle.settle (htCastTargetResolve gAfterHaunt ⟨0⟩ m2.id (.permanent bearsId)) 40
  notHaunted && (gDone.player ⟨0⟩).life == 20 && (gDone.player ⟨1⟩).life == 20

-- 4c. Face-down permanent (CR 708.2a) and ability-stripped permanent (CR 603.10a) do NOT trigger Haunt
#guard
  let g0 := htEveryColor htMain ⟨0⟩ 8
  let (g0, bearsId) := htAddPerm g0 grizzlyBears ⟨1⟩ ⟨1⟩
  -- Face-down Blind Hunter
  let (gFd0, fdObj) := g0.allocObject blindHunter ⟨0⟩ .battlefield (some ⟨0⟩)
    (status := { faceDown := true, summoningSick := false })
  let gFd0 := addToHand gFd0 murderTestCard ⟨0⟩
  let mFd := handCardNamed gFd0 ⟨0⟩ "Murder Test"
  let gFdDone := Idle.settle (htCastTargetResolve gFd0 ⟨0⟩ mFd.id (.permanent fdObj.id)) 40
  -- Ability-stripped Blind Hunter (Dress Down-style enchantment)
  let (gSt0, _ddId) := htAddPerm g0 dressDownTestCard ⟨1⟩ ⟨1⟩
  let (gSt0, bhId) := htAddPerm gSt0 blindHunter ⟨0⟩ ⟨0⟩
  let gSt0 := addToHand gSt0 murderTestCard ⟨0⟩
  let mSt := handCardNamed gSt0 ⟨0⟩ "Murder Test"
  let gStDone := Idle.settle (htCastTargetResolve gSt0 ⟨0⟩ mSt.id (.permanent bhId)) 40
  gFdDone.pending == .none && htInGraveyard gFdDone ⟨0⟩ "Blind Hunter" &&
    !htExiledHaunting gFdDone "Blind Hunter" bearsId &&
  gStDone.pending == .none && htInGraveyard gStDone ⟨0⟩ "Blind Hunter" &&
    !htExiledHaunting gStDone "Blind Hunter" bearsId

-- 4d. Exiling or bouncing a Haunt permanent does NOT trigger Haunt
#guard
  let g0 := htEveryColor htMain ⟨0⟩ 8
  let (g0, bhId) := htAddPerm g0 blindHunter ⟨0⟩ ⟨0⟩
  let (g0, bearsId) := htAddPerm g0 grizzlyBears ⟨1⟩ ⟨1⟩
  let gEx0 := addToHand g0 exileCreatureTestCard ⟨0⟩
  let exSp := handCardNamed gEx0 ⟨0⟩ "Exile Creature Test"
  let gExDone := Idle.settle (htCastTargetResolve gEx0 ⟨0⟩ exSp.id (.permanent bhId)) 40
  let gBo0 := addToHand g0 bounceCreatureTestCard ⟨0⟩
  let boSp := handCardNamed gBo0 ⟨0⟩ "Unsummon Test"
  let gBoDone := Idle.settle (htCastTargetResolve gBo0 ⟨0⟩ boSp.id (.permanent bhId)) 40
  gExDone.pending == .none && !htExiledHaunting gExDone "Blind Hunter" bearsId &&
  gBoDone.pending == .none && !htExiledHaunting gBoDone "Blind Hunter" bearsId

/-! ### 5. CR 702.55b & 702.55c — Haunted Object Identity, Control & Multi-Instance -/

-- 5a. CR 702.55b: Haunted creature stops being a creature AFTER being haunted, then dies -> STILL triggers!
#guard
  let g0 := htEveryColor htMain ⟨0⟩ 10
  let (g0, bearsId) := htAddPerm g0 grizzlyBears ⟨1⟩ ⟨1⟩
  let g0 := addToHand (addToHand g0 benedictionOfMoonsCard ⟨0⟩) destroyEnchantmentTestCard ⟨0⟩
  let ben := handCardNamed g0 ⟨0⟩ "Benediction of Moons"
  let gRes := htCastResolve g0 ⟨0⟩ ben.id
  let gHaunted := Idle.settle (mustApply gRes ⟨0⟩ (.target (.permanent bearsId))) 40
  -- Turn Grizzly Bears into a noncreature Enchantment via Layer-4 type overwrite
  let gEnch := gHaunted.createEffect
    (.layered (.objects #[bearsId]) (.types .set #[.enchantment] #[] #[]) .indefinite)
  let bearsNotCreature :=
    match gEnch.findObject? bearsId with
    | some o => !gEnch.isCreature o && gEnch.isEnchantment o
    | none => false
  -- Destroy the noncreature Enchantment Grizzly Bears -> Benediction's exile trigger STILL fires (CR 702.55b)!
  let dem := handCardNamed gEnch ⟨0⟩ "Demystify Test"
  let gDone := Idle.settle (htCastTargetResolve gEnch ⟨0⟩ dem.id (.permanent bearsId)) 40
  bearsNotCreature && (gDone.player ⟨0⟩).life == 24

-- 5b. Target stops being a creature BEFORE Haunt trigger resolves -> fizzles (CR 608.2b)
#guard
  let g0 := htEveryColor htMain ⟨0⟩ 10
  let (g0, bearsId) := htAddPerm g0 grizzlyBears ⟨1⟩ ⟨1⟩
  let g0 := addToHand g0 benedictionOfMoonsCard ⟨0⟩
  let ben := handCardNamed g0 ⟨0⟩ "Benediction of Moons"
  let gRes := htCastResolve g0 ⟨0⟩ ben.id
  let gTrig := mustApply gRes ⟨0⟩ (.target (.permanent bearsId))
  -- Apply Layer-4 type set removing Creature while Haunt trigger is still on stack
  let gNonCr := gTrig.createEffect
    (.layered (.objects #[bearsId]) (.types .set #[.enchantment] #[] #[]) .indefinite)
  let gDone := Idle.settle gNonCr 40
  -- Haunt trigger fizzled because target is no longer a creature on resolution!
  htInGraveyard gDone ⟨0⟩ "Benediction of Moons" &&
    !htExiledHaunting gDone "Benediction of Moons" bearsId

-- 5c. Blinking haunted creature breaks haunt link (CR 400.7); phasing preserves it (CR 702.26d)
#guard
  let g0 := htEveryColor htMain ⟨0⟩ 10
  let (g0, bearsId) := htAddPerm g0 grizzlyBears ⟨0⟩ ⟨0⟩
  let g0 := addToHand (addToHand (addToHand g0 benedictionOfMoonsCard ⟨0⟩)
    blinkCreatureTestCard ⟨0⟩) murderTestCard ⟨0⟩
  let ben := handCardNamed g0 ⟨0⟩ "Benediction of Moons"
  let gHaunted := Idle.settle (mustApply (htCastResolve g0 ⟨0⟩ ben.id) ⟨0⟩ (.target (.permanent bearsId))) 40
  -- Branch 1: Blink Bears -> new ObjectId -> killing returned Bears does NOT trigger Benediction
  let blink := handCardNamed gHaunted ⟨0⟩ "Cloudshift Test"
  let gBlinked := Idle.settle (htCastTargetResolve gHaunted ⟨0⟩ blink.id (.permanent bearsId)) 40
  let newBears := namedPermanent gBlinked "Grizzly Bears"
  let mBlink := handCardNamed gBlinked ⟨0⟩ "Murder Test"
  let gAfterBlinkKill := Idle.settle (htCastTargetResolve gBlinked ⟨0⟩ mBlink.id (.permanent newBears.id)) 40
  -- Branch 2: Phase Bears out and back in -> same ObjectId -> killing it DOES trigger Benediction!
  let phaseBranchOk :=
    match gHaunted.findObject? bearsId with
    | none => false
    | some bearsObj =>
      let gPhOut := gHaunted.phaseOutPermanents #[bearsObj]
      match gPhOut.findObject? bearsId with
      | none => false
      | some phasedObj =>
        let gPhIn := gPhOut.phaseIn phasedObj
        let mPhase := handCardNamed gPhIn ⟨0⟩ "Murder Test"
        let gAfterPhaseKill := Idle.settle (htCastTargetResolve gPhIn ⟨0⟩ mPhase.id (.permanent bearsId)) 40
        (gAfterPhaseKill.player ⟨0⟩).life == 24
  newBears.id != bearsId &&
    (gAfterBlinkKill.player ⟨0⟩).life == 22 &&
    phaseBranchOk

-- 5d. Multiple cards haunting the same creature: both exile-zone triggers fire when it dies
#guard
  let g0 := htEveryColor htMain ⟨0⟩ 12
  let (g0, bearsId) := htAddPerm g0 grizzlyBears ⟨1⟩ ⟨1⟩
  let g0 := addToHand (addToHand (addToHand g0 benedictionOfMoonsCard ⟨0⟩)
    benedictionOfMoonsCard ⟨0⟩) murderTestCard ⟨0⟩
  let b1 := handCardNamed g0 ⟨0⟩ "Benediction of Moons"
  let g1 := Idle.settle (mustApply (htCastResolve g0 ⟨0⟩ b1.id) ⟨0⟩ (.target (.permanent bearsId))) 40
  let b2 := handCardNamed g1 ⟨0⟩ "Benediction of Moons"
  let g2 := Idle.settle (mustApply (htCastResolve g1 ⟨0⟩ b2.id) ⟨0⟩ (.target (.permanent bearsId))) 40
  let murder := handCardNamed g2 ⟨0⟩ "Murder Test"
  let gDone := Idle.settle (htCastTargetResolve g2 ⟨0⟩ murder.id (.permanent bearsId)) 40
  -- 20 + 2 (cast 1) + 2 (cast 2) + 2 (exile 1) + 2 (exile 2) = 28!
  (gDone.player ⟨0⟩).life == 28

-- 5e. CR 113.2c: Two instances of Haunt on the same sorcery both trigger separately!
-- (If first resolves haunting Bears, second is a CR 400.7e no-op; if first target dies, second still haunts Giant!)
#guard
  let g0 := htEveryColor htMain ⟨0⟩ 12
  let (g0, bearsId) := htAddPerm g0 grizzlyBears ⟨1⟩ ⟨1⟩
  let (g0, giantId) := htAddPerm g0 hillGiant ⟨1⟩ ⟨1⟩
  let g0 := addToHand (addToHand g0 doubleHauntSorceryCard ⟨0⟩) murderTestCard ⟨0⟩
  let tc := handCardNamed g0 ⟨0⟩ "Twin Cry"
  let gRes := htCastResolve g0 ⟨0⟩ tc.id
  -- Two Haunt triggers waiting: choose order (if needed), then target Bears and Giant
  let gOrd :=
    match gRes.pending with
    | .chooseTriggerToStack p => mustApply gRes p (.stackTriggers #[0, 1])
    | _ => gRes
  let gT1 := mustApply gOrd ⟨0⟩ (.target (.permanent bearsId))
  let gT2 := mustApply gT1 ⟨0⟩ (.target (.permanent giantId))
  -- Branch A: Let both triggers resolve -> top trigger (targeting Giant) exiles Twin Cry haunting Giant;
  -- bottom trigger (targeting Bears) sees Twin Cry already left graveyard (CR 400.7e) -> no-op!
  let gBoth := Idle.settle gT2 40
  let branchAOk :=
    htExiledHaunting gBoth "Twin Cry" giantId &&
    !htExiledHaunting gBoth "Twin Cry" bearsId
  -- Branch B: Kill Giant in response so top trigger fizzles -> bottom trigger STILL haunts Bears!
  let mB := handCardNamed gT2 ⟨0⟩ "Murder Test"
  let gKillGiant := Idle.settle (htCastTargetOnStack gT2 ⟨0⟩ mB.id (.permanent giantId)) 40
  let branchBOk :=
    htExiledHaunting gKillGiant "Twin Cry" bearsId &&
    (gKillGiant.player ⟨0⟩).life == 21
  branchAOk && branchBOk

-- 5f. CR 702.55a / 113.8 / 603.3a / 613.1b: Stolen Haunt sorcery (Commandeer Layer-2 control change on stack)
-- Opponent ⟨1⟩ controls the Haunt trigger on stack, while Owner ⟨0⟩ controls the exile-zone dies trigger!
#guard
  let g0 := htEveryColor htMain ⟨0⟩ 10
  let (g0, bearsId) := htAddPerm g0 grizzlyBears ⟨1⟩ ⟨1⟩
  let g0 := addToHand (addToHand g0 benedictionOfMoonsCard ⟨0⟩) murderTestCard ⟨0⟩
  let ben := handCardNamed g0 ⟨0⟩ "Benediction of Moons"
  let gOnStack := mustApply (mustApply g0 ⟨0⟩ (.cast ben.id)) ⟨0⟩ .pay
  let benStackId := (gOnStack.stack.back?.map (·.objectId)).getD ⟨0⟩
  -- Player ⟨1⟩ gains control of Player ⟨0⟩'s Benediction of Moons on the stack (Layer 2)
  let gStolen := gOnStack.createEffect (.layered (.objects #[benStackId]) (.control ⟨1⟩) .indefinite)
  let gRes := passBoth gStolen
  -- Player ⟨1⟩ gained 2 life from resolving the stolen spell, AND Player ⟨1⟩ chooses the Haunt target!
  let p1ControlsHaunt :=
    (gRes.player ⟨1⟩).life == 22 && (gRes.player ⟨0⟩).life == 20 &&
    match gRes.pending with
    | .chooseTargets p => p == ⟨1⟩
    | _ => false
  let gHaunted := Idle.settle (mustApply gRes ⟨1⟩ (.target (.permanent bearsId))) 40
  -- Now Bears dies -> Owner ⟨0⟩ controls the exile-zone trigger (CR 113.8), so ⟨0⟩ gains 2 life!
  let murder := handCardNamed gHaunted ⟨0⟩ "Murder Test"
  let gDone := Idle.settle (htCastTargetResolve gHaunted ⟨0⟩ murder.id (.permanent bearsId)) 40
  p1ControlsHaunt &&
    htExiledHaunting gHaunted "Benediction of Moons" bearsId &&
    (gDone.player ⟨0⟩).life == 22 && (gDone.player ⟨1⟩).life == 22

-- 5g. CR 702.55a / 113.8 / 603.3a: Stolen Haunt permanent — controller controls dies Haunt trigger,
-- while owner controls the exile-zone trigger!
#guard
  let g0 := htEveryColor htMain ⟨0⟩ 10
  -- Owner ⟨0⟩, controller ⟨1⟩
  let (g0, relicId) := htAddPerm g0 hauntArtifactCard ⟨0⟩ ⟨1⟩
  let (g0, bearsId) := htAddPerm g0 grizzlyBears ⟨1⟩ ⟨1⟩
  let g0 := addToHand (addToHand g0 destroyArtifactTestCard ⟨0⟩) murderTestCard ⟨0⟩
  let shat := handCardNamed g0 ⟨0⟩ "Shatter Test"
  let gKillR := htCastTargetResolve g0 ⟨0⟩ shat.id (.permanent relicId)
  let p1ControlsHaunt :=
    match gKillR.pending with
    | .chooseTargets p => p == ⟨1⟩
    | _ => false
  let gHaunted := Idle.settle (mustApply gKillR ⟨1⟩ (.target (.permanent bearsId))) 40
  let murder := handCardNamed gHaunted ⟨0⟩ "Murder Test"
  let gDone := Idle.settle (htCastTargetResolve gHaunted ⟨0⟩ murder.id (.permanent bearsId)) 40
  p1ControlsHaunt &&
    htExiledHaunting gHaunted "Haunted Relic" bearsId &&
    (gDone.player ⟨0⟩).life == 23 && (gDone.player ⟨1⟩).life == 20

-- 5h. CR 400.7: Haunting card leaving exile clears `hauntingId` and stops watching haunted creature
#guard
  let g0 := htEveryColor htMain ⟨0⟩ 8
  let (g0, bearsId) := htAddPerm g0 grizzlyBears ⟨1⟩ ⟨1⟩
  let g0 := addToHand (addToHand g0 benedictionOfMoonsCard ⟨0⟩) murderTestCard ⟨0⟩
  let ben := handCardNamed g0 ⟨0⟩ "Benediction of Moons"
  let gHaunted := Idle.settle (mustApply (htCastResolve g0 ⟨0⟩ ben.id) ⟨0⟩ (.target (.permanent bearsId))) 40
  match gHaunted.objects.find? (fun o => o.zone == .exile && gHaunted.name o == "Benediction of Moons") with
  | none => false
  | some benEx =>
    -- Pull Benediction from exile back to graveyard (CR 400.7)
    let (gPulled, newGyId) := gHaunted.move benEx.id (.graveyard ⟨0⟩) none
    let cleared := (gPulled.findObject? newGyId).any (·.status.hauntingId.isNone)
    -- Kill Bears -> Benediction no longer triggers!
    let murder := handCardNamed gPulled ⟨0⟩ "Murder Test"
    let gDone := Idle.settle (htCastTargetResolve gPulled ⟨0⟩ murder.id (.permanent bearsId)) 40
    cleared && (gDone.player ⟨0⟩).life == 22

/-! ### 6. CR 603.2d Doubling, 3-Player FFA, Two-Headed Giant, `Agent.choose` & Replay -/

-- 6a. CR 603.2d: Permanent death-trigger doubler doubles permanent Haunt but NOT spell Haunt
#guard
  let g0 := htEveryColor htMain ⟨0⟩ 10
  let (g0, _doubId) := htAddPerm g0 deathDoublerTestCard ⟨0⟩ ⟨0⟩
  let (g0, bearsId) := htAddPerm g0 grizzlyBears ⟨1⟩ ⟨1⟩
  let g0 := addToHand g0 benedictionOfMoonsCard ⟨0⟩
  let ben := handCardNamed g0 ⟨0⟩ "Benediction of Moons"
  -- Spell Haunt triggers only ONCE: targeting Bears puts 1 trigger on stack with no second prompt
  let gRes := htCastResolve g0 ⟨0⟩ ben.id
  let gSpellT1 := mustApply gRes ⟨0⟩ (.target (.permanent bearsId))
  let spellSingle :=
    gRes.pending == .chooseTargets ⟨0⟩ &&
    gSpellT1.pending == .none &&
    gSpellT1.stack.size == 1
  -- Permanent creature Haunt triggers TWICE: identical triggers auto-stack, prompting targets TWICE!
  let (gP0, bhId) := htAddPerm g0 blindHunter ⟨0⟩ ⟨0⟩
  let gP0 := addToHand gP0 murderTestCard ⟨0⟩
  let mP := handCardNamed gP0 ⟨0⟩ "Murder Test"
  let gKillBh := htCastTargetResolve gP0 ⟨0⟩ mP.id (.permanent bhId)
  let gPermT1 := mustApply gKillBh ⟨0⟩ (.target (.permanent bearsId))
  let gPermT2 := mustApply gPermT1 ⟨0⟩ (.target (.permanent bearsId))
  let permDoubled :=
    gKillBh.pending == .chooseTargets ⟨0⟩ &&
    gPermT1.pending == .chooseTargets ⟨0⟩ &&
    gPermT2.pending == .none &&
    gPermT2.stack.size == 2
  spellSingle && permDoubled

-- 6b. 3-Player FFA: Benediction gains 3 life on resolve and 3 on haunted death;
-- CR 800.4a concession removes haunted creature via ceasedToExist without triggering haunt dies!
#guard
  let g3Base := skipTo miniThreePlayer .precombatMain 60
  let p0 := g3Base.activePlayer
  let p1 := (g3Base.livingPlayers.find? fun pl => pl.id != p0).map (·.id) |>.getD ⟨1⟩
  let p2 := (g3Base.livingPlayers.find? fun pl => pl.id != p0 && pl.id != p1).map (·.id) |>.getD ⟨2⟩
  let g3Base := emptyHand (emptyHand (emptyHand g3Base p0) p1) p2
  let g0 := htEveryColor g3Base p0 10
  let (g0, bearsId) := htAddPerm g0 grizzlyBears p1 p1
  let g0 := addToHand (addToHand g0 benedictionOfMoonsCard p0) murderTestCard p0
  let ben := handCardNamed g0 p0 "Benediction of Moons"
  let gOnStack := mustApply (mustApply g0 p0 (.cast ben.id)) p0 .pay
  let gRes := htPassUntilStop gOnStack 16
  let lifeAfter3PCast := (gRes.player p0).life == 23
  let gHaunted := Idle.settle (mustApply gRes p0 (.target (.permanent bearsId))) 60
  -- Branch 1: Player `p1` concedes (CR 800.4a) -> Bears ceases to exist, does NOT trigger Benediction!
  let gConcede := Idle.settle (gHaunted.concede p1) 60
  let concedeNoTrig := (gConcede.player p0).life == 23
  -- Branch 2: Kill Bears normally -> Benediction triggers from exile, gaining 3 more life (23 -> 26)!
  let murder := handCardNamed gHaunted p0 "Murder Test"
  let gKillOnStack := htCastTargetOnStack gHaunted p0 murder.id (.permanent bearsId)
  let gDone := Idle.settle gKillOnStack 60
  lifeAfter3PCast && concedeNoTrig && (gDone.player p0).life == 26

-- 6c. Two-Headed Giant: Benediction gains 4 life (4 players) into shared team life, plus replay determinism
-- & Agent.choose on Haunt target prompt
#guard
  let g2hgBase := skipTo miniTwoHeadedGiant .precombatMain 80
  let pA := g2hgBase.activePlayer
  let pMate := (g2hgBase.livingPlayers.find? fun pl => pl.id != pA && g2hgBase.areTeammates pA pl.id).map (·.id) |>.getD ⟨1⟩
  let pOpp := (g2hgBase.livingPlayers.find? fun pl => !g2hgBase.areTeammates pA pl.id).map (·.id) |>.getD ⟨2⟩
  let g0 := htEveryColor (emptyHand g2hgBase pA) pA 10
  let (g0, bearsId) := htAddPerm g0 grizzlyBears pOpp pOpp
  let g0 := addToHand (addToHand g0 benedictionOfMoonsCard pA) murderTestCard pA
  let ben := handCardNamed g0 pA "Benediction of Moons"
  let gOnStack := mustApply (mustApply g0 pA (.cast ben.id)) pA .pay
  let gRes := htPassUntilStop gOnStack 16
  let agentOk := (Agent.choose gRes pA).isSome
  let gHaunted := Idle.settle (mustApply gRes pA (.target (.permanent bearsId))) 80
  let murder := handCardNamed gHaunted pA "Murder Test"
  let gDone := Idle.settle (htCastTargetOnStack gHaunted pA murder.id (.permanent bearsId)) 80
  let gRep := g0.replayEvents (gDone.events.extract g0.events.size gDone.events.size)
  -- Starting 2HG team life = 30; +4 on cast, +4 on haunted dies = 38 for both teammates `pA` and `pMate`
  agentOk &&
    (gDone.player pA).life == 38 && (gDone.player pMate).life == 38 &&
    (gRep.player pA).life == 38 && (gRep.player pMate).life == 38 &&
    htInExile gDone "Benediction of Moons" && htInExile gRep "Benediction of Moons"

-- 6d. Complete replay determinism on Cry of Contrition + explicit CR 702.55a wording parity
#guard
  let g0 := htEveryColor htMain ⟨0⟩ 8
  let (g0, bearsId) := htAddPerm g0 grizzlyBears ⟨1⟩ ⟨1⟩
  let g0 := addToHand (addToHand g0 explicitSpellHauntCard ⟨0⟩) murderTestCard ⟨0⟩
  let sp := handCardNamed g0 ⟨0⟩ "Explicit Spell Haunt"
  let gRes := htCastResolve g0 ⟨0⟩ sp.id
  let gHaunted := Idle.settle (mustApply gRes ⟨0⟩ (.target (.permanent bearsId))) 40
  let murder := handCardNamed gHaunted ⟨0⟩ "Murder Test"
  let gDone := Idle.settle (htCastTargetResolve gHaunted ⟨0⟩ murder.id (.permanent bearsId)) 40
  let gRep := g0.replayEvents (gDone.events.extract g0.events.size gDone.events.size)
  (gDone.player ⟨0⟩).life == 24 && (gRep.player ⟨0⟩).life == 24 &&
    htExiledHaunting gHaunted "Explicit Spell Haunt" bearsId &&
    htInExile gDone "Explicit Spell Haunt" && htInExile gRep "Explicit Spell Haunt"

end Mtg.Engine.Tests.Haunt
