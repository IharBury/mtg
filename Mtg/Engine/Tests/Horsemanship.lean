import Mtg.Engine.Catalog
import Mtg.Engine.Game
import Mtg.Engine.Tests.Common

/-!
# Horsemanship (CR 702.31)

End-to-end parser, canonical `ToOracle` round-trip, and runtime gameplay tests
covering every subrule of CR 702.31 (`702.31a–c`):
- Parser, AST, `MechanicKeyword.horsemanship`, `KeywordTag`, `KeywordAbility.isCumulative`,
  `KeywordAbility.expand`, `KeywordAbility.displayOrder`, `HasTextChange` identity,
  negative parse guards, and `renderFullOracle` structural `BEq CardDef` round-trips
  across standalone, inline, duplicate, static/tribal/temporary/indefinite grant,
  Equipment/Aura, token, mechanic-label (`Max speed —`, `Solved —`, `∞ —`), Backup,
  keyword-predicate (`with` / `without horsemanship`), `loseKeywords`, `cantHaveKeywords`,
  and shared-keyword Oracle forms
- CR 702.31a–b core evasion semantics: creatures with horsemanship can't be blocked by
  creatures without horsemanship (including Flying, Reach, Shadow, Fear, Intimidate, Skulk,
  and artifact blockers), can be blocked by creatures with horsemanship, and can block
  creatures with or without horsemanship (while still obeying Flying, Shadow, Intimidate,
  Fear, Skulk, and Protection when blocking), plus face-down Morph/Manifest masking (CR 708.2a)
- CR 702.31c redundancy (multiple printed/granted instances collapse to one when merged in
  Layer 6, behave identically to a single instance, and are removed cleanly together)
- CR 509 Declare Blockers Step enforcement (`declareBlockers`, CR 509.1c `"must be blocked if
  able"` with `optimalMustBlockAssignments`, CR 509.1h already-blocked permanence after gaining
  or losing horsemanship or turning face up, combined Flying/Menace/Shadow/Intimidate/Skulk/
  Protection evasions, attacking planeswalkers, and Two-Headed Giant CR 810.7 joint blocking)
- CR 613 Layers 1a, 3, and 6: clones/copies (CR 707), Layer 3 text-change immunity (CR 612.2),
  Layer 6 grants (global & tribal statics, Equipment, Aura, Emblem, `Max speed —`, `Solved —`,
  `∞ —`, Backup, temporary & indefinite spell grants + cleanup expiry, tokens, shared keywords),
  Layer 6 removals (`loseKeywords`, `loseAllAbilities`), CR 613.7a timestamps, CR 101.2
  `cantHaveKeywords`, CR 613.8 Layer 6 dependencies, and keyword-predicate queries (on and off
  battlefield, including `"each creature without horsemanship"`)
- `Game.replayEvents` determinism
-/

namespace Mtg.Engine.Tests

open Mtg.Engine
open Mtg.Engine.Catalog

private def hmMain : Game :=
  emptyHand (emptyHand (skipTo started .precombatMain 40) ⟨0⟩) ⟨1⟩

private def hmEveryColor (g : Game) (p : PlayerId) (n : Nat) : Game :=
  [Color.white, .blue, .black, .red, .green].foldl (fun acc c => withMana acc p c n) g

private def hmRoundtripOk (c : CardDef) : Bool :=
  c.modellingError?.isNone &&
    match parseOracleCard c.renderFullOracle with
    | .ok c2 => c2 == c
    | .error _ => false

/-- Advance from precombat main (player `0` active) into declare blockers with `attackerIds`
attacking `defender` (or `pwId?` if attacking a planeswalker). -/
private def hmAttackIntoBlockers (g : Game) (attackerIds : Array ObjectId)
    (defender : PlayerId := ⟨1⟩) (pwId? : Option ObjectId := none) : Game :=
  let g1 := skipToPending g .declareAttackers 40
  let p := g1.activePlayer
  let act : Action :=
    match pwId? with
    | some pwId => .declareAttackers attackerIds (planeswalkers := attackerIds.map (fun _ => some pwId))
    | none => .declareAttackers attackerIds (defender := some defender)
  let g2 := mustApply g1 p act
  skipToPending g2 .declareBlockers 40

/-- Advance through combat damage to postcombat main after declaring blockers. -/
private def hmFinishCombat (g : Game) (blocks : Array (ObjectId × ObjectId)) : Game :=
  let bp := g.currentBlockersPlayer
  let g1 := mustApply g bp (.declareBlockers blocks)
  skipTo g1 .postcombatMain 120

private def hmNextMainOf (g : Game) (p : PlayerId) : Game :=
  let rec go (g : Game) (left : Bool) : Nat → Game
    | 0 => panic! "hmNextMainOf fuel exhausted"
    | n + 1 =>
      if left && g.step == .precombatMain && g.activePlayer == p &&
          g.stack.isEmpty && g.pending == .none then g
      else
        let left' := left || g.step != .precombatMain || g.activePlayer != p
        go (applyIdle g) left' n
  go g false 240

private def hmIsErr {ε α : Type} : Except ε α → Bool
  | .error _ => true
  | .ok _ => false

private def hmIsOk {ε α : Type} : Except ε α → Bool
  | .ok _ => true
  | .error _ => false

/-! ### 1. Parser, Structural AST & Canonical `ToOracle` Round-Trip -/

private def hmShuCavalry : CardDef :=
  fromOracle [
    "Shu Cavalry Test", "{2}{W}", "Creature — Human Soldier", "2/2",
    "Horsemanship (This creature can't be blocked except by creatures with horsemanship.)"
  ]

private def hmWeiInfantry : CardDef :=
  fromOracle [
    "Wei Infantry Test", "{1}{B}", "Creature — Human Soldier", "2/1",
    "Horsemanship"
  ]

private def hmLuBu : CardDef :=
  fromOracle [
    "Lu Bu Rider Test", "{5}{R}", "Legendary Creature — Human Soldier Warrior", "4/3",
    "Haste, horsemanship"
  ]

private def hmFlyingRider : CardDef :=
  fromOracle [
    "Sky Cavalry Test", "{2}{U}", "Creature — Human Soldier", "2/2",
    "Flying, horsemanship"
  ]

private def hmTrampleRider : CardDef :=
  fromOracle [
    "Warhorse Charger Test", "{2}{G}", "Creature — Human Warrior", "3/3",
    "Horsemanship, trample"
  ]

private def hmDuplicate : CardDef :=
  fromOracle [
    "Double Rider Test", "{2}{W}", "Creature — Human Knight", "2/2",
    "Horsemanship, horsemanship"
  ]

private def hmArtifactRider : CardDef :=
  fromOracle [
    "Clockwork Steed Test", "{3}", "Artifact Creature — Horse", "2/2",
    "Horsemanship"
  ]

private def hmMorphRider : CardDef :=
  fromOracle [
    "Veiled Rider Test", "{2}{U}", "Creature — Human Soldier", "3/2",
    "Horsemanship",
    "Morph {1}{U}"
  ]

private def hmSunQuanLord : CardDef :=
  fromOracle [
    "Sun Quan Banner Test", "{4}{U}{U}", "Legendary Creature — Human Soldier", "4/4",
    "Creatures you control have horsemanship."
  ]

private def hmHeraldKnights : CardDef :=
  fromOracle [
    "Herald of Hoofbeats Test", "{3}{U}", "Creature — Human Knight", "3/3",
    "Other Knights you control have horsemanship."
  ]

private def hmEquipSaddle : CardDef :=
  fromOracle [
    "War Saddle Test", "{2}", "Artifact — Equipment",
    "Equipped creature has horsemanship.",
    "Equip {2}"
  ]

private def hmAuraSteed : CardDef :=
  fromOracle [
    "Spectral Steed Test", "{1}{W}", "Enchantment — Aura",
    "Enchant creature",
    "Enchanted creature has horsemanship."
  ]

private def hmGrantSpell : CardDef :=
  fromOracle [
    "Mount Up Test", "{W}", "Instant",
    "Target creature gains horsemanship until end of turn."
  ]

private def hmRidingRedHare : CardDef :=
  fromOracle [
    "Riding Red Hare Test", "{2}{W}", "Sorcery",
    "Target creature gets +3/+3 and gains horsemanship until end of turn."
  ]

private def hmRidingDiluHorse : CardDef :=
  fromOracle [
    "Riding the Dilu Horse Test", "{2}{G}", "Sorcery",
    "Target creature gets +2/+2 and gains horsemanship. (This effect lasts indefinitely.)"
  ]

private def hmTeamGrantSpell : CardDef :=
  fromOracle [
    "Cavalry Charge Test", "{2}{W}", "Sorcery",
    "Creatures you control gain horsemanship until end of turn."
  ]

private def hmTokenSpell : CardDef :=
  fromOracle [
    "Call Cavalry Test", "{2}{W}", "Sorcery",
    "Create a 2/2 white Knight creature token with horsemanship."
  ]

private def hmMaxSpeedCard : CardDef :=
  fromOracle [
    "Speed Rider Test", "{2}{R}", "Creature — Human Pilot", "3/2",
    "Start your engines!",
    "Max speed — This creature has horsemanship."
  ]

private def hmSolvedCase : CardDef :=
  fromOracle [
    "Case of the Golden Bridle Test", "{1}{W}", "Enchantment — Case",
    "To solve — You control a creature.",
    "Solved — Creatures you control have horsemanship."
  ]

private def hmInfinityCard : CardDef :=
  fromOracle [
    "Infinity Rider Test", "{2}{U}", "Creature — Mutant", "3/2",
    "∞ — This creature has horsemanship."
  ]

private def hmBackupCard : CardDef :=
  fromOracle [
    "Backup Rider Test", "{2}{W}", "Creature — Human Knight", "2/2",
    "Backup 1",
    "Horsemanship"
  ]

private def hmCloneCard : CardDef :=
  fromOracle [
    "Rider Clone Test", "{3}{U}", "Creature — Shapeshifter", "0/0",
    "You may have Rider Clone Test enter as a copy of any creature on the battlefield."
  ]

private def hmPredicateLord : CardDef :=
  fromOracle [
    "Cavalry Marshal Test", "{2}{W}", "Creature — Human Soldier", "2/2",
    "Creatures with horsemanship get +1/+1."
  ]

private def hmPredicateDepGrant : CardDef :=
  fromOracle [
    "Cavalry Blessing Test", "{2}{W}", "Enchantment",
    "Creatures with horsemanship have lifelink."
  ]

private def hmPredicateKill : CardDef :=
  fromOracle [
    "Unhorsing Strike Test", "{1}{W}", "Instant",
    "Destroy target creature with horsemanship."
  ]

private def hmWithoutBlockRule : CardDef :=
  fromOracle [
    "Mounted Guard Only Test", "{2}{W}", "Enchantment",
    "Creatures without horsemanship can't block."
  ]

private def hmRollingEarthquake : CardDef :=
  fromOracle [
    "Rolling Quake Test", "{X}{R}", "Sorcery",
    "Rolling Quake Test deals X damage to each creature without horsemanship and each player."
  ]

private def hmLoseSpell : CardDef :=
  fromOracle [
    "Dismount Test", "{W}", "Instant",
    "Target creature loses horsemanship until end of turn."
  ]

private def hmLoseAllSpell : CardDef :=
  fromOracle [
    "Humble Rider Test", "{1}{U}", "Instant",
    "Target creature loses all abilities until end of turn."
  ]

private def hmCantHaveRule : CardDef :=
  fromOracle [
    "Caltrops Field Test", "{1}{W}", "Enchantment",
    "Creatures your opponents control can't have horsemanship."
  ]

private def hmCantHaveSpell : CardDef :=
  fromOracle [
    "Snare Mounts Test", "{1}{W}", "Instant",
    "Creatures your opponents control lose horsemanship and can't have horsemanship until end of turn."
  ]

private def hmShareKeywords : CardDef :=
  fromOracle [
    "Concerted Cavalry Test", "{2}{W}{W}", "Enchantment",
    "At the beginning of each upkeep, creatures you control gain flying until end of turn if a creature you control has flying. The same is true for horsemanship and trample."
  ]

-- Test creatures for blocking matrices and combined evasions
private def hmBlkVanillaW : CardDef :=
  fromOracle ["Foot Soldier W Test", "{1}{W}", "Creature — Human Soldier", "2/2"]
private def hmBlkVanillaG : CardDef :=
  fromOracle ["Foot Soldier G Test", "{1}{G}", "Creature — Elf Warrior", "2/2"]
private def hmBlkKnightW : CardDef :=
  fromOracle ["Foot Knight W Test", "{1}{W}", "Creature — Human Knight", "2/2"]
private def hmBlkColorless : CardDef :=
  fromOracle ["Colorless Foot Test", "{2}", "Creature — Eldrazi", "2/2"]
private def hmBlkArtifact : CardDef :=
  fromOracle ["Iron Foot Test", "{2}", "Artifact Creature — Construct", "2/2"]
private def hmBlkFlying : CardDef :=
  fromOracle ["Sky Guard Test", "{1}{U}", "Creature — Bird", "2/2", "Flying"]
private def hmBlkReach : CardDef :=
  fromOracle ["Archer Guard Test", "{1}{G}", "Creature — Elf Archer", "2/2", "Reach"]
private def hmBlkShadow : CardDef :=
  fromOracle ["Shadow Guard Test", "{1}{B}", "Creature — Dauthi", "2/2", "Shadow"]
private def hmBlkFear : CardDef :=
  fromOracle ["Fear Guard Test", "{1}{B}", "Creature — Zombie", "2/2", "Fear"]
private def hmBlkIntimidate : CardDef :=
  fromOracle ["Intimidate Guard Test", "{1}{R}", "Creature — Vampire", "2/2", "Intimidate"]
private def hmBlkSkulk : CardDef :=
  fromOracle ["Skulk Guard Test", "{1}{U}", "Creature — Rogue", "1/1", "Skulk"]
private def hmBlkFlyRider : CardDef :=
  fromOracle ["Pegasus Rider Test", "{2}{W}", "Creature — Human Knight", "2/2", "Flying, horsemanship"]
private def hmBlkReachRider : CardDef :=
  fromOracle ["Mounted Archer Test", "{2}{G}", "Creature — Human Archer", "2/2", "Reach, horsemanship"]
private def hmBlkShadowRider : CardDef :=
  fromOracle ["Shadow Rider Test", "{2}{B}", "Creature — Dauthi Knight", "2/2", "Shadow, horsemanship"]
private def hmBlkGreenRider : CardDef :=
  fromOracle ["Green Rider Test", "{2}{G}", "Creature — Elf Scout", "2/2", "Horsemanship"]
private def hmBlkBigRider : CardDef :=
  fromOracle ["Heavy Rider Test", "{3}{W}", "Creature — Human Knight", "3/3", "Horsemanship"]
private def hmBlkSmallRider : CardDef :=
  fromOracle ["Light Rider Test", "{1}{W}", "Creature — Human Scout", "1/1", "Horsemanship"]
private def hmAtkProtWhite : CardDef :=
  fromOracle ["Black Knight ProtW Test", "{B}{B}", "Creature — Human Knight", "2/2", "Protection from white"]
private def hmAtkProtWhiteRider : CardDef :=
  fromOracle ["Dark Lancer Test", "{2}{B}", "Creature — Human Knight", "2/2", "Protection from white", "Horsemanship"]
private def hmAtkMenaceRider : CardDef :=
  fromOracle ["Menacing Cavalry Test", "{2}{R}", "Creature — Human Warrior", "3/3", "Menace, horsemanship"]
private def hmAtkShadowRider : CardDef :=
  fromOracle ["Phantom Cavalry Test", "{2}{B}", "Creature — Dauthi Knight", "2/2", "Shadow, horsemanship"]
private def hmAtkIntimidateRiderB : CardDef :=
  fromOracle ["Dread Cavalry Test", "{2}{B}", "Creature — Zombie Knight", "2/2", "Intimidate, horsemanship"]
private def hmAtkSkulkRider : CardDef :=
  fromOracle ["Stealth Cavalry Test", "{2}{U}", "Creature — Human Rogue", "2/2", "Skulk, horsemanship"]
private def hmAtkLureRider : CardDef :=
  fromOracle [
    "Lured Cavalry Test", "{2}{W}", "Creature — Human Soldier", "2/2",
    "Horsemanship",
    "Lured Cavalry Test must be blocked if able."
  ]
private def hmAtkLureMenaceRider : CardDef :=
  fromOracle [
    "Lured Menace Cavalry Test", "{3}{R}", "Creature — Human Warrior", "3/3",
    "Menace, horsemanship",
    "Lured Menace Cavalry Test must be blocked if able."
  ]
private def hmTestPlaneswalker : CardDef :=
  fromOracle [
    "Test Walker Horsemanship", "{3}{W}", "Legendary Planeswalker — Jace", "Loyalty: 4",
    "+1: You gain 1 life."
  ]

#guard
  -- 1a. AST identity, parsing, tag round-trip, non-cumulative (CR 702.31c), displayOrder, HasTextChange
  SimpleKeyword.ofName? "horsemanship" == some (.mechanic .horsemanship) &&
  SimpleKeyword.ofName? "HORSEMANSHIP" == some (.mechanic .horsemanship) &&
  KeywordAbility.ofSimpleName? "Horsemanship" == some Keyword.horsemanship &&
  KeywordTag.ofOracle? "horsemanship" == some (.simple (.mechanic .horsemanship)) &&
  (KeywordTag.simple (.mechanic .horsemanship)).oracleName == "horsemanship" &&
  !Keyword.horsemanship.isCumulative &&
  KeywordAbility.expand Keyword.horsemanship == ExpandedKeyword.empty &&
  Keyword.horsemanship.displayOrder < (KeywordAbility.ward (CostSpec.ofGeneric 1)).displayOrder &&
  HasTextChange.applyTextChanges #[.replaceColorWord .white .blue] Keyword.horsemanship == Keyword.horsemanship &&
  HasTextChange.applyTextChanges #[.replaceCreatureType .knight .soldier] Keyword.horsemanship == Keyword.horsemanship &&
  -- Negative parse guards
  Parser.parseKeywordAbility "Horsemanship 2" == none &&
  Parser.parseKeywordAbility "Horsemanship foo" == none &&
  Parser.parseKeywordAbility "Non-horsemanship" == none &&
  -- 1b. Parsed keyword presence
  hmShuCavalry.keywords == #[Keyword.horsemanship] &&
  hmWeiInfantry.keywords == #[Keyword.horsemanship] &&
  KeywordAbility.hasHorsemanship hmDuplicate.keywords &&
  hmLuBu.keywords == #[Keyword.haste, Keyword.horsemanship] &&
  hmFlyingRider.keywords == #[Keyword.flying, Keyword.horsemanship] &&
  hmTrampleRider.keywords == #[Keyword.horsemanship, Keyword.trample] &&
  -- 1c. Canonical `renderFullOracle` structural `BEq CardDef` round-trips
  [hmShuCavalry, hmWeiInfantry, hmLuBu, hmFlyingRider, hmTrampleRider,
   hmDuplicate, hmArtifactRider, hmMorphRider, hmSunQuanLord, hmHeraldKnights,
   hmEquipSaddle, hmAuraSteed, hmGrantSpell, hmRidingRedHare, hmRidingDiluHorse,
   hmTeamGrantSpell, hmTokenSpell, hmMaxSpeedCard, hmSolvedCase, hmInfinityCard,
   hmBackupCard, hmCloneCard, hmPredicateLord, hmPredicateDepGrant, hmPredicateKill,
   hmWithoutBlockRule, hmRollingEarthquake, hmLoseSpell, hmLoseAllSpell,
   hmCantHaveRule, hmCantHaveSpell, hmShareKeywords, hmAtkProtWhiteRider,
   hmAtkMenaceRider, hmAtkShadowRider, hmAtkIntimidateRiderB, hmAtkSkulkRider,
   hmAtkLureRider, hmAtkLureMenaceRider].all hmRoundtripOk

/-! ### 2. CR 702.31a–b Core Evasion, Blocking Asymmetry & Face-Down Masking -/

/-- Place `attackerCard` for player 0 and all `blockerCards` for player 1, attack into
declare blockers, and check exact `canBlock` boolean vector + `declareBlockers` acceptance/rejection. -/
private def checkHorsemanshipMatrix (attackerCard : CardDef) (blockers : Array (CardDef × Bool)) : Bool := Id.run do
  let mut g := hmMain
  g := addPermanent g attackerCard ⟨0⟩ ⟨0⟩
  let atkId := (namedPermanent g attackerCard.name).id
  let mut blkIds : Array (ObjectId × Bool) := #[]
  for (bc, expect) in blockers do
    g := addPermanent g bc ⟨1⟩ ⟨1⟩
    blkIds := blkIds.push ((namedPermanent g bc.name).id, expect)
  let gBlk := hmAttackIntoBlockers g #[atkId]
  let atkObj := gBlk.object! atkId
  for (bid, expect) in blkIds do
    let bObj := gBlk.object! bid
    if gBlk.canBlock bObj atkObj != expect then
      return false
    match gBlk.declareBlockers ⟨1⟩ #[(bid, atkId)] with
    | .ok _ => if !expect then return false
    | .error _ => if expect then return false
  return true

#guard
  -- 2a. CR 702.31b sentence 1: creature with horsemanship can ONLY be blocked by creatures with horsemanship
  -- (vanilla, Flying, Reach, Shadow, Fear, Intimidate, Skulk, colorless, and artifact without horsemanship all fail)
  checkHorsemanshipMatrix hmShuCavalry #[
    (hmBlkVanillaW, false), (hmBlkVanillaG, false), (hmBlkColorless, false), (hmBlkArtifact, false),
    (hmBlkFlying, false), (hmBlkReach, false), (hmBlkShadow, false), (hmBlkFear, false),
    (hmBlkIntimidate, false), (hmBlkSkulk, false),
    (hmWeiInfantry, true), (hmArtifactRider, true), (hmBlkFlyRider, true), (hmBlkReachRider, true),
    -- Note: Shadow+Horsemanship blocker still cannot block a non-Shadow attacker (CR 702.28b)!
    (hmBlkShadowRider, false)
  ] &&
  -- 2b. CR 702.31b sentence 2: a creature WITH horsemanship CAN block a creature WITHOUT horsemanship
  checkHorsemanshipMatrix hmBlkVanillaG #[
    (hmShuCavalry, true), (hmWeiInfantry, true), (hmArtifactRider, true), (hmBlkVanillaW, true)
  ] &&
  -- 2c. A creature with horsemanship still obeys OTHER evasion abilities when blocking
  -- (cannot block Flying without Flying/Reach, cannot block Shadow, Fear, Intimidate, Skulk, or Protection)
  checkHorsemanshipMatrix hmBlkFlying #[
    (hmShuCavalry, false), (hmBlkFlyRider, true), (hmBlkReachRider, true)
  ] &&
  checkHorsemanshipMatrix hmBlkShadow #[
    (hmShuCavalry, false), (hmBlkShadowRider, true)
  ] &&
  checkHorsemanshipMatrix hmBlkFear #[
    (hmShuCavalry, false), (hmWeiInfantry, true), (hmArtifactRider, true)
  ] &&
  checkHorsemanshipMatrix hmBlkIntimidate #[
    (hmShuCavalry, false), (hmLuBu, true), (hmArtifactRider, true)
  ] &&
  checkHorsemanshipMatrix hmBlkSkulk #[
    (hmShuCavalry, false), (hmBlkSmallRider, true)
  ] &&
  checkHorsemanshipMatrix hmAtkProtWhite #[
    (hmShuCavalry, false), (hmWeiInfantry, true)
  ]

-- 2d. Face-down Morph/Manifest masking (CR 708.2a): printed horsemanship is hidden while face down,
-- restored when turned face up before declare blockers, and Layer-6 grants still apply to face-down creatures
#guard
  let g0 := hmEveryColor (addPermanent (addPermanent (addPermanent hmMain hmMorphRider ⟨0⟩ ⟨0⟩) hmBlkVanillaG ⟨1⟩ ⟨1⟩) hmWeiInfantry ⟨1⟩ ⟨1⟩) ⟨0⟩ 6
  let mId := (namedPermanent g0 "Veiled Rider Test").id
  let vanId := (namedPermanent g0 "Foot Soldier G Test").id
  let riderId := (namedPermanent g0 "Wei Infantry Test").id
  -- While face down: printed horsemanship is masked → vanilla creature CAN block it!
  let gFd := setFaceDown g0 mId true
  let gFdBlk := hmAttackIntoBlockers gFd #[mId]
  let maskedOk :=
    !gFdBlk.hasHorsemanship (gFdBlk.object! mId) &&
    gFdBlk.canBlock (gFdBlk.object! vanId) (gFdBlk.object! mId) &&
    gFdBlk.canBlock (gFdBlk.object! riderId) (gFdBlk.object! mId)
  -- Turn face up before declare blockers via CR 116.2b special action → horsemanship restored!
  let gUp := Idle.settle (mustApply (mustApply gFd ⟨0⟩ (.activate mId 0)) ⟨0⟩ .pay) 20
  let gUpBlk := hmAttackIntoBlockers gUp #[mId]
  let turnedUpOk :=
    gUpBlk.hasHorsemanship (gUpBlk.object! mId) &&
    !gUpBlk.canBlock (gUpBlk.object! vanId) (gUpBlk.object! mId) &&
    gUpBlk.canBlock (gUpBlk.object! riderId) (gUpBlk.object! mId)
  -- Layer-6 horsemanship grant on a face-down creature applies while still face down
  let gFdGranted := gFd.createEffect
    (.layered (.objects #[mId]) (.abilities { keywords := #[Keyword.horsemanship] } .none) .untilEndOfTurn)
  let gFdGrantBlk := hmAttackIntoBlockers gFdGranted #[mId]
  let fdGrantedOk :=
    gFdGrantBlk.hasHorsemanship (gFdGrantBlk.object! mId) &&
    !gFdGrantBlk.canBlock (gFdGrantBlk.object! vanId) (gFdGrantBlk.object! mId) &&
    gFdGrantBlk.canBlock (gFdGrantBlk.object! riderId) (gFdGrantBlk.object! mId)
  maskedOk && turnedUpOk && fdGrantedOk

/-! ### 3. CR 702.31c Redundancy & Non-Cumulative Behavior -/

#guard
  -- (a) Printed horsemanship + static lord + temporary grant deduplicates in Layer 6 (`countSimple == 1`)
  let g0 := addPermanent hmMain hmShuCavalry ⟨0⟩ ⟨0⟩
  let id := (namedPermanent g0 "Shu Cavalry Test").id
  let g1 := addPermanent g0 hmSunQuanLord ⟨0⟩ ⟨0⟩
  let g2 := g1.createEffect
    (.layered (.objects #[id]) (.abilities { keywords := #[Keyword.horsemanship] } .none) .untilEndOfTurn)
  let countMerged := KeywordAbility.countSimple (g2.currentKeywords (g2.object! id)) (.mechanic .horsemanship)
  -- Single later `loseKeywords` removes all earlier printed/granted horsemanship cleanly
  let g3 := g2.createEffect
    (.layered (.objects #[id]) (.abilities {} (.loseKeywords #[Keyword.horsemanship])) .untilEndOfTurn)
  -- (b) Printed duplicate `"Horsemanship, horsemanship"` is removed cleanly by a single `loseKeywords`
  let d0 := addPermanent hmMain hmDuplicate ⟨0⟩ ⟨0⟩
  let dId := (namedPermanent d0 "Double Rider Test").id
  let d1 := d0.createEffect
    (.layered (.objects #[dId]) (.abilities {} (.loseKeywords #[Keyword.horsemanship])) .untilEndOfTurn)
  -- (c) `CardDef.withKeyword` deduplicates non-cumulative `Keyword.horsemanship`
  let dedupCard := hmShuCavalry.withKeyword Keyword.horsemanship
  countMerged == 1 &&
  g2.hasHorsemanship (g2.object! id) &&
  !g3.hasHorsemanship (g3.object! id) &&
  d0.hasHorsemanship (d0.object! dId) &&
  !d1.hasHorsemanship (d1.object! dId) &&
  dedupCard.keywords == #[Keyword.horsemanship]

/-! ### 4. CR 509 Combat, CR 509.1c Requirements, CR 509.1h Already-Blocked, Combined Evasions, Planeswalkers & 2HG -/

-- 4a. Unblocked horsemanship attacker deals combat damage; legal horsemanship block trades;
-- horsemanship blocker blocking non-horsemanship attacker also trades in combat
#guard
  let g0 := addPermanent (addPermanent (addPermanent hmMain hmShuCavalry ⟨0⟩ ⟨0⟩) hmBlkVanillaG ⟨1⟩ ⟨1⟩) hmBlkGreenRider ⟨1⟩ ⟨1⟩
  let atkId := (namedPermanent g0 "Shu Cavalry Test").id
  let vanId := (namedPermanent g0 "Foot Soldier G Test").id
  let riderId := (namedPermanent g0 "Green Rider Test").id
  let gBlk := hmAttackIntoBlockers g0 #[atkId]
  let illegalRejected := hmIsErr (gBlk.declareBlockers ⟨1⟩ #[(vanId, atkId)])
  let gUnblocked := hmFinishCombat gBlk #[]
  let unblockedDmgOk := (gUnblocked.player ⟨1⟩).life == 18
  let gBlocked := hmFinishCombat gBlk #[(riderId, atkId)]
  let blockedTradeOk :=
    (gBlocked.player ⟨1⟩).life == 20 &&
    !onBattlefield gBlocked "Shu Cavalry Test" &&
    !onBattlefield gBlocked "Green Rider Test"
  -- Reverse: horsemanship creature blocks non-horsemanship attacker and trades
  let r0 := addPermanent (addPermanent hmMain hmBlkVanillaG ⟨0⟩ ⟨0⟩) hmShuCavalry ⟨1⟩ ⟨1⟩
  let rAtk := (namedPermanent r0 "Foot Soldier G Test").id
  let rBlk := (namedPermanent r0 "Shu Cavalry Test").id
  let rDone := hmFinishCombat (hmAttackIntoBlockers r0 #[rAtk]) #[(rBlk, rAtk)]
  let reverseTradeOk :=
    (rDone.player ⟨1⟩).life == 20 &&
    !onBattlefield rDone "Foot Soldier G Test" &&
    !onBattlefield rDone "Shu Cavalry Test"
  illegalRejected && unblockedDmgOk && blockedTradeOk && reverseTradeOk

-- 4b. CR 509.1h: gaining horsemanship on the attacker, losing horsemanship on the blocker,
-- or turning a Morph attacker face up to reveal horsemanship AFTER blockers are declared
-- does NOT un-block an already-blocked creature!
#guard
  -- (i) Attacker gains horsemanship after being legally blocked by a non-horsemanship creature
  let g0 := addPermanent (addPermanent hmMain hmBlkVanillaW ⟨0⟩ ⟨0⟩) hmBlkVanillaG ⟨1⟩ ⟨1⟩
  let atkId := (namedPermanent g0 "Foot Soldier W Test").id
  let blkId := (namedPermanent g0 "Foot Soldier G Test").id
  let gAfterBlk := mustApply (hmAttackIntoBlockers g0 #[atkId]) ⟨1⟩ (.declareBlockers #[(blkId, atkId)])
  let gMid := gAfterBlk.createEffect
    (.layered (.objects #[atkId]) (.abilities { keywords := #[Keyword.horsemanship] } .none) .untilEndOfTurn)
  let gDone := skipTo gMid .postcombatMain 120
  let gainAfterOk :=
    gMid.hasHorsemanship (gMid.object! atkId) &&
    (gMid.object! atkId).status.blocked &&
    (gDone.player ⟨1⟩).life == 20 &&
    !onBattlefield gDone "Foot Soldier W Test" &&
    !onBattlefield gDone "Foot Soldier G Test"
  -- (ii) Blocker loses horsemanship after blocking a horsemanship attacker
  let h0 := addPermanent (addPermanent hmMain hmShuCavalry ⟨0⟩ ⟨0⟩) hmBlkGreenRider ⟨1⟩ ⟨1⟩
  let hAtk := (namedPermanent h0 "Shu Cavalry Test").id
  let hBlk := (namedPermanent h0 "Green Rider Test").id
  let hAfter := mustApply (hmAttackIntoBlockers h0 #[hAtk]) ⟨1⟩ (.declareBlockers #[(hBlk, hAtk)])
  let hLost := hAfter.createEffect
    (.layered (.objects #[hBlk]) (.abilities {} (.loseKeywords #[Keyword.horsemanship])) .untilEndOfTurn)
  let hDone := skipTo hLost .postcombatMain 120
  let loseAfterOk :=
    !hLost.hasHorsemanship (hLost.object! hBlk) &&
    (hLost.object! hAtk).status.blocked &&
    (hDone.player ⟨1⟩).life == 20 &&
    !onBattlefield hDone "Shu Cavalry Test" &&
    !onBattlefield hDone "Green Rider Test"
  -- (iii) Face-down Morph creature blocked by vanilla creature, then turned face up to reveal horsemanship
  let m0 := addPermanent (addPermanent hmMain hmMorphRider ⟨0⟩ ⟨0⟩) hmBlkVanillaG ⟨1⟩ ⟨1⟩
  let mAtk := (namedPermanent m0 "Veiled Rider Test").id
  let mBlk := (namedPermanent m0 "Foot Soldier G Test").id
  let mFd := setFaceDown m0 mAtk true
  let mAfter := hmEveryColor (mustApply (hmAttackIntoBlockers mFd #[mAtk]) ⟨1⟩ (.declareBlockers #[(mBlk, mAtk)])) ⟨0⟩ 6
  let mUp := mustApply (mustApply mAfter ⟨0⟩ (.activate mAtk 0)) ⟨0⟩ .pay
  let mDone := skipTo mUp .postcombatMain 120
  let morphAfterOk :=
    mUp.hasHorsemanship (mUp.object! mAtk) &&
    (mUp.object! mAtk).status.blocked &&
    (mDone.player ⟨1⟩).life == 20 &&
    !onBattlefield mDone "Veiled Rider Test" &&
    !onBattlefield mDone "Foot Soldier G Test"
  gainAfterOk && loseAfterOk && morphAfterOk

-- 4c. CR 509.1c: "must be blocked if able" respects horsemanship (and menace + horsemanship)
#guard
  -- Case 1: Only ineligible (non-horsemanship) blocker → 0 requirements obeyable, `#[]` legal
  let g0 := addPermanent (addPermanent hmMain hmAtkLureRider ⟨0⟩ ⟨0⟩) hmBlkVanillaG ⟨1⟩ ⟨1⟩
  let atkId := (namedPermanent g0 "Lured Cavalry Test").id
  let gBlk1 := hmAttackIntoBlockers g0 #[atkId]
  let case1Ok :=
    (gBlk1.optimalMustBlockAssignments ⟨1⟩).1 == 0 &&
    hmIsOk (gBlk1.declareBlockers ⟨1⟩ #[])
  -- Case 2: Add a horsemanship blocker → 1 requirement obeyable, `#[]` rejected, horsemanship block accepted
  let g2 := addPermanent g0 hmWeiInfantry ⟨1⟩ ⟨1⟩
  let riderId := (namedPermanent g2 "Wei Infantry Test").id
  let gBlk2 := hmAttackIntoBlockers g2 #[atkId]
  let case2Ok :=
    (gBlk2.optimalMustBlockAssignments ⟨1⟩).1 == 1 &&
    hmIsErr (gBlk2.declareBlockers ⟨1⟩ #[]) &&
    hmIsOk (gBlk2.declareBlockers ⟨1⟩ #[(riderId, atkId)])
  -- Case 3: Menace + Horsemanship + must be blocked if able:
  -- With 1 horsemanship + 1 vanilla → only 1 legal blocker, menace needs 2 → 0 obeyable!
  let m0 := addPermanent (addPermanent (addPermanent hmMain hmAtkLureMenaceRider ⟨0⟩ ⟨0⟩) hmWeiInfantry ⟨1⟩ ⟨1⟩) hmBlkVanillaG ⟨1⟩ ⟨1⟩
  let mAtkId := (namedPermanent m0 "Lured Menace Cavalry Test").id
  let mR1 := (namedPermanent m0 "Wei Infantry Test").id
  let mBlk1 := hmAttackIntoBlockers m0 #[mAtkId]
  let case3aOk :=
    (mBlk1.optimalMustBlockAssignments ⟨1⟩).1 == 0 &&
    hmIsOk (mBlk1.declareBlockers ⟨1⟩ #[])
  -- Add a 2nd horsemanship blocker → now 2 legal blockers, menace satisfied, BOTH required!
  let m2 := addPermanent m0 hmBlkGreenRider ⟨1⟩ ⟨1⟩
  let mR2 := (namedPermanent m2 "Green Rider Test").id
  let mBlk2 := hmAttackIntoBlockers m2 #[mAtkId]
  let case3bOk :=
    (mBlk2.optimalMustBlockAssignments ⟨1⟩).1 == 1 &&
    hmIsErr (mBlk2.declareBlockers ⟨1⟩ #[]) &&
    hmIsErr (mBlk2.declareBlockers ⟨1⟩ #[(mR1, mAtkId)]) &&
    hmIsOk (mBlk2.declareBlockers ⟨1⟩ #[(mR1, mAtkId), (mR2, mAtkId)])
  case1Ok && case2Ok && case3aOk && case3bOk

-- 4d. Combined evasions: Flying+Horsemanship, Menace+Horsemanship, Shadow+Horsemanship,
-- Intimidate+Horsemanship, Skulk+Horsemanship, Protection+Horsemanship
#guard
  -- Flying + Horsemanship: needs (Flying OR Reach) AND Horsemanship
  let flyOk := checkHorsemanshipMatrix hmFlyingRider #[
    (hmBlkFlying, false), (hmBlkReach, false), (hmWeiInfantry, false),
    (hmBlkFlyRider, true), (hmBlkReachRider, true)
  ]
  -- Menace + Horsemanship: needs >= 2 blockers with horsemanship
  let mg0 := addPermanent (addPermanent (addPermanent (addPermanent hmMain hmAtkMenaceRider ⟨0⟩ ⟨0⟩) hmWeiInfantry ⟨1⟩ ⟨1⟩) hmBlkVanillaG ⟨1⟩ ⟨1⟩) hmBlkGreenRider ⟨1⟩ ⟨1⟩
  let matk := (namedPermanent mg0 "Menacing Cavalry Test").id
  let mR1 := (namedPermanent mg0 "Wei Infantry Test").id
  let mV := (namedPermanent mg0 "Foot Soldier G Test").id
  let mR2 := (namedPermanent mg0 "Green Rider Test").id
  let mgBlk := hmAttackIntoBlockers mg0 #[matk]
  let menaceOk :=
    hmIsErr (mgBlk.declareBlockers ⟨1⟩ #[(mR1, matk)]) &&
    hmIsErr (mgBlk.declareBlockers ⟨1⟩ #[(mR1, matk), (mV, matk)]) &&
    hmIsOk (mgBlk.declareBlockers ⟨1⟩ #[(mR1, matk), (mR2, matk)])
  -- Shadow + Horsemanship: needs Shadow AND Horsemanship
  let shadowOk := checkHorsemanshipMatrix hmAtkShadowRider #[
    (hmBlkShadow, false), (hmWeiInfantry, false), (hmBlkShadowRider, true)
  ]
  -- Intimidate (black) + Horsemanship: needs (black OR artifact) AND Horsemanship
  let intOk := checkHorsemanshipMatrix hmAtkIntimidateRiderB #[
    (hmBlkFear, false), (hmBlkArtifact, false), (hmBlkGreenRider, false), (hmShuCavalry, false),
    (hmWeiInfantry, true), (hmArtifactRider, true)
  ]
  -- Skulk (2/2) + Horsemanship: needs power <= 2 AND Horsemanship
  let skulkOk := checkHorsemanshipMatrix hmAtkSkulkRider #[
    (hmBlkSkulk, false), (hmBlkBigRider, false),
    (hmBlkSmallRider, true), (hmBlkGreenRider, true)
  ]
  -- Protection from white + Horsemanship: white horsemanship fails, non-white horsemanship succeeds
  let protOk := checkHorsemanshipMatrix hmAtkProtWhiteRider #[
    (hmShuCavalry, false), (hmBlkVanillaG, false), (hmWeiInfantry, true), (hmBlkGreenRider, true)
  ]
  flyOk && menaceOk && shadowOk && intOk && skulkOk && protOk

-- 4e. Attacking a Planeswalker with horsemanship (CR 506.3 / 509.1b / 702.31b)
#guard
  let g0 := addPermanent hmMain hmShuCavalry ⟨0⟩ ⟨0⟩
  let atkId := (namedPermanent g0 "Shu Cavalry Test").id
  let g1 := FraRulingTests.enterPermanent g0 hmTestPlaneswalker ⟨1⟩
  let pwId := (namedPermanent g1 "Test Walker Horsemanship").id
  let g2 := addPermanent (addPermanent g1 hmBlkVanillaG ⟨1⟩ ⟨1⟩) hmWeiInfantry ⟨1⟩ ⟨1⟩
  let vanId := (namedPermanent g2 "Foot Soldier G Test").id
  let riderId := (namedPermanent g2 "Wei Infantry Test").id
  let gBlk := hmAttackIntoBlockers g2 #[atkId] (pwId? := some pwId)
  let rejectVan := hmIsErr (gBlk.declareBlockers ⟨1⟩ #[(vanId, atkId)])
  let acceptRider := hmIsOk (gBlk.declareBlockers ⟨1⟩ #[(riderId, atkId)])
  let gUnblk := hmFinishCombat gBlk #[]
  let pwDamaged := (gUnblk.object! pwId).status.counterCount .loyalty == 2
  rejectVan && acceptRider && pwDamaged

-- 4f. Two-Headed Giant (CR 810.7 / 805.10d) joint blocking respects horsemanship across teammates
#guard
  let g0 := skipTo miniTwoHeadedGiant .precombatMain 40
  let p0 := g0.activePlayer
  let oppTeam := g0.livingPlayers.filter fun pl => pl.id != p0 && !g0.areTeammates p0 pl.id
  let oppA := oppTeam[0]!.id
  let oppB := oppTeam[1]!.id
  let g1 := addPermanent g0 hmShuCavalry p0 p0
  let atkId := (namedPermanent g1 "Shu Cavalry Test").id
  -- Put blockers on teammate `oppB` while attacking `oppA`
  let g2 := addPermanent (addPermanent g1 hmBlkVanillaG oppB oppB) hmWeiInfantry oppB oppB
  let vanId := (namedPermanent g2 "Foot Soldier G Test").id
  let riderId := (namedPermanent g2 "Wei Infantry Test").id
  let gAtk := skipToPending g2 .declareAttackers 40
  let gBlk := skipToPending (mustApply gAtk p0 (.declareAttackers #[atkId] (defender := some oppA))) .declareBlockers 40
  let atk := gBlk.object! atkId
  let bp := gBlk.currentBlockersPlayer
  !gBlk.canBlock (gBlk.object! vanId) atk &&
  gBlk.canBlock (gBlk.object! riderId) atk &&
  hmIsErr (gBlk.declareBlockers bp #[(vanId, atkId)]) &&
  hmIsOk (gBlk.declareBlockers bp #[(riderId, atkId)])

/-! ### 5. CR 613 Layers 1a, 3, and 6 (Copies, Text, Grants, Removals, Timestamps, Dependencies, Predicates) -/

-- 5a. Layer 1a Copy (CR 707): Clone copies printed horsemanship; temp Layer 6 grant NOT copied
#guard
  let g0 := addPermanent (addToHand (hmEveryColor hmMain ⟨0⟩ 8) hmCloneCard ⟨0⟩) hmLuBu ⟨0⟩ ⟨0⟩
  let srcId := (namedPermanent g0 "Lu Bu Rider Test").id
  let g1 := addPermanent (addPermanent g0 hmBlkVanillaG ⟨1⟩ ⟨1⟩) hmWeiInfantry ⟨1⟩ ⟨1⟩
  let vanId := (namedPermanent g1 "Foot Soldier G Test").id
  let riderId := (namedPermanent g1 "Wei Infantry Test").id
  let cloneHandId := (handCardNamed g1 ⟨0⟩ "Rider Clone Test").id
  let gCast := mustApply (mustApply g1 ⟨0⟩ (.cast cloneHandId)) ⟨0⟩ .pay
  let gPrompt := mustApply (mustApply gCast ⟨0⟩ .pass) ⟨1⟩ .pass
  let gEntered : Game :=
    match gPrompt.pending with
    | .chooseReplacement p choices =>
      match choices.find? (fun c : ReplacementId => c.kind == .entersAsCopy && c.grantor == some srcId) with
      | some cid => Idle.settle (mustApply gPrompt p (.chooseReplacement cid)) 20
      | none => Idle.settle gPrompt 20
    | _ => Idle.settle gPrompt 20
  let clonePerm? := gEntered.battlefield.find? fun o => o.id != srcId && gEntered.name o == "Lu Bu Rider Test"
  let directCopyOk :=
    match clonePerm? with
    | none => false
    | some cl =>
      -- Copied `Haste, horsemanship` so clone attacks immediately!
      let gCopyBlk := hmAttackIntoBlockers gEntered #[cl.id]
      gCopyBlk.hasHorsemanship (gCopyBlk.object! cl.id) &&
      !gCopyBlk.canBlock (gCopyBlk.object! vanId) (gCopyBlk.object! cl.id) &&
      gCopyBlk.canBlock (gCopyBlk.object! riderId) (gCopyBlk.object! cl.id)
  -- Clone copying a vanilla creature that only has a temporary Layer 6 horsemanship grant does NOT copy horsemanship
  let gTemp0 := addPermanent (addToHand (hmEveryColor hmMain ⟨0⟩ 8) hmCloneCard ⟨0⟩) hmBlkVanillaW ⟨0⟩ ⟨0⟩
  let tempSrcId := (namedPermanent gTemp0 "Foot Soldier W Test").id
  let gTemp1 := gTemp0.createEffect
    (.layered (.objects #[tempSrcId]) (.abilities { keywords := #[Keyword.horsemanship] } .none) .untilEndOfTurn)
  let tempCloneHand := (handCardNamed gTemp1 ⟨0⟩ "Rider Clone Test").id
  let gTempCast := mustApply (mustApply gTemp1 ⟨0⟩ (.cast tempCloneHand)) ⟨0⟩ .pay
  let gTempPrompt := mustApply (mustApply gTempCast ⟨0⟩ .pass) ⟨1⟩ .pass
  let gTempEnt : Game :=
    match gTempPrompt.pending with
    | .chooseReplacement p choices =>
      match choices.find? (fun c : ReplacementId => c.kind == .entersAsCopy && c.grantor == some tempSrcId) with
      | some cid => Idle.settle (mustApply gTempPrompt p (.chooseReplacement cid)) 20
      | none => Idle.settle gTempPrompt 20
    | _ => Idle.settle gTempPrompt 20
  let tempClone? := gTempEnt.battlefield.find? fun o => o.id != tempSrcId && gTempEnt.name o == "Foot Soldier W Test"
  let tempNotCopiedOk :=
    gTempEnt.hasHorsemanship (gTempEnt.object! tempSrcId) &&
    match tempClone? with
    | some cl => !gTempEnt.hasHorsemanship cl
    | none => false
  directCopyOk && tempNotCopiedOk

-- 5b. Layer 3 text-change immunity (CR 612.2)
#guard
  let g0 := addPermanent (addPermanent (addPermanent hmMain hmShuCavalry ⟨0⟩ ⟨0⟩) hmBlkVanillaG ⟨1⟩ ⟨1⟩) hmWeiInfantry ⟨1⟩ ⟨1⟩
  let atkId := (namedPermanent g0 "Shu Cavalry Test").id
  let vanId := (namedPermanent g0 "Foot Soldier G Test").id
  let riderId := (namedPermanent g0 "Wei Infantry Test").id
  let gText := g0.createEffect
    (.layered (.objects #[atkId]) (.text (.replaceColorWord .white .green)) .untilEndOfTurn)
    |>.createEffect
    (.layered (.objects #[atkId]) (.text (.replaceCreatureType .soldier .knight)) .untilEndOfTurn)
  let gBlk := hmAttackIntoBlockers gText #[atkId]
  let atk := gBlk.object! atkId
  gBlk.hasHorsemanship atk &&
  !gBlk.canBlock (gBlk.object! vanId) atk &&
  gBlk.canBlock (gBlk.object! riderId) atk

-- 5c. Layer 6 grants: global static (Sun Quan), tribal static (Herald of Hoofbeats), Equipment, Aura,
-- Emblem, Max speed, Solved, ∞, Backup, temp spell & expiry, indefinite spell (Riding the Dilu Horse),
-- token creation, and shared keywords
#guard
  -- (i) Global static (`Creatures you control have horsemanship`)
  let gs0 := addPermanent (addPermanent (addPermanent hmMain hmBlkVanillaW ⟨0⟩ ⟨0⟩) hmSunQuanLord ⟨0⟩ ⟨0⟩) hmBlkVanillaG ⟨1⟩ ⟨1⟩
  let gsAtk := (namedPermanent gs0 "Foot Soldier W Test").id
  let gsBlk := (namedPermanent gs0 "Foot Soldier G Test").id
  let gsCbt := hmAttackIntoBlockers gs0 #[gsAtk]
  let globalOk := gsCbt.hasHorsemanship (gsCbt.object! gsAtk) && !gsCbt.canBlock (gsCbt.object! gsBlk) (gsCbt.object! gsAtk)
  -- (ii) Tribal static (`Other Knights you control have horsemanship`)
  let tr0 := addPermanent (addPermanent (addPermanent hmMain hmHeraldKnights ⟨0⟩ ⟨0⟩) hmBlkKnightW ⟨0⟩ ⟨0⟩) hmBlkVanillaW ⟨0⟩ ⟨0⟩
  let trHerald := (namedPermanent tr0 "Herald of Hoofbeats Test").id
  let trKnight := (namedPermanent tr0 "Foot Knight W Test").id
  let trSoldier := (namedPermanent tr0 "Foot Soldier W Test").id
  let tribalOk :=
    !tr0.hasHorsemanship (tr0.object! trHerald) &&
    tr0.hasHorsemanship (tr0.object! trKnight) &&
    !tr0.hasHorsemanship (tr0.object! trSoldier)
  -- (iii) Equipment (`War Saddle Test`: equip onto creature)
  let eq0 := hmEveryColor (addPermanent (addPermanent (addPermanent hmMain hmBlkVanillaW ⟨0⟩ ⟨0⟩) hmEquipSaddle ⟨0⟩ ⟨0⟩) hmBlkVanillaG ⟨1⟩ ⟨1⟩) ⟨0⟩ 4
  let eqHost := (namedPermanent eq0 "Foot Soldier W Test").id
  let eqId := (namedPermanent eq0 "War Saddle Test").id
  let eqBlk := (namedPermanent eq0 "Foot Soldier G Test").id
  let eq1 := Idle.settle (mustApply (mustApply (mustApply eq0 ⟨0⟩ (.activate eqId 0)) ⟨0⟩ (.target (.permanent eqHost))) ⟨0⟩ .pay) 20
  let eqCbt := hmAttackIntoBlockers eq1 #[eqHost]
  let equipOk := eqCbt.hasHorsemanship (eqCbt.object! eqHost) && !eqCbt.canBlock (eqCbt.object! eqBlk) (eqCbt.object! eqHost)
  -- (iv) Aura (`Spectral Steed Test`: attached to creature)
  let au0 := addPermanent (addPermanent hmMain hmBlkVanillaW ⟨0⟩ ⟨0⟩) hmBlkVanillaG ⟨1⟩ ⟨1⟩
  let auHost := namedPermanent au0 "Foot Soldier W Test"
  let auBlk := (namedPermanent au0 "Foot Soldier G Test").id
  let au1 := addAttachedAura au0 hmAuraSteed auHost ⟨0⟩ ⟨0⟩
  let auCbt := hmAttackIntoBlockers au1 #[auHost.id]
  let auraOk := auCbt.hasHorsemanship (auCbt.object! auHost.id) && !auCbt.canBlock (auCbt.object! auBlk) (auCbt.object! auHost.id)
  -- (v) Command-zone Emblem static grant
  let emblemDef : CardDef := {
    name := "Wu Emblem"
    types := #[]
    staticAbilities := hmSunQuanLord.staticAbilities
  }
  let em0 := (addPermanent (addPermanent hmMain hmBlkVanillaW ⟨0⟩ ⟨0⟩) hmBlkVanillaG ⟨1⟩ ⟨1⟩).createCommandObject ⟨0⟩ emblemDef
  let emAtk := (namedPermanent em0 "Foot Soldier W Test").id
  let emBlk := (namedPermanent em0 "Foot Soldier G Test").id
  let emCbt := hmAttackIntoBlockers em0 #[emAtk]
  let emblemOk := emCbt.hasHorsemanship (emCbt.object! emAtk) && !emCbt.canBlock (emCbt.object! emBlk) (emCbt.object! emAtk)
  -- (vi) Mechanic labels: `Max speed —`, `Solved —`, `∞ —`
  let ms0 := addPermanent hmMain hmMaxSpeedCard ⟨0⟩ ⟨0⟩
  let msId := (namedPermanent ms0 "Speed Rider Test").id
  let ms3 := ms0.record (GameEvent.speedSet ms0.turnNumber ⟨0⟩ 3 (cause := .gameRule .speedIncrease))
  let ms4 := ms0.record (GameEvent.speedSet ms0.turnNumber ⟨0⟩ 4 (cause := .gameRule .speedIncrease))
  let maxSpeedOk := !ms3.hasHorsemanship (ms3.object! msId) && ms4.hasHorsemanship (ms4.object! msId)
  let sv0 := addPermanent (addPermanent hmMain hmSolvedCase ⟨0⟩ ⟨0⟩) hmBlkVanillaW ⟨0⟩ ⟨0⟩
  let svCase := (namedPermanent sv0 "Case of the Golden Bridle Test").id
  let svCreat := (namedPermanent sv0 "Foot Soldier W Test").id
  let sv1 := sv0.applyAbilityEffect ⟨0⟩ { body := .permanent (.setDesignation .this .solved true) } #[] (some svCase)
  let solvedOk := !sv0.hasHorsemanship (sv0.object! svCreat) && sv1.hasHorsemanship (sv1.object! svCreat)
  let inf0 := addPermanent hmMain hmInfinityCard ⟨0⟩ ⟨0⟩
  let infId := (namedPermanent inf0 "Infinity Rider Test").id
  let inf1 := inf0.applyAbilityEffect ⟨0⟩ { body := .permanent (.setDesignation .this .harnessed true) } #[] (some infId)
  let infinityOk := !inf0.hasHorsemanship (inf0.object! infId) && inf1.hasHorsemanship (inf1.object! infId)
  -- (vii) Backup (`Backup 1` + `Horsemanship`)
  let bk0 := addToHand (hmEveryColor (addPermanent (addPermanent hmMain hmBlkVanillaW ⟨0⟩ ⟨0⟩) hmBlkVanillaG ⟨1⟩ ⟨1⟩) ⟨0⟩ 6) hmBackupCard ⟨0⟩
  let bkAlly := (namedPermanent bk0 "Foot Soldier W Test").id
  let bkOpp := (namedPermanent bk0 "Foot Soldier G Test").id
  let bkCardId := (handCardNamed bk0 ⟨0⟩ "Backup Rider Test").id
  let bkCast := mustApply (mustApply bk0 ⟨0⟩ (.cast bkCardId)) ⟨0⟩ .pay
  let bkEtb := mustApply (mustApply bkCast ⟨0⟩ .pass) ⟨1⟩ .pass
  let bkResolved :=
    match bkEtb.pending with
    | .chooseTargets p => Idle.settle (mustApply bkEtb p (.target (.permanent bkAlly))) 20
    | _ => Idle.settle bkEtb 20
  let bkCbt := hmAttackIntoBlockers bkResolved #[bkAlly]
  let backupOk :=
    bkResolved.hasHorsemanship (bkResolved.object! bkAlly) &&
    (bkResolved.object! bkAlly).status.plusOnePlusOne == 1 &&
    !bkCbt.canBlock (bkCbt.object! bkOpp) (bkCbt.object! bkAlly)
  -- (viii) Temporary spell grant (`Riding Red Hare Test`) + cleanup expiry
  let sp0 := addToHand (hmEveryColor (addPermanent (addPermanent hmMain hmBlkVanillaW ⟨0⟩ ⟨0⟩) hmBlkVanillaG ⟨1⟩ ⟨1⟩) ⟨0⟩ 6) hmRidingRedHare ⟨0⟩
  let spAtk := (namedPermanent sp0 "Foot Soldier W Test").id
  let spBlk := (namedPermanent sp0 "Foot Soldier G Test").id
  let spCardId := (handCardNamed sp0 ⟨0⟩ "Riding Red Hare Test").id
  let sp2 := Idle.settle (mustApply (proposeTargeted sp0 ⟨0⟩ spCardId (.permanent spAtk)) ⟨0⟩ .pay) 20
  let spCbt := hmAttackIntoBlockers sp2 #[spAtk]
  let spNext := hmNextMainOf sp2 ⟨0⟩
  let tempSpellOk :=
    sp2.hasHorsemanship (sp2.object! spAtk) &&
    sp2.power (sp2.object! spAtk) == 5 &&
    !spCbt.canBlock (spCbt.object! spBlk) (spCbt.object! spAtk) &&
    !spNext.hasHorsemanship (spNext.object! spAtk) &&
    spNext.power (spNext.object! spAtk) == 2
  -- (ix) Indefinite spell grant (`Riding the Dilu Horse Test`) persists across cleanup into next turn
  let ind0 := addToHand (hmEveryColor (addPermanent (addPermanent hmMain hmBlkVanillaW ⟨0⟩ ⟨0⟩) hmBlkVanillaG ⟨1⟩ ⟨1⟩) ⟨0⟩ 6) hmRidingDiluHorse ⟨0⟩
  let indAtk := (namedPermanent ind0 "Foot Soldier W Test").id
  let indBlk := (namedPermanent ind0 "Foot Soldier G Test").id
  let indCardId := (handCardNamed ind0 ⟨0⟩ "Riding the Dilu Horse Test").id
  let ind2 := Idle.settle (mustApply (proposeTargeted ind0 ⟨0⟩ indCardId (.permanent indAtk)) ⟨0⟩ .pay) 20
  let indNext := hmNextMainOf ind2 ⟨0⟩
  let indNextCbt := hmAttackIntoBlockers indNext #[indAtk]
  let indefSpellOk :=
    ind2.hasHorsemanship (ind2.object! indAtk) &&
    ind2.power (ind2.object! indAtk) == 4 &&
    indNext.hasHorsemanship (indNext.object! indAtk) &&
    indNext.power (indNext.object! indAtk) == 4 &&
    !indNextCbt.canBlock (indNextCbt.object! indBlk) (indNextCbt.object! indAtk)
  -- (x) Token creation with horsemanship (`Call Cavalry Test`)
  let tk0 := addToHand (hmEveryColor (addPermanent (addPermanent hmMain hmBlkVanillaG ⟨1⟩ ⟨1⟩) hmWeiInfantry ⟨1⟩ ⟨1⟩) ⟨0⟩ 6) hmTokenSpell ⟨0⟩
  let tkVan := (namedPermanent tk0 "Foot Soldier G Test").id
  let tkRider := (namedPermanent tk0 "Wei Infantry Test").id
  let tkSpellId := (handCardNamed tk0 ⟨0⟩ "Call Cavalry Test").id
  let tk2 := Idle.settle (mustApply (mustApply tk0 ⟨0⟩ (.cast tkSpellId)) ⟨0⟩ .pay) 20
  let tkObj? := tk2.battlefield.find? fun o => o.printed.isToken && tk2.hasSubtype o .knight
  let tokenOk :=
    match tkObj? with
    | none => false
    | some kn =>
      let tk3 := tk2.createEffect
        (.layered (.objects #[kn.id]) (.abilities { keywords := #[Keyword.haste] } .none) .untilEndOfTurn)
      let tkCbt := hmAttackIntoBlockers tk3 #[kn.id]
      let knAtk := tkCbt.object! kn.id
      tkCbt.hasHorsemanship knAtk &&
      !tkCbt.canBlock (tkCbt.object! tkVan) knAtk &&
      tkCbt.canBlock (tkCbt.object! tkRider) knAtk
  -- (xi) Shared keywords (`Concerted Cavalry Test`: upkeep trigger shares horsemanship)
  let sh0 := addPermanent (addPermanent (addPermanent hmMain hmShareKeywords ⟨0⟩ ⟨0⟩) hmShuCavalry ⟨0⟩ ⟨0⟩) hmBlkVanillaW ⟨0⟩ ⟨0⟩
  let shFoot := (namedPermanent sh0 "Foot Soldier W Test").id
  let shNext := hmNextMainOf sh0 ⟨0⟩
  let shareOk :=
    !sh0.hasHorsemanship (sh0.object! shFoot) &&
    shNext.hasHorsemanship (shNext.object! shFoot)
  globalOk && tribalOk && equipOk && auraOk && emblemOk && maxSpeedOk && solvedOk && infinityOk &&
    backupOk && tempSpellOk && indefSpellOk && tokenOk && shareOk

-- 5d. Layer 6 removals, CR 613.7a timestamps, CR 101.2 `cantHaveKeywords`, CR 613.8 dependencies & predicates
#guard
  -- (i) `loseKeywords` & `loseAllAbilities` allow non-horsemanship blockers again
  let r0 := hmEveryColor (addPermanent (addPermanent hmMain hmShuCavalry ⟨0⟩ ⟨0⟩) hmBlkVanillaG ⟨1⟩ ⟨1⟩) ⟨0⟩ 4
  let rAtk := (namedPermanent r0 "Shu Cavalry Test").id
  let rBlk := (namedPermanent r0 "Foot Soldier G Test").id
  let r1 := addToHand r0 hmLoseSpell ⟨0⟩
  let loseId := (handCardNamed r1 ⟨0⟩ "Dismount Test").id
  let r2 := Idle.settle (mustApply (proposeTargeted r1 ⟨0⟩ loseId (.permanent rAtk)) ⟨0⟩ .pay) 20
  let rCbt := hmAttackIntoBlockers r2 #[rAtk]
  let loseKwOk := !r2.hasHorsemanship (r2.object! rAtk) && rCbt.canBlock (rCbt.object! rBlk) (rCbt.object! rAtk)
  let la1 := addToHand r0 hmLoseAllSpell ⟨0⟩
  let laId := (handCardNamed la1 ⟨0⟩ "Humble Rider Test").id
  let la2 := Idle.settle (mustApply (proposeTargeted la1 ⟨0⟩ laId (.permanent rAtk)) ⟨0⟩ .pay) 20
  let laCbt := hmAttackIntoBlockers la2 #[rAtk]
  let loseAllOk := !la2.hasHorsemanship (la2.object! rAtk) && laCbt.canBlock (laCbt.object! rBlk) (laCbt.object! rAtk)
  -- (ii) CR 613.7a timestamps: lose-all THEN grant horsemanship → has horsemanship; grant THEN lose → no horsemanship
  let tsA := la2.createEffect
    (.layered (.objects #[rAtk]) (.abilities { keywords := #[Keyword.horsemanship] } .none) .untilEndOfTurn)
  let tsB := r0.createEffect
    (.layered (.objects #[rAtk]) (.abilities { keywords := #[Keyword.horsemanship] } .none) .untilEndOfTurn)
    |>.createEffect
    (.layered (.objects #[rAtk]) (.abilities {} (.loseKeywords #[Keyword.horsemanship])) .untilEndOfTurn)
  let timestampsOk := tsA.hasHorsemanship (tsA.object! rAtk) && !tsB.hasHorsemanship (tsB.object! rAtk)
  -- (iii) CR 101.2 `cantHaveKeywords`: static and one-shot spell forms suppress both printed and
  -- later-timestamped granted horsemanship (and the one-shot spell expires at cleanup)
  let ch0 := addPermanent (addPermanent (addPermanent hmMain hmShuCavalry ⟨0⟩ ⟨0⟩) hmCantHaveRule ⟨1⟩ ⟨1⟩) hmBlkVanillaG ⟨1⟩ ⟨1⟩
  let chAtk := (namedPermanent ch0 "Shu Cavalry Test").id
  let chBlk := (namedPermanent ch0 "Foot Soldier G Test").id
  let chRegrant := ch0.createEffect
    (.layered (.objects #[chAtk]) (.abilities { keywords := #[Keyword.horsemanship] } .none) .untilEndOfTurn)
  let chCbt := hmAttackIntoBlockers chRegrant #[chAtk]
  let chSp0 := addToHand (hmEveryColor (addPermanent (addPermanent hmMain hmShuCavalry ⟨0⟩ ⟨0⟩) hmBlkVanillaG ⟨1⟩ ⟨1⟩) ⟨1⟩ 4) hmCantHaveSpell ⟨1⟩
  let chSpAtk := (namedPermanent chSp0 "Shu Cavalry Test").id
  let chSpId := (handCardNamed chSp0 ⟨1⟩ "Snare Mounts Test").id
  let chSp1 := mustApply chSp0 ⟨0⟩ .pass
  let chSp2 := Idle.settle (mustApply (mustApply chSp1 ⟨1⟩ (.cast chSpId)) ⟨1⟩ .pay) 20
  let chSpRegrant := chSp2.createEffect
    (.layered (.objects #[chSpAtk]) (.abilities { keywords := #[Keyword.horsemanship] } .none) .untilEndOfTurn)
  let chSpNext := hmNextMainOf chSp2 ⟨0⟩
  let cantHaveOk :=
    !ch0.hasHorsemanship (ch0.object! chAtk) &&
    !chRegrant.hasHorsemanship (chRegrant.object! chAtk) &&
    chCbt.canBlock (chCbt.object! chBlk) (chCbt.object! chAtk) &&
    !chSp2.hasHorsemanship (chSp2.object! chSpAtk) &&
    !chSpRegrant.hasHorsemanship (chSpRegrant.object! chSpAtk) &&
    chSpNext.hasHorsemanship (chSpNext.object! chSpAtk)
  -- (iv) CR 613.8 Layer 6 dependency: earlier "Creatures with horsemanship have lifelink"
  -- depends on later "Creatures you control have horsemanship"!
  let dp0 := addPermanent hmMain hmPredicateDepGrant ⟨0⟩ ⟨0⟩
  let dp1 := addPermanent dp0 hmBlkVanillaW ⟨0⟩ ⟨0⟩
  let dpFoot := (namedPermanent dp1 "Foot Soldier W Test").id
  let dp2 := addPermanent dp1 hmSunQuanLord ⟨0⟩ ⟨0⟩
  let depOk :=
    !dp1.hasHorsemanship (dp1.object! dpFoot) &&
    !dp1.hasLifelink (dp1.object! dpFoot) &&
    dp2.hasHorsemanship (dp2.object! dpFoot) &&
    dp2.hasLifelink (dp2.object! dpFoot)
  -- (v) Keyword predicates: lord pump, targeted destroy, "without horsemanship can't block",
  -- Rolling Earthquake ("each creature without horsemanship"), and off-battlefield graveyard query
  let pr0 := addToHand (hmEveryColor (addPermanent (addPermanent (addPermanent hmMain hmShuCavalry ⟨0⟩ ⟨0⟩) hmPredicateLord ⟨0⟩ ⟨0⟩) hmBlkVanillaW ⟨0⟩ ⟨0⟩) ⟨0⟩ 4) hmPredicateKill ⟨0⟩
  let prRider := (namedPermanent pr0 "Shu Cavalry Test").id
  let prVan := (namedPermanent pr0 "Foot Soldier W Test").id
  let killId := (handCardNamed pr0 ⟨0⟩ "Unhorsing Strike Test").id
  let lordPumpOk :=
    pr0.power (pr0.object! prRider) == 3 && pr0.toughness (pr0.object! prRider) == 3 &&
    pr0.power (pr0.object! prVan) == 2 && pr0.toughness (pr0.object! prVan) == 2
  let prProposed := mustApply pr0 ⟨0⟩ (.cast killId)
  let killTargetOk :=
    hmIsErr (prProposed.apply ⟨0⟩ (.target (.permanent prVan))) &&
    hmIsOk (prProposed.apply ⟨0⟩ (.target (.permanent prRider)))
  let pr2 := Idle.settle (mustApply (mustApply prProposed ⟨0⟩ (.target (.permanent prRider))) ⟨0⟩ .pay) 20
  let gyMatchesOk :=
    (EvalExpr.evalObjects pr2 ({ controller := ⟨0⟩ } : EvalEnv)
      (.inZones .yourGraveyard (.all #[.hasType .creature, .hasKeyword (.simple (.mechanic .horsemanship))]))).size == 1
  let wo0 := addPermanent (addPermanent (addPermanent (addPermanent hmMain hmBlkVanillaW ⟨0⟩ ⟨0⟩) hmWithoutBlockRule ⟨0⟩ ⟨0⟩) hmBlkVanillaG ⟨1⟩ ⟨1⟩) hmWeiInfantry ⟨1⟩ ⟨1⟩
  let woAtk := (namedPermanent wo0 "Foot Soldier W Test").id
  let woVanBlk := (namedPermanent wo0 "Foot Soldier G Test").id
  let woRiderBlk := (namedPermanent wo0 "Wei Infantry Test").id
  let woCbt := hmAttackIntoBlockers wo0 #[woAtk]
  let withoutBlockOk :=
    !woCbt.canBlock (woCbt.object! woVanBlk) (woCbt.object! woAtk) &&
    woCbt.canBlock (woCbt.object! woRiderBlk) (woCbt.object! woAtk)
  -- Rolling Earthquake with X = 2: kills 2/2 without horsemanship, spares 2/2 with horsemanship, hits both players for 2
  let eqq0 := addToHand (hmEveryColor (addPermanent (addPermanent hmMain hmShuCavalry ⟨0⟩ ⟨0⟩) hmBlkVanillaG ⟨1⟩ ⟨1⟩) ⟨0⟩ 6) hmRollingEarthquake ⟨0⟩
  let eqqId := (handCardNamed eqq0 ⟨0⟩ "Rolling Quake Test").id
  let eqqCast := mustApply (mustApply (mustApply eqq0 ⟨0⟩ (.cast eqqId)) ⟨0⟩ (.chooseX 2)) ⟨0⟩ .pay
  let eqqDone := Idle.settle eqqCast 20
  let quakeOk :=
    onBattlefield eqqDone "Shu Cavalry Test" &&
    !onBattlefield eqqDone "Foot Soldier G Test" &&
    (eqqDone.player ⟨0⟩).life == 18 &&
    (eqqDone.player ⟨1⟩).life == 18
  loseKwOk && loseAllOk && timestampsOk && cantHaveOk && depOk &&
    lordPumpOk && killTargetOk && gyMatchesOk && withoutBlockOk && quakeOk

/-! ### 6. `Game.replayEvents` Determinism -/

#guard
  let g0 := addToHand (hmEveryColor (addPermanent (addPermanent (addPermanent hmMain hmBlkVanillaW ⟨0⟩ ⟨0⟩) hmBlkVanillaG ⟨1⟩ ⟨1⟩) hmBlkGreenRider ⟨1⟩ ⟨1⟩) ⟨0⟩ 4) hmGrantSpell ⟨0⟩
  let atkId := (namedPermanent g0 "Foot Soldier W Test").id
  let vanId := (namedPermanent g0 "Foot Soldier G Test").id
  let riderId := (namedPermanent g0 "Green Rider Test").id
  let spId := (handCardNamed g0 ⟨0⟩ "Mount Up Test").id
  let g2 := Idle.settle (mustApply (proposeTargeted g0 ⟨0⟩ spId (.permanent atkId)) ⟨0⟩ .pay) 20
  let gBlk := hmAttackIntoBlockers g2 #[atkId]
  let gDone := hmFinishCombat gBlk #[(riderId, atkId)]
  let replayedBlk := g0.replayEvents (gBlk.events.extract g0.events.size gBlk.events.size)
  let replayedDone := g0.replayEvents (gDone.events.extract g0.events.size gDone.events.size)
  replayedBlk.hasHorsemanship (replayedBlk.object! atkId) == gBlk.hasHorsemanship (gBlk.object! atkId) &&
  replayedBlk.canBlock (replayedBlk.object! vanId) (replayedBlk.object! atkId) == false &&
  replayedBlk.canBlock (replayedBlk.object! riderId) (replayedBlk.object! atkId) == true &&
  (replayedDone.player ⟨1⟩).life == (gDone.player ⟨1⟩).life &&
  onBattlefield replayedDone "Foot Soldier W Test" == onBattlefield gDone "Foot Soldier W Test" &&
  onBattlefield replayedDone "Green Rider Test" == onBattlefield gDone "Green Rider Test"

end Mtg.Engine.Tests
