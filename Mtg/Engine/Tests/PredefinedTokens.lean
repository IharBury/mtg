import Mtg.Engine.Catalog
import Mtg.Engine.Game
import Mtg.Engine.Tests.Common

/-!
# Predefined Tokens (CR 111.10 & CR 111.10a–x)

End-to-end runtime gameplay, Oracle parser, canonical `ToOracle` round-trip,
characteristic modification, replacement-effect, Layer-3 text-change,
multiplayer, and `Game.replayEvents` determinism tests covering **CR 111.10**
and every predefined-token subrule **CR 111.10a–x** (effective 6 November 2026):

1. **Oracle Parser & Canonical `ToOracle` Round-Trip**:
   - CR 111.10d Walker tokens (single, plural, tapped, tapped-and-attacking,
     counters, temporary keywords, opponent creation) and all 22 CR 111.10a–x
     predefined tokens.
   - CR 111.10 sentence-3 modified predefined tokens: leading supertypes,
     colors, colorless override, P/T overrides, named-first legendary tokens,
     trailing `named` / `with` keywords & quoted abilities, `that's ...`
     type/color additions, and canonical `, except ...` round-trip forms.
   - Negative / disambiguation guards: explicit custom `"2/2 black Zombie
     creature token named Walker"`, `"1/1 colorless Sculpture Treasure artifact
     creature token"`, and `"blue Jace planeswalker token"` never collide with
     `PredefinedToken.walker` or `PredefinedToken.treasure`.
2. **CR 111.10d Walker Token Gameplay**:
   - Exact printed & Layer 1–7 characteristics (`name = "Walker"`, `2/2`, black,
     `Creature — Zombie`, `isToken = true`, mana value `0`), ownership/control
     (including opponent-created *Daryl*-style tokens), black color targeting
     legality, Zombie tribal buffs, combat damage, Legend Rule on legendary
     Walkers, dies trigger & CR 111.7 / 704.5d SBA cessation, and CR 707.2 copy.
3. **Complete CR 111.10a–x Runtime Coverage**:
   - All 22 predefined tokens created on the battlefield with exact evaluated
     characteristics, plus live ability exercises across Treasure, Food, Gold
     (tap-free while tapped), Walker, Shard, Clue, Blood, Powerstone
     (`cantNonartifact`), Incubator (transform to `Phyrexian Token`), all 7
     Role Aura tokens (Cursed, Monster, Royal, Sorcerer, Virtuous, Wicked dies
     trigger, Young Hero intervening-if, and CR 303.7 Role SBA), Map, Junk,
     Lander, Mutagen, Vibranium (indestructible + `cantNonartifact`), and
     Heartwood (red & green `{R}` or `{G}`).
4. **CR 111.10 Sentence-3 Characteristic Modifications & CR 111.5 Guard**:
   - Red `1/1` artifact-creature Treasure retains its mana ability (with CR 302.6
     summoning sickness on entry until untap/haste).
   - Food token with added `"{T}: Draw a card."` retains both abilities.
   - Legendary `3/3` colorless Walker named `"Rick"` with menace enforces color,
     Menace, Legend Rule, and CR 707.2 copyability of modified characteristics.
   - Instant/sorcery modification on a predefined token is blocked by CR 111.5
     (creating zero tokens and zero *Chatterfang* bonus tokens).
5. **Token Replacements, Layer-3 `HasTextChange`, 3-Player FFA, 2HG & Replay Determinism**.
-/

namespace Mtg.Engine.Tests.PredefinedTokens

open Mtg.Engine
open Mtg.Engine.Catalog
open Mtg.Engine.Tests

private def ptMain : Game :=
  emptyHand (emptyHand miniAfterDraw ⟨0⟩) ⟨1⟩

private def ptPassAll (g : Game) : Game := Id.run do
  let mut cur := g
  for _ in [0:40] do
    if cur.over || cur.pending != .none || cur.stack.isEmpty then break
    match cur.actor with
    | none => break
    | some p =>
      match cur.apply p .pass with
      | .ok g' => cur := g'
      | .error _ => break
  return cur

private def ptReplayOk (g : Game) : Bool :=
  Game.replayEvents g.events == g

private def ptRoundTripOk (lines : List String) : Bool :=
  let srcText := String.intercalate "\n" lines
  match parseOracleCard srcText with
  | .error _ => false
  | .ok card =>
    match parseOracleCard (renderFullOracle card) with
    | .error _ => false
    | .ok reparsed => card == reparsed

private def ptCastUntargeted (g : Game) (caster : PlayerId) (spell : CardDef) : Game :=
  let g0 := addToHand g spell caster
  let g1 := mustApply g0 caster (.cast (handCardNamed g0 caster spell.name).id)
  let g2 := if g1.pending == .none then g1 else mustApply g1 caster .pay
  ptPassAll g2

private def ptCastTargeted (g : Game) (caster : PlayerId) (spell : CardDef) (t : Target) : Game :=
  let g0 := addToHand g spell caster
  let g1 := proposeTargeted g0 caster (handCardNamed g0 caster spell.name).id t
  let g2 := if g1.pending == .none then g1 else mustApply g1 caster .pay
  ptPassAll g2

/-! ### 1. Oracle Parser & Canonical `ToOracle` Round-Trip -/

private def walkerSingleSpell : CardDef :=
  fromOracle [
    "Summon Walker",
    "{1}{B}",
    "Sorcery",
    "Create a Walker token."
  ]

private def walkerThreeOppSpell : CardDef :=
  fromOracle [
    "Daryl's Horde",
    "{2}{G}",
    "Sorcery",
    "Target opponent creates three Walker tokens."
  ]

private def walkerTappedSpell : CardDef :=
  fromOracle [
    "Restless Dead",
    "{2}{B}",
    "Sorcery",
    "Create two tapped Walker tokens."
  ]

private def walkerTappedAttackingSpell : CardDef :=
  fromOracle [
    "Ambush Walkers",
    "{2}{B}",
    "Instant",
    "Create a Walker token that's tapped and attacking."
  ]

private def walkerModMenaceSpell : CardDef :=
  fromOracle [
    "Menacing Walker",
    "{2}{B}",
    "Sorcery",
    "Create a 3/3 Walker token with menace."
  ]

private def walkerModRickSpell : CardDef :=
  fromOracle [
    "Colorless Rick",
    "{3}",
    "Sorcery",
    "Create a legendary 3/3 colorless Walker token named Rick with menace."
  ]

private def treasureModCreatureSpell : CardDef :=
  fromOracle [
    "Living Gold",
    "{1}{R}",
    "Sorcery",
    "Create a Treasure token that's a 1/1 red creature in addition to its other types."
  ]

private def treasureModRedSpell : CardDef :=
  fromOracle [
    "Crimson Hoard",
    "{R}",
    "Sorcery",
    "Create a red Treasure token."
  ]

private def foodModDrawSpell : CardDef :=
  fromOracle [
    "Arcane Feast",
    "{1}{U}",
    "Sorcery",
    "Create a Food token with \"{T}: Draw a card.\""
  ]

private def goldberrySpell : CardDef :=
  fromOracle [
    "Goldberry's Gift",
    "{1}{G}",
    "Sorcery",
    "Create Goldberry, a legendary Treasure token."
  ]

private def walkerModTappedAtkSpell : CardDef :=
  fromOracle [
    "Charging Walker",
    "{2}{B}",
    "Instant",
    "Create a tapped and attacking Walker token, except it has menace."
  ]

private def customWalkerSpell : CardDef :=
  fromOracle [
    "Explicit Zombie",
    "{1}{B}",
    "Sorcery",
    "Create a 2/2 black Zombie creature token named Walker."
  ]

private def customSculptureTreasureSpell : CardDef :=
  fromOracle [
    "Sculpted Hoard",
    "{2}",
    "Sorcery",
    "Create a 1/1 colorless Sculpture Treasure artifact creature token."
  ]

-- Round-trip and AST verification for Walker and modified predefined tokens.
#guard ptRoundTripOk [
  "Summon Walker", "{1}{B}", "Sorcery",
  "Create a Walker token."
]
#guard ptRoundTripOk [
  "Daryl's Horde", "{2}{G}", "Sorcery",
  "Target opponent creates three Walker tokens."
]
#guard ptRoundTripOk [
  "Restless Dead", "{2}{B}", "Sorcery",
  "Create two tapped Walker tokens."
]
#guard ptRoundTripOk [
  "Ambush Walkers", "{2}{B}", "Instant",
  "Create a Walker token that's tapped and attacking."
]
#guard ptRoundTripOk [
  "Counter Walker", "{2}{B}", "Sorcery",
  "Create a Walker token with a +1/+1 counter on it."
]
#guard ptRoundTripOk [
  "Hasty Walker", "{2}{B}", "Sorcery",
  "Create a Walker token with haste until end of turn."
]
#guard ptRoundTripOk [
  "Menacing Walker", "{2}{B}", "Sorcery",
  "Create a 3/3 Walker token with menace."
]
#guard ptRoundTripOk [
  "Colorless Rick", "{3}", "Sorcery",
  "Create a legendary 3/3 colorless Walker token named Rick with menace."
]
#guard ptRoundTripOk [
  "Living Gold", "{1}{R}", "Sorcery",
  "Create a Treasure token that's a 1/1 red creature in addition to its other types."
]
#guard ptRoundTripOk [
  "Crimson Hoard", "{R}", "Sorcery",
  "Create a red Treasure token."
]
#guard ptRoundTripOk [
  "Arcane Feast", "{1}{U}", "Sorcery",
  "Create a Food token with \"{T}: Draw a card.\""
]
#guard ptRoundTripOk [
  "Goldberry's Gift", "{1}{G}", "Sorcery",
  "Create Goldberry, a legendary Treasure token."
]
#guard ptRoundTripOk [
  "Charging Walker", "{2}{B}", "Instant",
  "Create a tapped and attacking Walker token, except it has menace."
]
#guard ptRoundTripOk [
  "White Black Walker", "{W}{B}", "Sorcery",
  "Create a white and black Walker token."
]

-- AST verification: predefined vs custom disambiguation.
#guard
  match walkerSingleSpell.spellAbility with
  | some sa => sa.effect.body == .create (.tokens .you (.const 1) (.predefined .walker #[]) {})
  | none => false

#guard
  match customWalkerSpell.spellAbility with
  | some sa =>
    match sa.effect.body with
    | .create (.tokens _ _ (.custom cs) _) =>
      Game.customTokenPrinted? cs == some Game.walkerToken
    | _ => false
  | none => false

#guard
  match customSculptureTreasureSpell.spellAbility with
  | some sa =>
    match sa.effect.body with
    | .create (.tokens _ _ (.custom _) _) => true
    | _ => false
  | none => false

-- Every one of the 22 CR 111.10a–x predefined tokens round-trips cleanly from Oracle text.
#guard
  PredefinedToken.cr111_10All.all fun pt =>
    let line :=
      if pt.isRole then s!"Create a {pt.oracleNoun} attached to target creature you control."
      else s!"Create a {pt.oracleNoun}."
    ptRoundTripOk [s!"Test {pt.name}", "{1}", "Sorcery", line]

-- Negative disambiguation: "blue Jace planeswalker token" stays `.jace`, not `.walker`.
#guard
  match parseOracleCard "Jace Maker\n{1}{U}\nSorcery\nCreate a blue Jace planeswalker token." with
  | .ok card =>
    match card.spellAbility with
    | some sa =>
      match sa.effect.body with
      | .create (.tokens _ _ spec _) => spec == TokenSpec.jace
      | _ => false
    | none => false
  | .error _ => false

/-! ### 2. CR 111.10d Walker Token Runtime Gameplay -/

-- 2a. Cast "Create a Walker token." -> 2/2 black Zombie creature token named Walker.
#guard
  let g0 := withBlackMana ptMain ⟨0⟩ 2
  let g1 := ptCastUntargeted g0 ⟨0⟩ walkerSingleSpell
  let walkers := g1.battlefield.filter (fun o => g1.name o == "Walker")
  match walkers[0]? with
  | some w =>
    walkers.size == 1 &&
    w.printed.isToken &&
    w.owner == ⟨0⟩ &&
    g1.controllerOf w == some ⟨0⟩ &&
    g1.colors w == ColorSet.singleton .black &&
    g1.types w == #[.creature] &&
    g1.subtypes w == #[.zombie] &&
    g1.power w == 2 &&
    g1.toughness w == 2 &&
    g1.objectManaValue w == 0 &&
    !w.status.tapped &&
    w.status.summoningSick &&
    ptReplayOk g1
  | none => false

-- 2b. Opponent-created Walker tokens (Daryl-style): opponent owns and controls all three.
#guard
  let g0 := withGreenMana ptMain ⟨0⟩ 3
  let g1 := ptCastTargeted g0 ⟨0⟩ walkerThreeOppSpell (.player ⟨1⟩)
  let walkers := g1.battlefield.filter (fun o => g1.name o == "Walker")
  walkers.size == 3 &&
  walkers.all (fun w =>
    w.printed.isToken && w.owner == ⟨1⟩ && g1.controllerOf w == some ⟨1⟩ &&
    g1.colors w == ColorSet.singleton .black && g1.power w == 2 && g1.toughness w == 2 &&
    g1.hasSubtype w .zombie) &&
  ptReplayOk g1

-- 2c. Color & subtype interaction: Walker is black (illegal for "Destroy target nonblack
-- creature", legal for "Destroy target black creature") and gets buffed by a Zombie lord.
#guard
  let doomBlade : CardDef := fromOracle [
    "Test Doom Blade", "{1}{B}", "Instant", "Destroy target nonblack creature."
  ]
  let darkBane : CardDef := fromOracle [
    "Test Black Removal", "{1}{B}", "Instant", "Destroy target black creature."
  ]
  let zombieLord : CardDef := fromOracle [
    "Test Zombie Lord", "{2}{B}", "Creature — Zombie", "2/2",
    "Other Zombies you control get +1/+1."
  ]
  let g0 := addPermanent ptMain zombieLord ⟨0⟩ ⟨0⟩
  let g1 := (g0.createKindTokens ⟨0⟩ .walker 1).receivePriority ⟨0⟩
  match g1.battlefield.find? (fun o => g1.name o == "Walker") with
  | none => false
  | some w =>
    let buffed := g1.power w == 3 && g1.toughness w == 3
    let g2 := withBlackMana (addToHand g1 doomBlade ⟨0⟩) ⟨0⟩ 2
    let doomCard := handCardNamed g2 ⟨0⟩ "Test Doom Blade"
    let doomIllegal := !g2.canCast ⟨0⟩ doomCard
    let g3 := withBlackMana g1 ⟨0⟩ 2
    let g4 := ptCastTargeted g3 ⟨0⟩ darkBane (.permanent w.id)
    -- Walker destroyed -> moved to graveyard -> ceased to exist by CR 111.7 / 704.5d SBA.
    let gone := g4.findObject? w.id |>.isNone
    buffed && doomIllegal && gone && ptReplayOk g4

-- 2d. Tapped Walker tokens and tapped-and-attacking Walker token in combat.
#guard
  let g0 := withBlackMana ptMain ⟨0⟩ 3
  let g1 := ptCastUntargeted g0 ⟨0⟩ walkerTappedSpell
  let ws := g1.battlefield.filter (fun o => g1.name o == "Walker")
  let tappedOk := ws.size == 2 && ws.all (fun w => w.status.tapped && g1.power w == 2)
  let hastyBear : CardDef := fromOracle [
    "Hasty Attacker", "{1}{R}", "Creature — Bear", "2/2", "Haste"
  ]
  let gAtkPre := addPermanent ptMain hastyBear ⟨0⟩ ⟨0⟩
  let bearId := (gAtkPre.battlefield.find? (fun o => gAtkPre.name o == "Hasty Attacker")).get!.id
  let gAtk0 := skipToPending gAtkPre .declareAttackers 40
  let gAtk1 := mustApply gAtk0 ⟨0⟩ (.declareAttackers #[bearId])
  let gAtk2 := withBlackMana gAtk1 ⟨0⟩ 3
  let gAtk3 := ptCastUntargeted gAtk2 ⟨0⟩ walkerTappedAttackingSpell
  let atkWalkers := gAtk3.battlefield.filter (fun o => gAtk3.name o == "Walker")
  let atkOk := match atkWalkers[0]? with
    | some w => w.status.tapped && w.status.attackingTarget == some (.player ⟨1⟩)
    | none => false
  tappedOk && atkOk && ptReplayOk g1 && ptReplayOk gAtk3

-- 2e. CR 707.2 / 111.3: Copying a Walker token copies all its printed characteristics.
#guard
  let g0 := (ptMain.createKindTokens ⟨0⟩ .walker 1).receivePriority ⟨0⟩
  match g0.battlefield.find? (fun o => g0.name o == "Walker") with
  | none => false
  | some w =>
    let copySpell : CardDef := fromOracle [
      "Copy Walker", "{2}{U}", "Sorcery",
      "Create a token that's a copy of target creature you control."
    ]
    let g1 := withBlueMana g0 ⟨0⟩ 3
    let g2 := ptCastTargeted g1 ⟨0⟩ copySpell (.permanent w.id)
    let ws := g2.battlefield.filter (fun o => g2.name o == "Walker")
    ws.size == 2 &&
    ws.all (fun x =>
      x.printed.isToken && g2.colors x == ColorSet.singleton .black &&
      g2.types x == #[.creature] && g2.subtypes x == #[.zombie] &&
      g2.power x == 2 && g2.toughness x == 2 && g2.objectManaValue x == 0) &&
    ptReplayOk g2

/-! ### 3. Complete CR 111.10a–x All-22 Predefined Tokens Runtime Verification -/

-- 3a. All 22 CR 111.10a–x predefined tokens create cleanly on the battlefield with exact
-- evaluated characteristics (Roles attached to a host creature).
#guard
  let bear : CardDef := fromOracle [
    "Test Bear", "{1}{G}", "Creature — Bear", "2/2"
  ]
  PredefinedToken.cr111_10All.all fun pt =>
    let g0 := addPermanent ptMain bear ⟨0⟩ ⟨0⟩
    match g0.battlefield.find? (fun o => g0.name o == "Test Bear") with
    | none => false
    | some host =>
      let attachHost? := if pt.isRole then some host.id else none
      let g1 := (g0.createKindTokens ⟨0⟩ (.predefined pt #[]) 1 (attachToHost := attachHost?)).receivePriority ⟨0⟩
      let printed := Game.predefinedTokenPrinted pt
      match g1.battlefield.find? (fun o => o.id != host.id) with
      | none => false
      | some tok =>
        tok.printed.isToken &&
        g1.name tok == printed.name &&
        g1.colors tok == printed.colors &&
        g1.types tok == printed.types &&
        g1.subtypes tok == printed.subtypes &&
        g1.objectManaValue tok == 0 &&
        (!pt.isRole || tok.attachedTo == some host.id)

-- 3b. Treasure (111.10a), Food (111.10b), and tap-free Gold while tapped (111.10c).
#guard
  -- Treasure: tap + sacrifice adds chosen color mana (mana ability, CR 605.3).
  let gT0 := (ptMain.createKindTokens ⟨0⟩ .treasure 1).receivePriority ⟨0⟩
  let treasureOk :=
    match gT0.battlefield.find? (fun o => gT0.name o == "Treasure") with
    | none => false
    | some tr =>
      match gT0.apply ⟨0⟩ (.activateManaAbility tr.id 0 #[.colored .red]) with
      | .ok gT1 =>
        (gT1.findObject? tr.id).isNone &&
        (gT1.findPlayer? ⟨0⟩).any (fun pl => pl.manaPool.get (.colored .red) == 1)
      | .error _ => false
  -- Food: {2}, {T}, sacrifice gains 3 life.
  let gF0 := withGreenMana ((ptMain.createKindTokens ⟨0⟩ .food 1).receivePriority ⟨0⟩) ⟨0⟩ 2
  let foodOk :=
    match gF0.battlefield.find? (fun o => gF0.name o == "Food") with
    | none => false
    | some fd =>
      let gF1 := mustApply gF0 ⟨0⟩ (.activate fd.id 0)
      let gF2 := ptPassAll (mustApply gF1 ⟨0⟩ .pay)
      (gF2.findObject? fd.id).isNone &&
      (gF2.findPlayer? ⟨0⟩).any (fun pl => pl.life == 23)
  -- Gold (CR 111.10c): enters TAPPED and can STILL be sacrificed for mana without {T}.
  let gG0 := (ptMain.createKindTokens ⟨0⟩ .gold 1 (tapped := true)).receivePriority ⟨0⟩
  let goldOk :=
    match gG0.battlefield.find? (fun o => gG0.name o == "Gold") with
    | none => false
    | some gd =>
      gd.status.tapped &&
      match gG0.apply ⟨0⟩ (.activateManaAbility gd.id 0 #[.colored .blue]) with
      | .ok gG1 =>
        (gG1.findObject? gd.id).isNone &&
        (gG1.findPlayer? ⟨0⟩).any (fun pl => pl.manaPool.get (.colored .blue) == 1)
      | .error _ => false
  treasureOk && foodOk && goldOk

-- 3c. Powerstone (111.10h) & Vibranium (111.10w: indestructible + nonartifact restriction)
-- & Heartwood (111.10x: red & green, adds {R} or {G}).
#guard
  -- Vibranium survives "Destroy target artifact" via indestructible and adds restricted {C}.
  let shatter : CardDef := fromOracle [
    "Test Shatter", "{1}{R}", "Instant", "Destroy target artifact."
  ]
  let gV0 := (ptMain.createKindTokens ⟨0⟩ .vibranium 1).receivePriority ⟨0⟩
  let vibraniumOk :=
    match gV0.battlefield.find? (fun o => gV0.name o == "Vibranium") with
    | none => false
    | some vib =>
      let gV1 := withRedMana gV0 ⟨0⟩ 2
      let gV2 := ptCastTargeted gV1 ⟨0⟩ shatter (.permanent vib.id)
      let survived := gV2.battlefield.any (·.id == vib.id)
      let gV3 := mustApply gV2 ⟨0⟩ (.activateManaAbility vib.id 0 #[.colorless])
      let hasRestrictedC :=
        (gV3.findPlayer? ⟨0⟩).any fun pl =>
          pl.manaPool.units.any fun u =>
            u.mana == ManaType.colorless && u.restriction == some .cantNonartifact
      survived && gV2.hasIndestructible vib && hasRestrictedC
  -- Heartwood is red and green and adds {R} or {G}.
  let gH0 := (ptMain.createKindTokens ⟨0⟩ .heartwood 1).receivePriority ⟨0⟩
  let heartwoodOk :=
    match gH0.battlefield.find? (fun o => gH0.name o == "Heartwood") with
    | none => false
    | some hw =>
      gH0.colors hw == ((ColorSet.singleton .red).insert .green) &&
      match gH0.apply ⟨0⟩ (.activateManaAbility hw.id 0 #[.colored .green]) with
      | .ok gH1 =>
        (gH1.findPlayer? ⟨0⟩).any (fun pl => pl.manaPool.get (.colored .green) == 1)
      | .error _ => false
  vibraniumOk && heartwoodOk

-- 3d. Incubator (111.10i) transforms into 0/0 Phyrexian Token boosted by +1/+1 counters.
#guard
  let g0 := withGreenMana ((ptMain.createKindTokens ⟨0⟩ .incubator 1
    (extraCounters := #[(.plusOnePlusOne, 3)])).receivePriority ⟨0⟩) ⟨0⟩ 2
  match g0.battlefield.find? (fun o => g0.name o == "Incubator") with
  | none => false
  | some inc =>
    let g1 := mustApply g0 ⟨0⟩ (.activate inc.id 0)
    let g2 := ptPassAll (mustApply g1 ⟨0⟩ .pay)
    match g2.findObject? inc.id with
    | none => false
    | some tf =>
      g2.name tf == "Phyrexian Token" &&
      g2.isArtifact tf && g2.isCreature tf &&
      g2.hasSubtype tf .phyrexian &&
      g2.colors tf == ColorSet.empty &&
      g2.power tf == 3 && g2.toughness tf == 3 &&
      ptReplayOk g2

-- 3e. Wicked Role (111.10q) + Monster Role (111.10k) + CR 303.7 Role SBA:
-- attaching Monster Role after Wicked Role replaces Wicked Role and triggers Wicked's
-- "When this token is put into a graveyard from the battlefield, each opponent loses 1 life."
#guard
  let bear : CardDef := fromOracle [
    "Role Host Bear", "{1}{G}", "Creature — Bear", "2/2"
  ]
  let g0 := addPermanent ptMain bear ⟨0⟩ ⟨0⟩
  match g0.battlefield.find? (fun o => g0.name o == "Role Host Bear") with
  | none => false
  | some host =>
    let g1 := (g0.createKindTokens ⟨0⟩ .wickedRole 1 (attachToHost := some host.id)).receivePriority ⟨0⟩
    let wickedOk := g1.power host == 3 && g1.toughness host == 3
    let g2 := (g1.createKindTokens ⟨0⟩ .monsterRole 1 (attachToHost := some host.id)).receivePriority ⟨0⟩
    let g3 := ptPassAll g2
    let monsterOk :=
      g3.power host == 3 && g3.toughness host == 3 &&
      g3.hasTrample host &&
      (g3.battlefield.filter (fun o => g3.hasSubtype o .role)).size == 1 &&
      (g3.findPlayer? ⟨1⟩).any (fun pl => pl.life == 19)
    wickedOk && monsterOk && ptReplayOk g3

-- 3f. Remaining CR 111.10a–x Roles (Cursed 111.10j, Royal 111.10m, Sorcerer 111.10n,
-- Virtuous 111.10p, Young Hero 111.10r) live Layer-6/7 effects.
#guard
  let beast : CardDef := fromOracle [
    "Role Host Beast", "{3}{G}", "Creature — Beast", "4/4"
  ]
  let g0 := addPermanent ptMain beast ⟨0⟩ ⟨0⟩
  match g0.battlefield.find? (fun o => g0.name o == "Role Host Beast") with
  | none => false
  | some host =>
    -- Cursed Role sets base P/T to 1/1.
    let gC := (g0.createKindTokens ⟨0⟩ .cursedRole 1 (attachToHost := some host.id)).receivePriority ⟨0⟩
    let cursedOk := gC.power host == 1 && gC.toughness host == 1
    -- Royal Role gives +1/+1 and ward {1}.
    let gR := (g0.createKindTokens ⟨0⟩ .royalRole 1 (attachToHost := some host.id)).receivePriority ⟨0⟩
    let royalOk := gR.power host == 5 && gR.toughness host == 5 &&
      !(gR.wardCostsOn host).isEmpty
    -- Sorcerer Role gives +1/+1 and attack scry trigger.
    let gS := (g0.createKindTokens ⟨0⟩ .sorcererRole 1 (attachToHost := some host.id)).receivePriority ⟨0⟩
    let sorcererOk := gS.power host == 5 && gS.toughness host == 5 &&
      !(gS.triggeredAbilities host).isEmpty
    -- Virtuous Role gives +1/+1 for each enchantment you control (counting itself -> 5/5).
    let gV := (g0.createKindTokens ⟨0⟩ .virtuousRole 1 (attachToHost := some host.id)).receivePriority ⟨0⟩
    let virtuousOk := gV.power host == 5 && gV.toughness host == 5
    -- Young Hero Role grants the toughness <= 3 attack trigger.
    let gY := (g0.createKindTokens ⟨0⟩ .youngHeroRole 1 (attachToHost := some host.id)).receivePriority ⟨0⟩
    let youngHeroOk := gY.power host == 4 && gY.toughness host == 4 &&
      !(gY.triggeredAbilities host).isEmpty
    cursedOk && royalOk && sorcererOk && virtuousOk && youngHeroOk && ptReplayOk gC

-- 3g-i. Shard (111.10e): {2}, Sacrifice -> scry 1, then draw a card.
#guard
  let gSh0 := withGreenMana ((ptMain.createKindTokens ⟨0⟩ .shard 1).receivePriority ⟨0⟩) ⟨0⟩ 2
  match gSh0.battlefield.find? (fun o => gSh0.name o == "Shard") with
  | none => false
  | some sh =>
    let hb := (gSh0.handObjects ⟨0⟩).size
    let gSh1 := mustApply gSh0 ⟨0⟩ (.activate sh.id 0)
    let gSh2 := ptPassAll (mustApply gSh1 ⟨0⟩ .pay)
    let gSh3 :=
      match gSh2.pending with
      | .scry p n _ => ptPassAll (mustApply gSh2 p (.scry (gSh2.scryLookedIds p n) #[]))
      | _ => gSh2
    (gSh3.findObject? sh.id).isNone && (gSh3.handObjects ⟨0⟩).size == hb + 1

-- 3g-ii. Clue (111.10f): {2}, Sacrifice -> draw 1.
#guard
  let gCl0 := withGreenMana ((ptMain.createKindTokens ⟨0⟩ .clue 1).receivePriority ⟨0⟩) ⟨0⟩ 2
  match gCl0.battlefield.find? (fun o => gCl0.name o == "Clue") with
  | none => false
  | some cl =>
    let hb := (gCl0.handObjects ⟨0⟩).size
    let gCl1 := mustApply gCl0 ⟨0⟩ (.activate cl.id 0)
    let gCl2 := ptPassAll (mustApply gCl1 ⟨0⟩ .pay)
    (gCl2.findObject? cl.id).isNone && (gCl2.handObjects ⟨0⟩).size == hb + 1

-- 3g-iii. Blood (111.10g): {1}, {T}, Discard a card, Sacrifice -> draw 1.
#guard
  let fodder : CardDef := fromOracle ["Blood Fodder", "{G}", "Creature — Elf", "1/1"]
  let gBl0 := withGreenMana (addToHand ((ptMain.createKindTokens ⟨0⟩ .blood 1).receivePriority ⟨0⟩) fodder ⟨0⟩) ⟨0⟩ 1
  match gBl0.battlefield.find? (fun o => gBl0.name o == "Blood") with
  | none => false
  | some bl =>
    let fod := handCardNamed gBl0 ⟨0⟩ "Blood Fodder"
    let hb := (gBl0.handObjects ⟨0⟩).size
    let gBlDone := Id.run do
      let mut cur := mustApply gBl0 ⟨0⟩ (.activate bl.id 0)
      for _ in [0:4] do
        match cur.pending with
        | .activateManaAbilities p => cur := mustApply cur p .pay
        | .resolutionChoice p (.payProposalCost ..) => cur := mustApply cur p (.discard fod.id)
        | .resolutionChoice p (.chooseObjects _) => cur := mustApply cur p (.choosePermanents #[fod.id])
        | _ => break
      return ptPassAll cur
    (gBlDone.findObject? bl.id).isNone &&
    (gBlDone.findPlayer? ⟨0⟩).any (fun pl =>
      pl.graveyard.any (fun id => (gBlDone.findObject? id).any (fun o => gBlDone.name o == "Blood Fodder"))) &&
    (gBlDone.handObjects ⟨0⟩).size == hb

-- 3g-iv. Powerstone (111.10h): {T} adds {C} with `.cantNonartifact` spending restriction —
-- pays to cast an artifact spell (and activated abilities) but CANNOT pay to cast a nonartifact
-- spell (CR 734.1 proposal reversal keeps the nonartifact spell in hand and leaves mana unspent).
#guard
  let artSpell : CardDef := fromOracle ["Test Bauble", "{1}", "Artifact"]
  let nonArtSpell : CardDef := fromOracle ["Test Vanilla", "{1}", "Creature — Human", "1/1"]
  let gP0 := (ptMain.createKindTokens ⟨0⟩ .powerstone 1).receivePriority ⟨0⟩
  match gP0.battlefield.find? (fun o => gP0.name o == "Powerstone") with
  | none => false
  | some ps =>
    let gP1 := mustApply gP0 ⟨0⟩ (.activateManaAbility ps.id 0 #[.colorless])
    let poolOk :=
      (gP1.findPlayer? ⟨0⟩).any fun pl =>
        pl.manaPool.canPay (ManaCost.ofGeneric 1) (spend := ManaSpend.forSpell #[.artifact]) &&
        !pl.manaPool.canPay (ManaCost.ofGeneric 1) (spend := ManaSpend.forSpell #[.creature]) &&
        pl.manaPool.canPay (ManaCost.ofGeneric 1)
    let gPArt := addToHand gP1 artSpell ⟨0⟩
    let gPNon := addToHand gP1 nonArtSpell ⟨0⟩
    let artC := handCardNamed gPArt ⟨0⟩ "Test Bauble"
    let nonC := handCardNamed gPNon ⟨0⟩ "Test Vanilla"
    let artCastOk :=
      match gPArt.apply ⟨0⟩ (.cast artC.id) with
      | .ok gPArt1 =>
        match gPArt1.apply ⟨0⟩ .pay with
        | .ok gPArt2 =>
          let gPArt3 := ptPassAll gPArt2
          gPArt3.battlefield.any (fun o => gPArt3.name o == "Test Bauble")
        | .error _ => false
      | .error _ => false
    let nonArtBlockedOk :=
      match gPNon.apply ⟨0⟩ (.cast nonC.id) with
      | .ok gPNon1 =>
        match gPNon1.apply ⟨0⟩ .pay with
        | .error _ => true
        | .ok gPNon2 =>
          -- CR 734.1 illegal-proposal reversal returns Test Vanilla to hand & preserves {C}.
          (gPNon2.handObjects ⟨0⟩).any (·.id == nonC.id) &&
          !(gPNon2.battlefield.any (·.id == nonC.id)) &&
          gPNon2.stack.isEmpty &&
          (gPNon2.findPlayer? ⟨0⟩).any (fun pl => pl.manaPool.get .colorless == 1)
      | .error _ => true
    poolOk && artCastOk && nonArtBlockedOk

-- 3g-v. Map (111.10s): {1}, {T}, Sacrifice -> target creature you control explores.
#guard
  let scout : CardDef := fromOracle ["Map Scout", "{1}{G}", "Creature — Scout", "2/2"]
  let gMp0 := withGreenMana (((addPermanent ptMain scout ⟨0⟩ ⟨0⟩).createKindTokens ⟨0⟩ .map 1).receivePriority ⟨0⟩) ⟨0⟩ 1
  match gMp0.battlefield.find? (fun o => gMp0.name o == "Map"),
        gMp0.battlefield.find? (fun o => gMp0.name o == "Map Scout") with
  | some mp, some sc =>
    let gMp1 := mustApply gMp0 ⟨0⟩ (.activate mp.id 0)
    let gMp2 := mustApply gMp1 ⟨0⟩ (.target (.permanent sc.id))
    let gMp3 := ptPassAll (mustApply gMp2 ⟨0⟩ .pay)
    let gMp4 :=
      match gMp3.pending with
      | .resolutionChoice p (.chooseBool ..) => ptPassAll (mustApply gMp3 p .decline)
      | _ => gMp3
    (gMp4.findObject? mp.id).isNone &&
    -- Explore either drew a land into hand or put a +1/+1 counter on Map Scout.
    ((gMp4.handObjects ⟨0⟩).size > (gMp0.handObjects ⟨0⟩).size ||
      (gMp4.findObject? sc.id).any (fun sc' => gMp4.power sc' == 3 && gMp4.toughness sc' == 3))
  | _, _ => false

-- 3g-vi. Junk (111.10t): {T}, Sacrifice -> exiles top card of library with play permission this turn.
#guard
  let gJ0 := (ptMain.createKindTokens ⟨0⟩ .junk 1).receivePriority ⟨0⟩
  match gJ0.battlefield.find? (fun o => gJ0.name o == "Junk") with
  | none => false
  | some jk =>
    let exBefore := (gJ0.zoneObjects .exile).size
    let gJ1 := ptPassAll (mustApply gJ0 ⟨0⟩ (.activate jk.id 0))
    (gJ1.findObject? jk.id).isNone && (gJ1.zoneObjects .exile).size == exBefore + 1

-- 3g-vii. Lander (111.10u): {2}, {T}, Sacrifice -> search library for a basic land card,
-- put it onto the battlefield tapped, then shuffle.
#guard
  let gL0 := withGreenMana ((ptMain.createKindTokens ⟨0⟩ .lander 1).receivePriority ⟨0⟩) ⟨0⟩ 2
  match gL0.battlefield.find? (fun o => gL0.name o == "Lander") with
  | none => false
  | some ld =>
    let landsBefore := (gL0.battlefield.filter (fun o => gL0.isLand o)).size
    let gL1 := mustApply gL0 ⟨0⟩ (.activate ld.id 0)
    let gL2 := ptPassAll (mustApply gL1 ⟨0⟩ .pay)
    let gL3 :=
      match gL2.pending with
      | .resolutionChoice p (.chooseObjects spec) =>
        if h : 0 < spec.candidates.size then
          ptPassAll (mustApply gL2 p (.choosePermanents #[spec.candidates[0]]))
        else ptPassAll (mustApply gL2 p .decline)
      | _ => gL2
    (gL3.findObject? ld.id).isNone &&
    (gL3.battlefield.filter (fun o => gL3.isLand o && o.status.tapped)).size >= landsBefore + 1

-- 3g-viii. Mutagen (111.10v): {1}, {T}, Sacrifice -> +1/+1 counter on target creature.
#guard
  let targetBear : CardDef := fromOracle ["Mutagen Target", "{1}{G}", "Creature — Bear", "2/2"]
  let gM0 := withGreenMana (((addPermanent ptMain targetBear ⟨0⟩ ⟨0⟩).createKindTokens ⟨0⟩ .mutagen 1).receivePriority ⟨0⟩) ⟨0⟩ 1
  match gM0.battlefield.find? (fun o => gM0.name o == "Mutagen"),
        gM0.battlefield.find? (fun o => gM0.name o == "Mutagen Target") with
  | some mutTok, some tgt =>
    let gM1 := mustApply gM0 ⟨0⟩ (.activate mutTok.id 0)
    let gM2 := mustApply gM1 ⟨0⟩ (.target (.permanent tgt.id))
    let gM3 := ptPassAll (mustApply gM2 ⟨0⟩ .pay)
    (gM3.findObject? mutTok.id).isNone &&
    match gM3.findObject? tgt.id with
    | some tgt' => gM3.power tgt' == 3 && gM3.toughness tgt' == 3
    | none => false
  | _, _ => false

/-! ### 4. CR 111.10 Sentence-3 Modified Predefined Tokens & CR 111.5 Guard -/

-- 4a. Treasure token modified to be a 1/1 red creature in addition to its other types:
-- keeps Treasure subtype, Artifact type, and mana ability; respects CR 302.6 summoning
-- sickness for `{T}` until sickness clears, then taps and sacrifices for colored mana.
#guard
  let g0 := withRedMana ptMain ⟨0⟩ 2
  let g1 := ptCastUntargeted g0 ⟨0⟩ treasureModCreatureSpell
  match g1.battlefield.find? (fun o => g1.name o == "Treasure") with
  | none => false
  | some tr =>
    let statsOk :=
      tr.printed.isToken &&
      g1.colors tr == ColorSet.singleton .red &&
      g1.isArtifact tr && g1.isCreature tr &&
      g1.hasSubtype tr .treasure &&
      g1.power tr == 1 && g1.toughness tr == 1 &&
      -- Summoning sick creature cannot tap on entry (CR 302.6).
      (match g1.apply ⟨0⟩ (.activateManaAbility tr.id 0 #[.colored .black]) with
       | .error _ => true | .ok _ => false)
    -- Clear summoning sickness (next turn) and activate Treasure's retained mana ability.
    let g2 := g1.clearSummoningSickFor ⟨0⟩
    let actOk :=
      match g2.apply ⟨0⟩ (.activateManaAbility tr.id 0 #[.colored .black]) with
      | .ok g3 =>
        (g3.findObject? tr.id).isNone &&
        (g3.findPlayer? ⟨0⟩).any (fun pl => pl.manaPool.get (.colored .black) == 1)
      | .error _ => false
    statsOk && actOk && ptReplayOk g1

-- 4b. Food token with added `"{T}: Draw a card."`: retains both Food life-gain ability
-- and the newly added draw ability, and activating the draw ability draws a card.
#guard
  let g0 := withBlueMana ptMain ⟨0⟩ 2
  let g1 := ptCastUntargeted g0 ⟨0⟩ foodModDrawSpell
  match g1.battlefield.find? (fun o => g1.name o == "Food") with
  | none => false
  | some fd =>
    let abs := g1.activatedAbilitiesOf fd
    let handBefore := (g1.handObjects ⟨0⟩).size
    let g2 := ptPassAll (mustApply g1 ⟨0⟩ (.activate fd.id 1))
    abs.size == 2 &&
    g1.isArtifact fd && g1.hasSubtype fd .food &&
    (g2.handObjects ⟨0⟩).size == handBefore + 1 &&
    g2.battlefield.any (·.id == fd.id) &&
    ptReplayOk g2

-- 4c. Legendary 3/3 colorless Walker token named "Rick" with menace:
-- enforces colorless, Menace, Legend Rule on a second Rick, and CR 707.2 copyability.
#guard
  let g0 := withGreenMana ptMain ⟨0⟩ 3
  let g1 := ptCastUntargeted g0 ⟨0⟩ walkerModRickSpell
  match g1.battlefield.find? (fun o => g1.name o == "Rick") with
  | none => false
  | some rick =>
    let rickOk :=
      rick.printed.isToken &&
      g1.isLegendary rick &&
      g1.colors rick == ColorSet.empty &&
      g1.isCreature rick &&
      g1.hasSubtype rick .zombie &&
      g1.power rick == 3 && g1.toughness rick == 3 &&
      g1.hasMenace rick
    -- Creating a second legendary Rick triggers the Legend Rule (CR 704.5j).
    let g2 := withGreenMana g1 ⟨0⟩ 3
    let g3 := ptCastUntargeted g2 ⟨0⟩ walkerModRickSpell
    let legendPrompt :=
      match g3.pending with
      | .chooseLegend p nm ids => p == ⟨0⟩ && nm == "Rick" && ids.size == 2
      | _ => false
    -- Copying Rick via TokenSpec.copyOf copies all modified characteristics (CR 111.3 / 707.2).
    let copyDef? := g1.resolveCopyTokenForObject? rick.id
    let copyOk :=
      match copyDef? with
      | some c =>
        c.name == "Rick" && c.isToken && c.supertypes == #[.legendary] &&
        c.colors == ColorSet.empty && c.power == some (.fixed 3) &&
        c.toughness == some (.fixed 3) && c.keywords.contains Keyword.menace
      | none => false
    rickOk && legendPrompt && copyOk && ptReplayOk g1

-- 4d. Goldberry, a legendary Treasure token (named-first phrasing).
#guard
  let g0 := withGreenMana ptMain ⟨0⟩ 2
  let g1 := ptCastUntargeted g0 ⟨0⟩ goldberrySpell
  match g1.battlefield.find? (fun o => g1.name o == "Goldberry") with
  | none => false
  | some gb =>
    gb.printed.isToken &&
    g1.isLegendary gb &&
    g1.isArtifact gb &&
    g1.hasSubtype gb .treasure &&
    g1.colors gb == ColorSet.empty &&
    (g1.activatedAbilitiesOf gb).contains ActivatedAbility.manaTapSacrificeAnyColor &&
    ptReplayOk g1

-- 4e. CR 111.5 / 304.4 / 307.4: Predefined token modified to type `instant` or `sorcery`
-- creates zero tokens and zero Chatterfang bonus Squirrel tokens.
#guard
  let chatterfang : CardDef := fromOracle [
    "Test Chatterfang", "{2}{G}", "Legendary Creature — Squirrel Warrior", "3/3",
    "If one or more tokens would be created under your control, those tokens plus that many 1/1 green Squirrel creature tokens are created instead."
  ]
  let g0 := addPermanent ptMain chatterfang ⟨0⟩ ⟨0⟩
  let before := g0.battlefield.size
  let g1 := (g0.createKindTokens ⟨0⟩ (.predefined .walker #[.setTypes #[.instant]]) 2).receivePriority ⟨0⟩
  let g2 := (g1.createKindTokens ⟨0⟩ (.predefined .treasure #[.addTypes #[.sorcery]]) 1).receivePriority ⟨0⟩
  g1.battlefield.size == before && g2.battlefield.size == before && ptReplayOk g2

/-! ### 5. Token Replacements, Layer-3 Text Changes, Multiplayer & Replay -/

-- 5a. Token doubler doubles Walker tokens (1 -> 2, 3 -> 6); Chatterfang adds Squirrels.
#guard
  let doubler : CardDef := fromOracle [
    "Test Doubler", "{3}{G}", "Enchantment",
    "If an effect would create one or more tokens under your control, it creates twice that many of those tokens instead."
  ]
  let g0 := addPermanent ptMain doubler ⟨0⟩ ⟨0⟩
  let g1 := (g0.createKindTokens ⟨0⟩ .walker 3).receivePriority ⟨0⟩
  let walkers := g1.battlefield.filter (fun o => g1.name o == "Walker")
  walkers.size == 6 && ptReplayOk g1

-- 5b. CR 612.2 / CR 111.10 Layer-3 text changes:
-- Unmodified "Create a Walker token." is immune to black->blue and Zombie->Goblin text changes
-- (neither "black" nor "Zombie" appears in the spell's text), while "Create a red Treasure
-- token." rewrites red->blue and creates a blue Treasure token.
#guard
  let tcs : Array TextChange := #[.replaceColorWord .black .blue, .replaceCreatureType .zombie .goblin]
  let applySpellTcs (ts : Array TextChange) (c : CardDef) : CardDef :=
    { c with spellAbility := c.spellAbility.map (HasTextChange.applyTextChanges ts) }
  let changedWalkerSpell := applySpellTcs tcs walkerSingleSpell
  let gW0 := withBlackMana ptMain ⟨0⟩ 2
  let gW1 := ptCastUntargeted gW0 ⟨0⟩ changedWalkerSpell
  let walkerImmune :=
    match gW1.battlefield.find? (fun o => gW1.name o == "Walker") with
    | some w => gW1.colors w == ColorSet.singleton .black && gW1.subtypes w == #[.zombie]
    | none => false
  let changedRedTreasSpell :=
    applySpellTcs #[.replaceColorWord .red .blue] treasureModRedSpell
  let gT0 := withRedMana ptMain ⟨0⟩ 1
  let gT1 := ptCastUntargeted gT0 ⟨0⟩ changedRedTreasSpell
  let redTreasChanged :=
    match gT1.battlefield.find? (fun o => gT1.name o == "Treasure") with
    | some tr => gT1.colors tr == ColorSet.singleton .blue && gT1.hasSubtype tr .treasure
    | none => false
  walkerImmune && redTreasChanged && ptReplayOk gW1 && ptReplayOk gT1

-- 5c. 3-player FFA (departed player CR 800.4b creates zero Walker tokens) and
-- Two-Headed Giant (CR 810.5 per-player ownership/control).
#guard
  let gFfa0 := skipTo miniThreePlayer .precombatMain 40
  let gFfa1 := gFfa0.concede ⟨2⟩
  let gFfa2 := (gFfa1.createKindTokens ⟨2⟩ .walker 2).receivePriority ⟨0⟩
  let ffaDepartedOk := (gFfa2.battlefield.filter (fun o => gFfa2.name o == "Walker")).isEmpty
  let g2hg0 := skipTo miniTwoHeadedGiant .precombatMain 40
  let g2hg1 := (g2hg0.createKindTokens ⟨0⟩ .walker 1).receivePriority ⟨0⟩
  let twoHgOk :=
    match g2hg1.battlefield.find? (fun o => g2hg1.name o == "Walker") with
    | some w => w.owner == ⟨0⟩ && g2hg1.controllerOf w == some ⟨0⟩ && !g2hg1.controlledBy w ⟨1⟩
    | none => false
  ffaDepartedOk && twoHgOk && ptReplayOk gFfa2 && ptReplayOk g2hg1

-- 5d. Name-first modified predefined tokens with self-referencing quoted abilities,
-- plural `that are ...` / `, except they're ...` with `their`, and multi-token /
-- dynamic-count / plural inline printing round-trips.
#guard
  let nameFirstRick : List String := [
    "Rick Self Ref", "{2}{B}", "Sorcery",
    "Create Rick, a legendary Walker token with \"Whenever Rick attacks, draw a card.\""
  ]
  let nameFirstGoldberry : List String := [
    "Goldberry Self Ref", "{2}{U}", "Sorcery",
    "Create Goldberry, a legendary Treasure token with \"{T}, Sacrifice Goldberry: Draw a card.\""
  ]
  let pluralTreasThatAre : List String := [
    "Plural Red Treasures", "{3}{R}", "Sorcery",
    "Create two Treasure tokens that are 1/1 red creatures in addition to their other types."
  ]
  let pluralWalkersThatAre : List String := [
    "Plural Artifact Walkers", "{3}{B}", "Sorcery",
    "Create two Walker tokens that are artifacts in addition to their other types."
  ]
  let pluralWalkersExcept : List String := [
    "Plural Except Walkers", "{3}{B}", "Sorcery",
    "Create two Walker tokens, except they're artifacts in addition to their other types."
  ]
  let multiLegWalkerTreas : List String := [
    "Multi Legendary Walker", "{3}{B}", "Sorcery",
    "Create a legendary Walker token and a Treasure token."
  ]
  let multiTreasWalkerMenace : List String := [
    "Multi Menace Walker", "{3}{B}", "Sorcery",
    "Create a Treasure token and a Walker token with menace."
  ]
  let multiRedTreasFoodClue : List String := [
    "Multi Red Trio", "{3}{R}", "Sorcery",
    "Create a red Treasure token, a Food token, and a Clue token."
  ]
  let dynRedTreas : List String := [
    "Dynamic Red Treasures", "{3}{R}", "Sorcery",
    "Create a number of red Treasure tokens equal to the number of creatures you control."
  ]
  let pluralMenaceWalkers : List String := [
    "Plural Menace Walkers", "{3}{B}", "Sorcery",
    "Create two Walker tokens with menace."
  ]
  let allRoundTrips :=
    [nameFirstRick, nameFirstGoldberry, pluralTreasThatAre, pluralWalkersThatAre,
     pluralWalkersExcept, multiLegWalkerTreas, multiTreasWalkerMenace,
     multiRedTreasFoodClue, dynRedTreas, pluralMenaceWalkers].all ptRoundTripOk
  -- Verify inline rendered text has no stray `, except` in multi-token / dynamic / plural forms.
  let cMulti1 := fromOracle multiLegWalkerTreas
  let cMulti2 := fromOracle multiTreasWalkerMenace
  let cMulti3 := fromOracle multiRedTreasFoodClue
  let cDyn := fromOracle dynRedTreas
  let cPlMen := fromOracle pluralMenaceWalkers
  let inlineRenderedOk :=
    !(renderFullOracle cMulti1).contains ", except" &&
    !(renderFullOracle cMulti2).contains ", except" &&
    !(renderFullOracle cMulti3).contains ", except" &&
    !(renderFullOracle cDyn).contains ", except" &&
    !(renderFullOracle cPlMen).contains ", except"
  -- Verify runtime execution of name-first self-referencing Rick & Goldberry and plural `their`.
  let cRick := fromOracle nameFirstRick
  let gR0 := withBlackMana ptMain ⟨0⟩ 3
  let gR1 := ptCastUntargeted gR0 ⟨0⟩ cRick
  let rickRuntimeOk :=
    match gR1.battlefield.find? (fun o => gR1.name o == "Rick") with
    | some o =>
      gR1.isLegendary o && gR1.isCreature o && gR1.hasSubtype o .zombie &&
      o.printed.triggeredAbilities.size == 1 && ptReplayOk gR1
    | none => false
  let cGb := fromOracle nameFirstGoldberry
  let gG0 := withBlueMana ptMain ⟨0⟩ 3
  let gG1 := ptCastUntargeted gG0 ⟨0⟩ cGb
  let gbRuntimeOk :=
    match gG1.battlefield.find? (fun o => gG1.name o == "Goldberry") with
    | some o =>
      gG1.isLegendary o && gG1.isArtifact o && gG1.hasSubtype o .treasure &&
      o.printed.activatedAbilities.size == 2 && ptReplayOk gG1
    | none => false
  let cPlT := fromOracle pluralTreasThatAre
  let gT0 := withRedMana ptMain ⟨0⟩ 4
  let gT1 := ptCastUntargeted gT0 ⟨0⟩ cPlT
  let plTreasOk :=
    let ts := gT1.battlefield.filter (fun o =>
      gT1.hasSubtype o .treasure && gT1.isArtifact o && gT1.isCreature o &&
      gT1.colors o == ColorSet.singleton .red && gT1.power o == 1 && gT1.toughness o == 1)
    ts.size == 2 && ptReplayOk gT1
  allRoundTrips && inlineRenderedOk && rickRuntimeOk && gbRuntimeOk && plTreasOk

-- 5e. Token-creation replacement rules for Walker, Role tokens, and unrecognized-word rejection:
-- Walker `in addition` / `instead` / `one or more` / `twice that many` and Cursed Role
-- `in addition` / `twice that many` / `one of each` all parse, round-trip cleanly via
-- `ptRoundTripOk`, and never match Bear tokens; unrecognized token words return a parse error.
#guard
  let walkerAddLines : List String := [
    "Walker Treasure Doubler", "{2}{B}", "Enchantment",
    "If you would create a Walker token, create a Treasure token in addition."
  ]
  let walkerInsteadLines : List String := [
    "Walker Treasure Swap", "{2}{B}", "Enchantment",
    "If you would create a Walker token, create a Treasure token instead."
  ]
  let walkerOneOrMoreLines : List String := [
    "Walker Batch Bonus", "{2}{B}", "Enchantment",
    "If you would create one or more Walker tokens, instead create those tokens plus an additional Treasure token."
  ]
  let walkerDoubleLines : List String := [
    "Walker Doubler", "{3}{B}", "Enchantment",
    "If one or more Walker tokens would be created under your control, twice that many of those tokens are created instead."
  ]
  let walkerEffectDoubleLines : List String := [
    "Walker Effect Doubler", "{3}{B}", "Enchantment",
    "If an effect would create one or more Walker tokens, it creates twice that many of those tokens instead."
  ]
  let walkerYouDoubleLines : List String := [
    "Walker You Doubler", "{3}{B}", "Enchantment",
    "If you would create one or more Walker tokens, twice that many of those tokens are created instead."
  ]
  let roleAddLines : List String := [
    "Role Treasure Bonus", "{2}{W}", "Enchantment",
    "If you would create a Cursed Role token, create a Treasure token in addition."
  ]
  let roleDoubleLines : List String := [
    "Role Doubler", "{3}{W}", "Enchantment",
    "If one or more Cursed Role tokens would be created under your control, twice that many of those tokens are created instead."
  ]
  let roleSetLines : List String := [
    "Role Walker Manufactor", "{3}", "Artifact Creature — Assembly-Worker", "1/3",
    "If you would create a Cursed Role, Monster Role, or Walker token, instead create one of each."
  ]
  let replRoundTrips :=
    [walkerAddLines, walkerInsteadLines, walkerOneOrMoreLines, walkerDoubleLines,
     walkerEffectDoubleLines, walkerYouDoubleLines,
     roleAddLines, roleDoubleLines, roleSetLines].all ptRoundTripOk
  let walkerAdd : CardDef := fromOracle walkerAddLines
  let walkerInstead : CardDef := fromOracle walkerInsteadLines
  let walkerOneOrMore : CardDef := fromOracle walkerOneOrMoreLines
  let walkerDouble : CardDef := fromOracle walkerDoubleLines
  let walkerEffectDouble : CardDef := fromOracle walkerEffectDoubleLines
  let walkerYouDouble : CardDef := fromOracle walkerYouDoubleLines
  let roleAdd : CardDef := fromOracle roleAddLines
  let roleDouble : CardDef := fromOracle roleDoubleLines
  let roleSet : CardDef := fromOracle roleSetLines
  let unknownRejected : Bool :=
    let badCases : List (List String) := [
      ["Bad Repl", "{2}", "Enchantment",
       "If you would create a Blorgxyz token, create a Treasure token in addition."],
      ["Bad Double", "{3}", "Enchantment",
       "If one or more Blorgxyz tokens would be created under your control, twice that many of those tokens are created instead."],
      ["Bad Triple", "{3}", "Enchantment",
       "If one or more Blorgxyz tokens would be created under your control, three times that many of those tokens are created instead."],
      ["Bad Effect Double", "{3}", "Enchantment",
       "If an effect would create one or more Blorgxyz tokens, it creates twice that many of those tokens instead."],
      ["Bad You Double", "{3}", "Enchantment",
       "If you would create one or more Blorgxyz tokens, twice that many of those tokens are created instead."],
      ["Bad Red Tokens Double", "{3}", "Enchantment",
       "If one or more tokens that are red would be created under your control, twice that many of those tokens are created instead."]
    ]
    badCases.all fun ls =>
      match parseOracleCard (String.intercalate "\n" ls) with
      | .error _ => true
      | .ok _ => false
  let bearSpec : TokenSpec := .custom {
    types := #[.creature], subtypes := #[.bear], colors := ColorSet.singleton .green,
    power? := some (.const 2), toughness? := some (.const 2)
  }
  -- With `walkerAdd` on the battlefield: Bear creates 0 Treasures; Walker creates 1 Treasure.
  let gA0 := addPermanent ptMain walkerAdd ⟨0⟩ ⟨0⟩
  let gA1 := (gA0.createKindTokens ⟨0⟩ bearSpec 1).receivePriority ⟨0⟩
  let bearNoTreas := (gA1.battlefield.filter (fun o => gA1.hasSubtype o .treasure)).isEmpty
  let gA2 := (gA1.createKindTokens ⟨0⟩ .walker 1).receivePriority ⟨0⟩
  let walkerGotTreas := (gA2.battlefield.filter (fun o => gA2.hasSubtype o .treasure)).size == 1
  -- With `walkerInstead` on the battlefield: Bear stays Bear (0 Treasures); Walker becomes Treasure.
  let gI0 := addPermanent ptMain walkerInstead ⟨0⟩ ⟨0⟩
  let gI1 := (gI0.createKindTokens ⟨0⟩ bearSpec 1).receivePriority ⟨0⟩
  let gI2 := (gI1.createKindTokens ⟨0⟩ .walker 1).receivePriority ⟨0⟩
  let insteadOk :=
    (gI1.battlefield.filter (fun o => gI1.hasSubtype o .treasure)).isEmpty &&
    (gI2.battlefield.filter (fun o => gI2.hasSubtype o .treasure)).size == 1 &&
    (gI2.battlefield.filter (fun o => gI2.name o == "Walker")).isEmpty
  -- With `walkerOneOrMore` on the battlefield: Bear creates 0 Treasures; 2 Walkers add 1 Treasure.
  let gM0 := addPermanent ptMain walkerOneOrMore ⟨0⟩ ⟨0⟩
  let gM1 := (gM0.createKindTokens ⟨0⟩ bearSpec 1).receivePriority ⟨0⟩
  let gM2 := (gM1.createKindTokens ⟨0⟩ .walker 2).receivePriority ⟨0⟩
  let oneOrMoreOk :=
    (gM1.battlefield.filter (fun o => gM1.hasSubtype o .treasure)).isEmpty &&
    (gM2.battlefield.filter (fun o => gM2.hasSubtype o .treasure)).size == 1 &&
    (gM2.battlefield.filter (fun o => gM2.name o == "Walker")).size == 2
  -- With `walkerDouble` on the battlefield: Bear -> 1 Bear, Food -> 1 Food, Walker -> 2 Walkers.
  let gD0 := addPermanent ptMain walkerDouble ⟨0⟩ ⟨0⟩
  let gD1 := (gD0.createKindTokens ⟨0⟩ bearSpec 1).receivePriority ⟨0⟩
  let gD2 := (gD1.createKindTokens ⟨0⟩ .food 1).receivePriority ⟨0⟩
  let gD3 := (gD2.createKindTokens ⟨0⟩ .walker 1).receivePriority ⟨0⟩
  let walkerDoubleOk :=
    (gD3.battlefield.filter (fun o => gD3.hasSubtype o .bear)).size == 1 &&
    (gD3.battlefield.filter (fun o => gD3.hasSubtype o .food)).size == 1 &&
    (gD3.battlefield.filter (fun o => gD3.name o == "Walker")).size == 2
  -- With `walkerEffectDouble` (`.any` scope): Bear -> 1, P0 Walker -> 2, P1 Walker -> 2.
  let gE0 := addPermanent ptMain walkerEffectDouble ⟨0⟩ ⟨0⟩
  let gE1 := (gE0.createKindTokens ⟨0⟩ bearSpec 1).receivePriority ⟨0⟩
  let gE2 := (gE1.createKindTokens ⟨0⟩ .walker 1).receivePriority ⟨0⟩
  let gE3 := (gE2.createKindTokens ⟨1⟩ .walker 1).receivePriority ⟨0⟩
  let walkerEffectDoubleOk :=
    (gE3.battlefield.filter (fun o => gE3.hasSubtype o .bear)).size == 1 &&
    (gE3.battlefield.filter (fun o => gE3.name o == "Walker" && gE3.controllerOf o == some ⟨0⟩)).size == 2 &&
    (gE3.battlefield.filter (fun o => gE3.name o == "Walker" && gE3.controllerOf o == some ⟨1⟩)).size == 2
  -- With `walkerYouDouble` (`.you` scope): Bear -> 1, P0 Walker -> 2, P1 Walker -> 1.
  let gY0 := addPermanent ptMain walkerYouDouble ⟨0⟩ ⟨0⟩
  let gY1 := (gY0.createKindTokens ⟨0⟩ bearSpec 1).receivePriority ⟨0⟩
  let gY2 := (gY1.createKindTokens ⟨0⟩ .walker 1).receivePriority ⟨0⟩
  let gY3 := (gY2.createKindTokens ⟨1⟩ .walker 1).receivePriority ⟨0⟩
  let walkerYouDoubleOk :=
    (gY3.battlefield.filter (fun o => gY3.hasSubtype o .bear)).size == 1 &&
    (gY3.battlefield.filter (fun o => gY3.name o == "Walker" && gY3.controllerOf o == some ⟨0⟩)).size == 2 &&
    (gY3.battlefield.filter (fun o => gY3.name o == "Walker" && gY3.controllerOf o == some ⟨1⟩)).size == 1
  -- With `roleAdd` or `roleDouble` on the battlefield: Bear creates 0 Treasures / 1 Bear.
  let gR0 := addPermanent ptMain roleAdd ⟨0⟩ ⟨0⟩
  let gR1 := (gR0.createKindTokens ⟨0⟩ bearSpec 1).receivePriority ⟨0⟩
  let roleNoBear := (gR1.battlefield.filter (fun o => gR1.hasSubtype o .treasure)).isEmpty
  let gRD0 := addPermanent ptMain roleDouble ⟨0⟩ ⟨0⟩
  let gRD1 := (gRD0.createKindTokens ⟨0⟩ bearSpec 1).receivePriority ⟨0⟩
  let roleDoubleNoBear := (gRD1.battlefield.filter (fun o => gRD1.hasSubtype o .bear)).size == 1
  let roleSetParsed := !roleSet.staticAbilities.isEmpty
  replRoundTrips && unknownRejected && bearNoTreas && walkerGotTreas && insteadOk &&
    oneOrMoreOk && walkerDoubleOk && walkerEffectDoubleOk && walkerYouDoubleOk &&
    roleNoBear && roleDoubleNoBear && roleSetParsed &&
    ptReplayOk gA2 && ptReplayOk gI2 && ptReplayOk gM2 && ptReplayOk gD3 &&
    ptReplayOk gE3 && ptReplayOk gY3

-- 5f. Canonical modification ordering, non-commuting `, except` order preservation,
-- and multi-token round-trips with additive and replacing `that's` / `that are` clauses.
#guard
  let cases : List (List String) := [
    ["OO Red Leg Walker", "{2}{B}", "Sorcery",
     "Create a red Walker token, except it's legendary."],
    ["OO Menace Leg Walker", "{2}{B}", "Sorcery",
     "Create a Walker token, except it has menace and it's legendary."],
    ["OO Rick Red Walker", "{2}{B}", "Sorcery",
     "Create Rick, a legendary Walker token, except it's red."],
    ["NonCommuting AddThenSetColor", "{2}{B}", "Sorcery",
     "Create a Walker token, except it's blue in addition to its other colors, it's red."],
    ["NonCommuting DupSetColor", "{2}{B}", "Sorcery",
     "Create a Treasure token, except it's red, it's blue."],
    ["NonCommuting SetArtThenPT", "{2}{B}", "Sorcery",
     "Create a Walker token, except it's an artifact and it loses all other card types, it's 1/1."],
    ["Multi That's Treas Food", "{3}{R}", "Sorcery",
     "Create a Treasure token that's a 1/1 red creature in addition to its other types and a Food token."],
    ["Multi Food That's Treas", "{3}{R}", "Sorcery",
     "Create a Food token and a Treasure token that's a 1/1 red creature in addition to its other types."],
    ["Multi ColorBeforePT Treas Food", "{3}{R}", "Sorcery",
     "Create a red Treasure token that's a 1/1 creature in addition to its other types and a Food token."],
    ["Multi Replacing Goblin Treas Food", "{3}{R}", "Sorcery",
     "Create a Treasure token that's a 1/1 red Goblin creature and a Food token."],
    ["Multi Plural Replacing Goblin Treas Food", "{4}{R}", "Sorcery",
     "Create two Treasure tokens that are 1/1 red Goblin creatures and a Food token."],
    ["Multi AddColorAndSub Walker Food", "{3}{B}", "Sorcery",
     "Create a Walker token that's a red Vampire in addition to its other colors and types and a Food token."],
    ["Multi Plural AddColorAndSub Walker Food", "{4}{B}", "Sorcery",
     "Create two Walker tokens that are red Vampires in addition to their other colors and types and a Food token."],
    ["Multi Leg Artifact Walker Treas", "{3}{B}", "Sorcery",
     "Create a legendary Walker token that's an artifact in addition to its other types and a Treasure token."],
    ["Multi Plural That Are Treas Food", "{4}{R}", "Sorcery",
     "Create two Treasure tokens that are 1/1 red creatures in addition to their other types and a Food token."],
    ["Multi Goblin Treas Food", "{3}{R}", "Sorcery",
     "Create a Treasure token that's a 1/1 red Goblin creature in addition to its other types and a Food token."]
  ]
  cases.all ptRoundTripOk

end Mtg.Engine.Tests.PredefinedTokens
