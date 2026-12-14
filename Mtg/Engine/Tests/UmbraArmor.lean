import Mtg.Engine.Catalog
import Mtg.Engine.Game
import Mtg.Engine.Tests.Common

/-!
# Umbra Armor (CR 702.89)

End-to-end parser, canonical `ToOracle` round-trip, and runtime gameplay tests
covering every aspect of CR 702.89 (`702.89a`, `702.89b`):
- Parser, AST, `MechanicKeyword.umbraArmor`, `Keyword.umbraArmor`, `KeywordTag`,
  `KeywordAbility.isCumulative`, `KeywordAbility.hasUmbraArmor`, `KeywordAbility.expand`,
  `StaticReplacementSpec.umbraArmor`, `KeywordAbility.displayOrder`, `HasTextChange`
  identity (CR 612.1 / 612.2 / 207.2a / 702.1), CR 122.1b non-keyword-counter guard,
  negative parse guards (including legacy printed `"totem armor"` vs. canonical Oracle
  `"umbra armor"` per CR 702.89b), explicit CR 702.89a static wording equivalence
  (`"If enchanted permanent would be destroyed, instead remove all damage marked on it and
  destroy this Aura."`), and `renderFullOracle` structural `BEq CardDef` round-trips
  across verbatim Gatherer Oracle fixtures (*Hyena Umbra*, *Spider Umbra*, *Boar Umbra*,
  *Eel Umbra*, *Bear Umbra*, *Snake Umbra*, *Mammoth Umbra*, *Drake Umbra*, *Eland Umbra*,
  *Crab Umbra*, *Felidar Umbra*, *Dog Umbra*, *Umbra Mystic*), reminder-text, inline,
  duplicate, non-creature Enchant Artifact/Land/Permanent Auras, transforming DFCs, Morph,
  static/Emblem/temporary/mechanic-label (`Max speed —`, `Solved —`, `∞ —`) grants,
  keyword-predicate (`with` / `without umbra armor`), `loseKeywords`, and `cantHaveKeywords`
  Oracle forms
- CR 702.89a core destruction replacement semantics:
  - Single-target destroy spell (*Murder*) saves enchanted creature, clears all marked
    damage, and destroys the Aura (`wasPermanentDestroyed` false on host, true on Aura)
  - Lethal noncombat damage SBA (CR 704.5g), lethal combat damage SBA (CR 704.5g),
    First strike combat step clearing before regular damage, and Deathtouch SBA
    (CR 704.5h)
  - `"Can't be regenerated"` (*Wrath of God*): Umbra armor is not regeneration and still
    saves the enchanted creature
  - Post-Umbra 0-toughness SBA (CR 704.5f): creature whose toughness drops to 0 after
    losing the Umbra Aura's toughness bonus dies in SBA Pass 2 (even with a second Umbra Aura)
  - Explicit CR 702.89a static wording equivalence, mandatory non-optional application,
    non-creature enchanted permanents (Artifact / Land / Planeswalker), Flash response
    (*Eel Umbra*), *Felidar Umbra* moving host via `{1}{W}`, *Bear Umbra* attack trigger,
    *Dog Umbra* conditional Umbra armor & mid-game control theft, and *Umbra Mystic*
    Layer-6 Aura grants
- Non-destruction boundaries (CR 702.89a):
  - Exile, sacrifice, bounce, 0-toughness (CR 704.5f), and Legend rule (CR 704.5j) are
    NOT destruction and bypass Umbra armor
  - Destroying the Aura is NOT a sacrifice (no sacrifice triggers, unaffected by
    `cantSacrifice`), fires enchantment-dies triggers without firing creature-dies triggers
    for the saved host, and honors exile-instead-of-dying replacements (*Rest in Peace*,
    finality counters) while still saving the enchanted permanent
- Indestructible, simultaneous destruction (*Planar Cleansing*), nested Umbra Auras, and
  CR 616.1 non-commuting replacement choices:
  - Indestructible enchanted permanent (CR 702.12b / 614.1): Umbra armor does NOT apply
    and the Aura stays attached
  - Indestructible Umbra Aura: removes marked damage and attempts to destroy the Aura
    (failing because indestructible), saving BOTH permanent and Aura
  - Simultaneous destruction (*Planar Cleansing* destroying both permanent and Aura in
    either ID order): saves permanent and destroys Aura ONCE—if the Aura has a shield
    counter or regeneration shield, it consumes only ONE shield/regeneration!
  - *Wrath of God* (`cantBeRegenerated = true` on creatures only) with a regenerated Aura
    and simultaneous *Wrath of God* destroying *Umbra Mystic* + enchanted creature
  - Nested Umbra Aura (`Enchant permanent` + Umbra armor enchanting *Hyena Umbra*
    enchanting a creature): outer Aura saves *Hyena Umbra* which saves the creature
  - CR 616.1 interactive choices: multiple Umbra Auras (including opponent-controlled Aura
    where the enchanted permanent's controller chooses), Umbra armor + Regeneration shield
    (and automatic Umbra under `cantBeRegenerated`), Umbra armor + Shield counter (including
    under Deathtouch SBA)
- Layers 1a/3/4/6, non-Aura Equipment guard, Morph (CR 708), transforming DFCs (CR 712),
  Phasing (CR 702.26b), non-battlefield zone scope (CR 113.6 / 702.178b), 3-player FFA
  (incl. CR 800.4a departure), Two-Headed Giant per-head control isolation (CR 810.5),
  and `Game.replayEvents` determinism
-/

namespace Mtg.Engine.Tests

open Mtg.Engine
open Mtg.Engine.Catalog

private def uaMain : Game :=
  emptyHand (emptyHand (skipTo started .precombatMain 40) ⟨0⟩) ⟨1⟩

private def uaEveryColor (g : Game) (p : PlayerId) (n : Nat) : Game :=
  [Color.white, .blue, .black, .red, .green].foldl (fun acc c => withMana acc p c n) g

private def uaRoundtripOk (c : CardDef) : Bool :=
  c.modellingError?.isNone &&
    match parseOracleCard c.renderFullOracle with
    | .ok c2 => c2 == c
    | .error _ => false

private def uaIsErr {ε α : Type} : Except ε α → Bool
  | .error _ => true
  | .ok _ => false

private def uaPassTo (g : Game) (p : PlayerId) : Game :=
  let rec go (g : Game) : Nat → Game
    | 0 => g
    | n + 1 =>
      if g.priority == p || g.over then g
      else go (mustApply g g.priority .pass) n
  go g 8

private def uaCastToBf (g : Game) (p : PlayerId) (card : CardDef) : Game :=
  let g0 := uaPassTo g p
  let g1 := addToHand (uaEveryColor g0 p 10) card p
  let cid := (handCardNamed g1 p card.name).id
  Idle.settle (mustApply (mustApply g1 p (.cast cid)) p .pay) 60

private def uaCastTargetPerm (g : Game) (p : PlayerId) (card : CardDef)
    (target : ObjectId) : Game :=
  let g0 := uaPassTo g p
  let g1 := addToHand (uaEveryColor g0 p 10) card p
  let cid := (handCardNamed g1 p card.name).id
  Idle.settle
    (mustApply (mustApply (mustApply g1 p (.cast cid)) p (.target (.permanent target))) p .pay) 60

private def uaCastTargetPermToPrompt (g : Game) (p : PlayerId) (card : CardDef)
    (target : ObjectId) : Game :=
  let g0 := uaPassTo g p
  let g1 := addToHand (uaEveryColor g0 p 10) card p
  let cid := (handCardNamed g1 p card.name).id
  let g2 := mustApply (mustApply (mustApply g1 p (.cast cid)) p (.target (.permanent target))) p .pay
  let rec go (g : Game) : Nat → Game
    | 0 => g
    | n + 1 =>
      if g.over || (g.stack.isEmpty && g.pending == .none) then g
      else
        match g.pending with
        | .chooseReplacement .. => g
        | .none => go (mustApply g g.priority .pass) n
        | _ => go (applyIdle g) n
  go g2 40

private def uaCastToPrompt (g : Game) (p : PlayerId) (card : CardDef) : Game :=
  let g0 := uaPassTo g p
  let g1 := addToHand (uaEveryColor g0 p 10) card p
  let cid := (handCardNamed g1 p card.name).id
  let g2 := mustApply (mustApply g1 p (.cast cid)) p .pay
  let rec go (g : Game) : Nat → Game
    | 0 => g
    | n + 1 =>
      if g.over || (g.stack.isEmpty && g.pending == .none) then g
      else
        match g.pending with
        | .chooseReplacement .. => g
        | .none => go (mustApply g g.priority .pass) n
        | _ => go (applyIdle g) n
  go g2 40

private def uaPickRepl (pred : ReplacementId → Bool) (g : Game) : Game :=
  match g.pending with
  | .chooseReplacement p choices =>
    match choices.find? pred with
    | some rid => Idle.settle (mustApply g p (.chooseReplacement rid)) 60
    | none => g
  | _ => g

private def uaAdvanceToMainOf (g : Game) (p : PlayerId) : Game :=
  let rec go (g : Game) (left : Bool) : Nat → Game
    | 0 => panic! "uaAdvanceToMainOf fuel exhausted"
    | n + 1 =>
      if left && g.step == .precombatMain && g.activePlayer == p &&
          g.stack.isEmpty && g.pending == .none then g
      else
        let left' := left || g.step != .precombatMain || g.activePlayer != p
        go (applyIdle g) left' n
  go g false 240

private def uaAttackAndBlock (g : Game) (attackers : Array ObjectId)
    (blocks : Array (ObjectId × ObjectId)) (defender : PlayerId := ⟨1⟩) : Game :=
  let g1 := skipToPending g .declareAttackers 40
  let p := g1.activePlayer
  let g2 := mustApply g1 p (.declareAttackers attackers (defender := some defender))
  let g3 := skipToPending (Idle.settle g2 20) .declareBlockers 40
  let bp := g3.currentBlockersPlayer
  let g4 := mustApply g3 bp (.declareBlockers blocks)
  skipTo g4 .postcombatMain 120

private def uaAttackAndBlockToPrompt (g : Game) (attackers : Array ObjectId)
    (blocks : Array (ObjectId × ObjectId)) (defender : PlayerId := ⟨1⟩) : Game :=
  let g1 := skipToPending g .declareAttackers 40
  let p := g1.activePlayer
  let g2 := mustApply g1 p (.declareAttackers attackers (defender := some defender))
  let g3 := skipToPending (Idle.settle g2 20) .declareBlockers 40
  let bp := g3.currentBlockersPlayer
  let g4 := mustApply g3 bp (.declareBlockers blocks)
  let rec go (cur : Game) : Nat → Game
    | 0 => cur
    | n + 1 =>
      if cur.over || cur.step == .postcombatMain then cur
      else match cur.pending with
        | .chooseReplacement .. => cur
        | .none => go (mustApply cur cur.priority .pass) n
        | _ => go (applyIdle cur) n
  go g4 60

private def uaBfHas (g : Game) (name : String) : Bool :=
  g.battlefield.any (fun o => o.isOnBattlefield && o.name == name)

private def uaGyHas (g : Game) (p : PlayerId) (name : String) : Bool :=
  ((g.findPlayer? p).map (·.graveyard) |>.getD #[]).any fun id =>
    (g.findObject? id).any (·.name == name)

private def uaExileHas (g : Game) (name : String) : Bool :=
  (g.zoneObjects .exile).any (·.name == name)

private def uaHandHas (g : Game) (p : PlayerId) (name : String) : Bool :=
  ((g.findPlayer? p).map (·.hand) |>.getD #[]).any fun id =>
    (g.findObject? id).any (·.name == name)

/-! ### 1. Parser, Structural AST, Explicit CR 702.89a Equivalence & Canonical `ToOracle` Round-Trip -/

-- Official Gatherer Oracle fixtures (Rise of the Eldrazi, Planechase, Modern Horizons 3)
private def uaHyenaUmbra : CardDef :=
  fromOracle [
    "Hyena Umbra", "{W}", "Enchantment — Aura",
    "Enchant creature",
    "Enchanted creature gets +1/+1 and has first strike.",
    "Umbra armor"
  ]

private def uaSpiderUmbra : CardDef :=
  fromOracle [
    "Spider Umbra", "{G}", "Enchantment — Aura",
    "Enchant creature",
    "Enchanted creature gets +1/+1 and has reach.",
    "Umbra armor"
  ]

private def uaBoarUmbra : CardDef :=
  fromOracle [
    "Boar Umbra", "{2}{G}", "Enchantment — Aura",
    "Enchant creature",
    "Enchanted creature gets +3/+3.",
    "Umbra armor"
  ]

private def uaEelUmbra : CardDef :=
  fromOracle [
    "Eel Umbra", "{1}{U}", "Enchantment — Aura",
    "Flash",
    "Enchant creature",
    "Enchanted creature gets +1/+1.",
    "Umbra armor"
  ]

private def uaBearUmbra : CardDef :=
  fromOracle [
    "Bear Umbra", "{2}{G}{G}", "Enchantment — Aura",
    "Enchant creature",
    "Enchanted creature gets +2/+2 and has \"Whenever this creature attacks, untap all lands you control.\"",
    "Umbra armor"
  ]

private def uaSnakeUmbra : CardDef :=
  fromOracle [
    "Snake Umbra", "{2}{G}", "Enchantment — Aura",
    "Enchant creature",
    "Enchanted creature gets +1/+1 and has \"Whenever this creature deals damage to an opponent, you may draw a card.\"",
    "Umbra armor"
  ]

private def uaMammothUmbra : CardDef :=
  fromOracle [
    "Mammoth Umbra", "{4}{W}", "Enchantment — Aura",
    "Enchant creature",
    "Enchanted creature gets +3/+3 and has vigilance.",
    "Umbra armor"
  ]

private def uaDrakeUmbra : CardDef :=
  fromOracle [
    "Drake Umbra", "{4}{U}", "Enchantment — Aura",
    "Enchant creature",
    "Enchanted creature gets +3/+3 and has flying.",
    "Umbra armor"
  ]

private def uaElandUmbra : CardDef :=
  fromOracle [
    "Eland Umbra", "{1}{W}", "Enchantment — Aura",
    "Enchant creature",
    "Enchanted creature gets +0/+4.",
    "Umbra armor"
  ]

private def uaCrabUmbra : CardDef :=
  fromOracle [
    "Crab Umbra", "{U}", "Enchantment — Aura",
    "Enchant creature",
    "{2}{U}: Untap enchanted creature.",
    "Umbra armor"
  ]

private def uaFelidarUmbra : CardDef :=
  fromOracle [
    "Felidar Umbra", "{1}{W}", "Enchantment — Aura",
    "Enchant creature",
    "Enchanted creature has lifelink.",
    "{1}{W}: Attach this Aura to target creature you control.",
    "Umbra armor"
  ]

private def uaDogUmbra : CardDef :=
  fromOracle [
    "Dog Umbra", "{1}{W}", "Enchantment — Aura",
    "Flash",
    "Enchant creature",
    "As long as another player controls enchanted creature, it can't attack or block. Otherwise, this Aura has umbra armor."
  ]

private def uaUmbraMystic : CardDef :=
  fromOracle [
    "Umbra Mystic", "{2}{W}", "Creature — Human Wizard", "2/2",
    "Auras attached to permanents you control have umbra armor."
  ]

-- Synthetic test fixtures for edge cases and explicit CR 702.89a wording
private def uaHyenaReminder : CardDef :=
  fromOracle [
    "Hyena Umbra Rem Test", "{W}", "Enchantment — Aura",
    "Enchant creature",
    "Enchanted creature gets +1/+1 and has first strike.",
    "Umbra armor (If enchanted creature would be destroyed, instead remove all damage marked on it and destroy this Aura.)"
  ]

private def uaExplicitStatic : CardDef :=
  fromOracle [
    "Explicit Umbra Aura Test", "{W}", "Enchantment — Aura",
    "Enchant creature",
    "If enchanted permanent would be destroyed, instead remove all damage marked on it and destroy this Aura."
  ]

private def uaInlineKeywords : CardDef :=
  fromOracle [
    "Inline Flash Umbra Test", "{1}{U}", "Enchantment — Aura",
    "Flash, umbra armor",
    "Enchant creature"
  ]

private def uaDuplicateUmbra : CardDef :=
  fromOracle [
    "Duplicate Umbra Test", "{W}", "Enchantment — Aura",
    "Enchant creature",
    "Umbra armor, umbra armor"
  ]

private def uaMaskPermanent : CardDef :=
  fromOracle [
    "Mask Umbra Test", "{1}{W}", "Enchantment — Aura",
    "Enchant permanent",
    "Umbra armor"
  ]

private def uaArtifactUmbra : CardDef :=
  fromOracle [
    "Artifact Umbra Test", "{W}", "Enchantment — Aura",
    "Enchant artifact",
    "Umbra armor"
  ]

private def uaLandUmbra : CardDef :=
  fromOracle [
    "Land Umbra Test", "{G}", "Enchantment — Aura",
    "Enchant land",
    "Umbra armor"
  ]

private def uaPlainAura : CardDef :=
  fromOracle [
    "Plain Blessing Test", "{W}", "Enchantment — Aura",
    "Enchant creature",
    "Enchanted creature gets +1/+1."
  ]

private def uaPlainPermAura : CardDef :=
  fromOracle [
    "Plain Ward Test", "{W}", "Enchantment — Aura",
    "Enchant permanent"
  ]

private def uaIndestructibleUmbra : CardDef :=
  fromOracle [
    "Indestructible Umbra Test", "{2}{W}", "Enchantment — Aura",
    "Enchant creature",
    "Indestructible",
    "Umbra armor"
  ]

private def uaVanillaBear : CardDef :=
  fromOracle ["Vanilla Bear Ua Test", "{1}{G}", "Creature — Bear", "2/2"]

private def uaVanillaHillGiant : CardDef :=
  fromOracle ["Hill Giant Ua Test", "{3}{R}", "Creature — Giant", "3/3"]

private def uaOneOne : CardDef :=
  fromOracle ["Tiny Squire Ua Test", "{W}", "Creature — Human", "1/1"]

private def uaIndestructibleBear : CardDef :=
  fromOracle [
    "Iron Bear Ua Test", "{2}{W}", "Creature — Bear", "2/2",
    "Indestructible"
  ]

private def uaDeathtouchSpider : CardDef :=
  fromOracle [
    "Venom Spider Ua Test", "{1}{B}", "Creature — Spider", "1/1",
    "Deathtouch"
  ]

private def uaFirstStrikeKnight : CardDef :=
  fromOracle [
    "Swift Knight Ua Test", "{1}{W}", "Creature — Human Knight", "3/2",
    "First strike"
  ]

private def uaLegendHero : CardDef :=
  fromOracle ["Gideon Clone Ua Test", "{2}{W}", "Legendary Creature — Human", "2/2"]

private def uaTestArtifact : CardDef :=
  fromOracle ["Relic Box Ua Test", "{2}", "Artifact"]

private def uaTestLand : CardDef :=
  fromOracle ["Test Plains Ua", "", "Basic Land — Plains"]

private def uaTestPw : CardDef :=
  fromOracle ["Test Walker Ua", "{3}{W}", "Planeswalker — Gideon", "Loyalty: 4"]

private def uaMurder : CardDef :=
  fromOracle ["Murder Ua Test", "{1}{B}{B}", "Instant", "Destroy target creature."]

private def uaDestroyPerm : CardDef :=
  fromOracle ["Vindicate Ua Test", "{1}{W}{B}", "Sorcery", "Destroy target permanent."]

private def uaNaturalize : CardDef :=
  fromOracle ["Naturalize Ua Test", "{1}{G}", "Instant", "Destroy target artifact or enchantment."]

private def uaBolt3 : CardDef :=
  fromOracle ["Bolt Ua Test", "{R}", "Instant", "This spell deals 3 damage to target creature."]

private def uaShock2 : CardDef :=
  fromOracle ["Shock Ua Test", "{R}", "Instant", "This spell deals 2 damage to target creature."]

private def uaPing1 : CardDef :=
  fromOracle ["Ping Ua Test", "{R}", "Instant", "This spell deals 1 damage to target creature."]

private def uaWrath : CardDef :=
  fromOracle [
    "Wrath Ua Test", "{2}{W}{W}", "Sorcery",
    "Destroy all creatures. They can't be regenerated."
  ]

private def uaPlanarCleansing : CardDef :=
  fromOracle [
    "Planar Cleansing Ua Test", "{3}{W}{W}{W}", "Sorcery",
    "Destroy all nonland permanents."
  ]

private def uaExileCreature : CardDef :=
  fromOracle ["Exile Beam Ua Test", "{W}", "Instant", "Exile target creature."]

private def uaBounceCreature : CardDef :=
  fromOracle ["Unsummon Ua Test", "{U}", "Instant", "Return target creature to its owner's hand."]

private def uaShrink4 : CardDef :=
  fromOracle [
    "Shrink Ua Test", "{1}{B}", "Instant",
    "Target creature gets -4/-4 until end of turn."
  ]

private def uaSacEdict : CardDef :=
  fromOracle [
    "Edict Ua Test", "{1}{B}", "Instant",
    "Target player sacrifices a creature."
  ]

private def uaRegenerateTarget : CardDef :=
  fromOracle [
    "Regen Spell Ua Test", "{G}", "Instant",
    "Regenerate target permanent."
  ]

private def uaControlMagic : CardDef :=
  fromOracle [
    "Control Magic Ua Test", "{2}{U}{U}", "Instant",
    "Gain control of target creature."
  ]

private def uaSacWatcher : CardDef :=
  fromOracle [
    "Sac Watcher Ua Test", "{1}{B}", "Creature — Devil", "1/1",
    "Whenever a player sacrifices a permanent, you gain 1 life."
  ]

private def uaCantSacStatic : CardDef :=
  fromOracle [
    "Sac Lock Ua Test", "{2}{W}", "Enchantment",
    "Permanents you control can't be sacrificed."
  ]

private def uaEnchDiesWatcher : CardDef :=
  fromOracle [
    "Ench Watcher Ua Test", "{1}{W}", "Creature — Spirit", "1/1",
    "Whenever an enchantment is put into a graveyard from the battlefield, you gain 1 life."
  ]

private def uaCreatureDiesWatcher : CardDef :=
  fromOracle [
    "Creature Watcher Ua Test", "{1}{B}", "Creature — Vampire", "1/1",
    "Whenever a creature dies, you gain 1 life."
  ]

private def uaRestInPeace : CardDef :=
  fromOracle [
    "Rest in Peace Ua Test", "{1}{W}", "Enchantment",
    "If a card or token would be put into a graveyard from anywhere, exile it instead."
  ]

private def uaEquipSword : CardDef :=
  fromOracle [
    "Plain Sword Ua Test", "{1}", "Artifact — Equipment",
    "Equipped creature gets +1/+1.",
    "Equip {1}"
  ]

private def uaAllPermsUmbra : CardDef :=
  fromOracle [
    "Global Umbra Grant Ua Test", "{2}{W}", "Enchantment",
    "Permanents you control have umbra armor."
  ]

private def uaGrantTempUmbra : CardDef :=
  fromOracle [
    "Temp Umbra Ua Test", "{W}", "Instant",
    "Target Aura gains umbra armor until end of turn."
  ]

private def uaLoseAllEnchantments : CardDef :=
  fromOracle [
    "Blank Enchantments Ua Test", "{2}{U}", "Enchantment",
    "Auras lose all abilities."
  ]

private def uaLoseUmbraAura : CardDef :=
  fromOracle [
    "Strip Umbra Ua Test", "{1}{W}", "Enchantment",
    "Auras lose umbra armor."
  ]

private def uaCantHaveUmbra : CardDef :=
  fromOracle [
    "Forbid Umbra Ua Test", "{2}{W}", "Enchantment",
    "Auras can't have umbra armor."
  ]

private def uaUmbraPredWatcher : CardDef :=
  fromOracle [
    "Umbra Lord Ua Test", "{2}{W}", "Enchantment",
    "Creatures you control get +1/+1 as long as you control an Aura with umbra armor."
  ]

private def uaDepUmbraLifelink : CardDef :=
  fromOracle [
    "Umbra Lifelink Dep Ua Test", "{2}{W}", "Enchantment",
    "Auras with umbra armor have lifelink."
  ]

private def uaEmblemMaker : CardDef :=
  fromOracle [
    "Umbra Emblem Maker Ua Test", "{2}{W}", "Sorcery",
    "You get an emblem with \"Auras you control have umbra armor.\""
  ]

private def uaMaxSpeedAura : CardDef :=
  fromOracle [
    "Max Speed Umbra Test", "{W}", "Enchantment — Aura",
    "Enchant creature",
    "Max speed — This Aura has umbra armor."
  ]

private def uaSolvedCase : CardDef :=
  fromOracle [
    "Case of the Umbra Test", "{1}{W}", "Enchantment — Case",
    "To solve — You control a creature.",
    "Solved — Auras you control have umbra armor."
  ]

private def uaInfinityAura : CardDef :=
  fromOracle [
    "Infinity Umbra Test", "{W}", "Enchantment — Aura",
    "Enchant creature",
    "∞ — This Aura has umbra armor."
  ]

private def uaPhaseOut : CardDef :=
  fromOracle ["Phase Out Ua Test", "{U}", "Instant", "Target permanent phases out."]

private def uaMorphUmbra : CardDef :=
  fromOracle [
    "Morph Umbra Creature Test", "{2}{W}", "Creature — Spirit", "2/2",
    "Umbra armor",
    "Morph {W}"
  ]

private def uaDfcAura : CardDef :=
  let front := fromOracle [
    "Dormant Mantle Ua Test", "{W}", "Enchantment — Aura",
    "Enchant creature",
    "{0}: Transform this Aura."
  ]
  let back := fromOracle [
    "Awakened Mantle Ua Test", "", "Enchantment — Aura",
    "Enchant creature",
    "Umbra armor"
  ]
  { front with otherFace := some back }

private def uaCopyAura : CardDef :=
  fromOracle [
    "Copy Umbra Test", "{1}{U}", "Sorcery",
    "Create a token that's a copy of target Aura."
  ]

#guard
  -- Verify all 13 verbatim Gatherer fixtures + synthetic fixtures parse cleanly and round-trip!
  let gathererCards : List CardDef := [
    uaHyenaUmbra, uaSpiderUmbra, uaBoarUmbra, uaEelUmbra, uaBearUmbra, uaSnakeUmbra,
    uaMammothUmbra, uaDrakeUmbra, uaElandUmbra, uaCrabUmbra, uaFelidarUmbra,
    uaDogUmbra, uaUmbraMystic
  ]
  let syntheticCards : List CardDef := [
    uaHyenaReminder, uaExplicitStatic, uaInlineKeywords, uaDuplicateUmbra,
    uaMaskPermanent, uaArtifactUmbra, uaLandUmbra, uaIndestructibleUmbra,
    uaAllPermsUmbra, uaGrantTempUmbra, uaLoseUmbraAura, uaCantHaveUmbra,
    uaUmbraPredWatcher, uaDepUmbraLifelink, uaEmblemMaker, uaMaxSpeedAura,
    uaSolvedCase, uaInfinityAura, uaMorphUmbra
  ]
  let allRoundtrip := (gathererCards ++ syntheticCards).all uaRoundtripOk
  -- AST & keyword properties
  let astOk :=
    MechanicKeyword.umbraArmor.oracleName == "umbra armor" &&
    MechanicKeyword.ofName? "umbra armor" == some .umbraArmor &&
    !Keyword.umbraArmor.isCumulative &&
    KeywordAbility.hasUmbraArmor uaHyenaUmbra.keywords &&
    KeywordAbility.hasUmbraArmor uaHyenaReminder.keywords &&
    KeywordAbility.hasUmbraArmor uaInlineKeywords.keywords &&
    KeywordAbility.countSimple (KeywordAbility.merge #[] uaDuplicateUmbra.keywords) (.mechanic .umbraArmor) == 1 &&
    Keyword.umbraArmor.matchesTag (.simple (.mechanic .umbraArmor)) &&
    KeywordAbility.expand Keyword.umbraArmor ==
      { staticAbilities := #[.replacement none .umbraArmor] } &&
    uaExplicitStatic.staticAbilities.contains (.replacement none .umbraArmor) &&
    -- CR 612.2 text-change identity
    HasTextChange.applyTextChanges #[.replaceColorWord .white .green, .replaceCreatureType .bear .elf] Keyword.umbraArmor == Keyword.umbraArmor &&
    HasTextChange.applyTextChanges #[.replaceColorWord .white .green] StaticReplacementSpec.umbraArmor == StaticReplacementSpec.umbraArmor &&
    -- CR 122.1b: no umbra armor keyword counter
    CounterKind.all.all (fun k => k.grantedKeyword? != some Keyword.umbraArmor) &&
    -- Negative parse guards (including CR 702.89b legacy "totem armor" not accepted as keyword)
    SimpleKeyword.ofName? "umbra" == none &&
    SimpleKeyword.ofName? "armor" == none &&
    SimpleKeyword.ofName? "totem armor" == none &&
    SimpleKeyword.ofName? "umbra armor 2" == none &&
    uaIsErr (parseOracleCard "Bad Umbra\n{W}\nEnchantment — Aura\nEnchant creature\nUmbra armor 2")
  allRoundtrip && astOk

/-! ### 2. CR 702.89a Core Destruction Replacement Semantics -/

#guard
  -- (a) Single-target Murder saves creature, clears pre-existing marked damage, destroys Aura
  let g0 := addPermanent uaMain uaVanillaBear ⟨0⟩ ⟨0⟩
  let bearId := (namedPermanent g0 "Vanilla Bear Ua Test").id
  let g1 := uaCastTargetPerm g0 ⟨0⟩ uaHyenaUmbra bearId
  let auraId := (namedPermanent g1 "Hyena Umbra").id
  -- Mark 2 nonlethal damage on 3/3 Bear (2/2 + 1/+1 from Hyena Umbra)
  let g2 := uaCastTargetPerm g1 ⟨1⟩ uaShock2 bearId
  let g3 := uaCastTargetPerm g2 ⟨1⟩ uaMurder bearId
  let murderOk :=
    (g2.object! bearId).status.damage == 2 &&
    (g3.object! bearId).isOnBattlefield &&
    (g3.object! bearId).status.damage == 0 &&
    !uaBfHas g3 "Hyena Umbra" &&
    uaGyHas g3 ⟨0⟩ "Hyena Umbra" &&
    !g3.wasPermanentDestroyed bearId &&
    g3.wasPermanentDestroyed auraId &&
    !(g3.object! bearId).status.tapped
  -- (b) Lethal noncombat damage SBA (CR 704.5g): 3 damage to 3/3 Bear+Hyena Umbra saves Bear at 0 damage
  let gBolt := uaCastTargetPerm g1 ⟨1⟩ uaBolt3 bearId
  let boltSbaOk :=
    (gBolt.object! bearId).isOnBattlefield &&
    (gBolt.object! bearId).status.damage == 0 &&
    gBolt.toughness (gBolt.object! bearId) == 2 &&
    !uaBfHas gBolt "Hyena Umbra" &&
    uaGyHas gBolt ⟨0⟩ "Hyena Umbra"
  -- (c) Lethal combat damage SBA (CR 704.5g): 3/3 Bear+Spider Umbra attacks into 3/3 Hill Giant
  let gCs0 := addPermanent (addPermanent uaMain uaVanillaBear ⟨0⟩ ⟨0⟩) uaVanillaHillGiant ⟨1⟩ ⟨1⟩
  let csBearId := (namedPermanent gCs0 "Vanilla Bear Ua Test").id
  let csGiantId := (namedPermanent gCs0 "Hill Giant Ua Test").id
  let gCs1 := uaCastTargetPerm gCs0 ⟨0⟩ uaSpiderUmbra csBearId
  let gCs2 := uaAttackAndBlock gCs1 #[csBearId] #[(csGiantId, csBearId)]
  let combatSbaOk :=
    (gCs2.object! csBearId).isOnBattlefield &&
    (gCs2.object! csBearId).status.damage == 0 &&
    !uaBfHas gCs2 "Spider Umbra" &&
    !uaBfHas gCs2 "Hill Giant Ua Test"
  -- (d) First strike combat damage: 2/2 Bear + Eel Umbra (3/3) blocked by 3/2 First strike Knight
  -- Eel Umbra saves Bear in first strike step and clears all 3 damage before regular combat damage!
  let gFs0 := addPermanent (addPermanent uaMain uaVanillaBear ⟨0⟩ ⟨0⟩) uaFirstStrikeKnight ⟨1⟩ ⟨1⟩
  let fsBearId := (namedPermanent gFs0 "Vanilla Bear Ua Test").id
  let fsKnightId := (namedPermanent gFs0 "Swift Knight Ua Test").id
  let gFs1 := uaCastTargetPerm gFs0 ⟨0⟩ uaEelUmbra fsBearId
  let gFs2 := uaAttackAndBlock gFs1 #[fsBearId] #[(fsKnightId, fsBearId)]
  let firstStrikeOk :=
    (gFs2.object! fsBearId).isOnBattlefield &&
    (gFs2.object! fsBearId).status.damage == 0 &&
    !uaBfHas gFs2 "Eel Umbra" &&
    !uaBfHas gFs2 "Swift Knight Ua Test" -- 2/2 Bear still deals 2 in regular combat damage step, killing 3/2 Knight!
  -- (e) Deathtouch SBA (CR 704.5h): 1/1 Deathtouch Spider blocks 3/3 Bear+Spider Umbra
  let gDt0 := addPermanent (addPermanent uaMain uaVanillaBear ⟨0⟩ ⟨0⟩) uaDeathtouchSpider ⟨1⟩ ⟨1⟩
  let dtBearId := (namedPermanent gDt0 "Vanilla Bear Ua Test").id
  let dtSpidId := (namedPermanent gDt0 "Venom Spider Ua Test").id
  let gDt1 := uaCastTargetPerm gDt0 ⟨0⟩ uaSpiderUmbra dtBearId
  let gDt2 := uaAttackAndBlock gDt1 #[dtBearId] #[(dtSpidId, dtBearId)]
  let deathtouchOk :=
    (gDt2.object! dtBearId).isOnBattlefield &&
    (gDt2.object! dtBearId).status.damage == 0 &&
    !uaBfHas gDt2 "Spider Umbra" &&
    !uaBfHas gDt2 "Venom Spider Ua Test"
  -- (f) Wrath of God ("They can't be regenerated"): Umbra armor is NOT regeneration, still saves Bear!
  let gWrath := uaCastToBf g1 ⟨0⟩ uaWrath
  let wrathOk :=
    (gWrath.object! bearId).isOnBattlefield &&
    !uaBfHas gWrath "Hyena Umbra" &&
    uaGyHas gWrath ⟨0⟩ "Hyena Umbra"
  -- (g) Post-Umbra 0-toughness SBA (CR 704.5f): 1/1 Squire + Hyena Umbra (2/2) gets -1/-1 counter (1/1)
  -- -> takes 1 damage -> Pass 1 saves & destroys Hyena Umbra -> now 0/0 -> Pass 2 dies to CR 704.5f!
  let gZ0Base := addPermanent uaMain uaOneOne ⟨0⟩ ⟨0⟩
  let gZ0' := uaCastTargetPerm gZ0Base ⟨0⟩ uaHyenaUmbra
    (namedPermanent gZ0Base "Tiny Squire Ua Test").id
  let sqId' := (namedPermanent gZ0' "Tiny Squire Ua Test").id
  let gZ1' := gZ0'.recordPutCounters sqId' .minusOneMinusOne 1 (byPlayer := some ⟨1⟩)
  let gZ2 := uaCastTargetPerm gZ1' ⟨1⟩ uaPing1 sqId'
  let postZeroToughOk :=
    !uaBfHas gZ2 "Tiny Squire Ua Test" &&
    !uaBfHas gZ2 "Hyena Umbra" &&
    uaGyHas gZ2 ⟨0⟩ "Tiny Squire Ua Test" &&
    uaGyHas gZ2 ⟨0⟩ "Hyena Umbra"
  -- (h) Explicit CR 702.89a static wording behaves identically to Hyena Umbra
  let gExp0 := addPermanent uaMain uaVanillaBear ⟨0⟩ ⟨0⟩
  let expBearId := (namedPermanent gExp0 "Vanilla Bear Ua Test").id
  let gExp1 := uaCastTargetPerm gExp0 ⟨0⟩ uaExplicitStatic expBearId
  let gExp2 := uaCastTargetPerm gExp1 ⟨1⟩ uaMurder expBearId
  let explicitOk :=
    (gExp2.object! expBearId).isOnBattlefield &&
    !uaBfHas gExp2 "Explicit Umbra Aura Test" &&
    uaGyHas gExp2 ⟨0⟩ "Explicit Umbra Aura Test"
  murderOk && boltSbaOk && combatSbaOk && firstStrikeOk && deathtouchOk &&
    wrathOk && postZeroToughOk && explicitOk

#guard
  -- Non-creature enchanted permanents (Artifact, Land, Planeswalker), Flash Eel Umbra,
  -- Felidar Umbra re-attachment, Dog Umbra conditional Umbra armor, and Umbra Mystic!
  -- (a) Enchanted Artifact saved from Naturalize
  let gArt0 := addPermanent uaMain uaTestArtifact ⟨0⟩ ⟨0⟩
  let artId := (namedPermanent gArt0 "Relic Box Ua Test").id
  let gArt1 := uaCastTargetPerm gArt0 ⟨0⟩ uaArtifactUmbra artId
  let gArt2 := uaCastTargetPerm gArt1 ⟨1⟩ uaNaturalize artId
  let artOk := (gArt2.object! artId).isOnBattlefield && !uaBfHas gArt2 "Artifact Umbra Test"
  -- (b) Enchanted Land saved from Vindicate
  let gLand0 := addPermanent uaMain uaTestLand ⟨0⟩ ⟨0⟩
  let landId := (namedPermanent gLand0 "Test Plains Ua").id
  let gLand1 := uaCastTargetPerm gLand0 ⟨0⟩ uaLandUmbra landId
  let gLand2 := uaCastTargetPerm gLand1 ⟨0⟩ uaDestroyPerm landId
  let landOk := (gLand2.object! landId).isOnBattlefield && !uaBfHas gLand2 "Land Umbra Test"
  -- (c) Enchanted Planeswalker saved from Vindicate via Enchant permanent Mask Umbra
  let gPw0 := uaCastToBf uaMain ⟨0⟩ uaTestPw
  let pwId := (namedPermanent gPw0 "Test Walker Ua").id
  let gPw1 := uaCastTargetPerm gPw0 ⟨0⟩ uaMaskPermanent pwId
  let gPw2 := uaCastTargetPerm gPw1 ⟨0⟩ uaDestroyPerm pwId
  let pwOk := (gPw2.object! pwId).isOnBattlefield && !uaBfHas gPw2 "Mask Umbra Test"
  -- (d) Flash Eel Umbra cast in response to Murder saves Bear!
  let gFl0 := addPermanent uaMain uaVanillaBear ⟨0⟩ ⟨0⟩
  let flBearId := (namedPermanent gFl0 "Vanilla Bear Ua Test").id
  let gFl1 := addToHand (addToHand (uaEveryColor (uaEveryColor gFl0 ⟨0⟩ 10) ⟨1⟩ 10) uaEelUmbra ⟨0⟩) uaMurder ⟨1⟩
  let gFl2 := mustApply gFl1 ⟨0⟩ .pass -- pass priority to P1 so P1 can cast Murder
  let murderCid := (handCardNamed gFl2 ⟨1⟩ "Murder Ua Test").id
  let gFl3 := mustApply (mustApply (mustApply gFl2 ⟨1⟩ (.cast murderCid)) ⟨1⟩ (.target (.permanent flBearId))) ⟨1⟩ .pay
  let gFl4 := mustApply gFl3 ⟨1⟩ .pass -- priority to P0 with Murder on stack
  let eelCid := (handCardNamed gFl4 ⟨0⟩ "Eel Umbra").id
  let gFl5 := Idle.settle (mustApply (mustApply (mustApply gFl4 ⟨0⟩ (.cast eelCid)) ⟨0⟩ (.target (.permanent flBearId))) ⟨0⟩ .pay) 60
  let flashOk := (gFl5.object! flBearId).isOnBattlefield && !uaBfHas gFl5 "Eel Umbra"
  -- (e) Felidar Umbra moves from Bear to Hill Giant via `{1}{W}: Attach...`
  let gFel0 := addPermanent (addPermanent uaMain uaVanillaBear ⟨0⟩ ⟨0⟩) uaVanillaHillGiant ⟨0⟩ ⟨0⟩
  let fBearId := (namedPermanent gFel0 "Vanilla Bear Ua Test").id
  let fGiantId := (namedPermanent gFel0 "Hill Giant Ua Test").id
  let gFel1 := uaCastTargetPerm gFel0 ⟨0⟩ uaFelidarUmbra fBearId
  let felId := (namedPermanent gFel1 "Felidar Umbra").id
  let gFel2 := Idle.settle
    (mustApply (mustApply (mustApply (uaEveryColor gFel1 ⟨0⟩ 10) ⟨0⟩ (.activate felId 0)) ⟨0⟩ (.target (.permanent fGiantId))) ⟨0⟩ .pay) 60
  -- Old host (Bear) is now destroyed; new host (Hill Giant) is saved!
  let gFel3 := uaCastTargetPerm gFel2 ⟨1⟩ uaMurder fBearId
  let gFel4 := uaCastTargetPerm gFel3 ⟨1⟩ uaMurder fGiantId
  let felidarOk :=
    !uaBfHas gFel3 "Vanilla Bear Ua Test" &&
    uaBfHas gFel3 "Felidar Umbra" &&
    (gFel4.object! fGiantId).isOnBattlefield &&
    !uaBfHas gFel4 "Felidar Umbra"
  -- (f) Dog Umbra conditional Umbra armor + Control Magic control flip!
  let gDog0 := addPermanent (addPermanent uaMain uaVanillaBear ⟨0⟩ ⟨0⟩) uaVanillaHillGiant ⟨1⟩ ⟨1⟩
  let dOwnBear := (namedPermanent gDog0 "Vanilla Bear Ua Test").id
  let dOppGiant := (namedPermanent gDog0 "Hill Giant Ua Test").id
  -- Dog Umbra on own Bear: can attack, has umbra armor, saves Bear from Murder!
  let gDogOwn := uaCastTargetPerm gDog0 ⟨0⟩ uaDogUmbra dOwnBear
  let dogOwnId := (namedPermanent gDogOwn "Dog Umbra").id
  let gDogOwnMurder := uaCastTargetPerm gDogOwn ⟨1⟩ uaMurder dOwnBear
  -- Dog Umbra on opponent's Hill Giant: can't attack or block, does NOT have umbra armor, Giant dies to Murder!
  let gDogOpp := uaCastTargetPerm gDog0 ⟨0⟩ uaDogUmbra dOppGiant
  let dogOppId := (namedPermanent gDogOpp "Dog Umbra").id
  let gDogOppMurder := uaCastTargetPerm gDogOpp ⟨0⟩ uaMurder dOppGiant
  -- Opponent steals own Bear with Control Magic -> Dog Umbra loses umbra armor and locks down Bear!
  let gDogStolen := uaCastTargetPerm (uaAdvanceToMainOf gDogOwn ⟨1⟩) ⟨1⟩ uaControlMagic dOwnBear
  let gDogStolenMurder := uaCastTargetPerm gDogStolen ⟨0⟩ uaMurder dOwnBear
  let dogOk :=
    gDogOwn.hasUmbraArmor (gDogOwn.object! dogOwnId) &&
    gDogOwn.canAttack (gDogOwn.object! dOwnBear) &&
    (gDogOwnMurder.object! dOwnBear).isOnBattlefield &&
    !uaBfHas gDogOwnMurder "Dog Umbra" &&
    !gDogOpp.hasUmbraArmor (gDogOpp.object! dogOppId) &&
    !gDogOpp.canAttack (gDogOpp.object! dOppGiant) &&
    !gDogOpp.canBlock (gDogOpp.object! dOppGiant) (gDogOpp.object! dOwnBear) &&
    !uaBfHas gDogOppMurder "Hill Giant Ua Test" &&
    !gDogStolen.hasUmbraArmor (gDogStolen.object! dogOwnId) &&
    !gDogStolen.canAttack (gDogStolen.object! dOwnBear) &&
    !uaBfHas gDogStolenMurder "Vanilla Bear Ua Test"
  -- (g) Umbra Mystic grants Umbra armor to plain Auras on permanents you control, NOT opponent's permanents!
  let gUm0 := addPermanent (addPermanent (addPermanent uaMain uaUmbraMystic ⟨0⟩ ⟨0⟩) uaVanillaBear ⟨0⟩ ⟨0⟩) uaVanillaHillGiant ⟨1⟩ ⟨1⟩
  let umBear := (namedPermanent gUm0 "Vanilla Bear Ua Test").id
  let umGiant := (namedPermanent gUm0 "Hill Giant Ua Test").id
  let gUm1 := uaCastTargetPerm (uaAdvanceToMainOf (uaCastTargetPerm gUm0 ⟨0⟩ uaPlainAura umBear) ⟨1⟩) ⟨1⟩ uaPlainAura umGiant
  let ownAuraId := (gUm1.battlefield.find? (fun o => o.name == "Plain Blessing Test" && o.attachedTo == some umBear)).get!.id
  let oppAuraId := (gUm1.battlefield.find? (fun o => o.name == "Plain Blessing Test" && o.attachedTo == some umGiant)).get!.id
  let gUmMurderOwn := uaCastTargetPerm gUm1 ⟨1⟩ uaMurder umBear
  let gUmMurderOpp := uaCastTargetPerm gUm1 ⟨0⟩ uaMurder umGiant
  let mysticOk :=
    gUm1.hasUmbraArmor (gUm1.object! ownAuraId) &&
    !gUm1.hasUmbraArmor (gUm1.object! oppAuraId) &&
    (gUmMurderOwn.object! umBear).isOnBattlefield &&
    !(gUmMurderOwn.findObject? ownAuraId).any (·.isOnBattlefield) &&
    !uaBfHas gUmMurderOpp "Hill Giant Ua Test"
  artOk && landOk && pwOk && flashOk && felidarOk && dogOk && mysticOk

/-! ### 3. Non-Destruction Boundaries, Sacrifice Distinction & Replacement Interactions -/

#guard
  let g0 := addPermanent uaMain uaVanillaBear ⟨0⟩ ⟨0⟩
  let bearId := (namedPermanent g0 "Vanilla Bear Ua Test").id
  let g1 := uaCastTargetPerm g0 ⟨0⟩ uaHyenaUmbra bearId
  -- (a) Exile bypasses Umbra armor
  let gExile := uaCastTargetPerm g1 ⟨1⟩ uaExileCreature bearId
  let exileOk := uaExileHas gExile "Vanilla Bear Ua Test" && uaGyHas gExile ⟨0⟩ "Hyena Umbra"
  -- (b) Bounce bypasses Umbra armor
  let gBounce := uaCastTargetPerm g1 ⟨1⟩ uaBounceCreature bearId
  let bounceOk := uaHandHas gBounce ⟨0⟩ "Vanilla Bear Ua Test" && uaGyHas gBounce ⟨0⟩ "Hyena Umbra"
  -- (c) 0-toughness (-4/-4 on 3/3 -> -1/-1, CR 704.5f) bypasses Umbra armor
  let gShrink := uaCastTargetPerm g1 ⟨1⟩ uaShrink4 bearId
  let shrinkOk := !uaBfHas gShrink "Vanilla Bear Ua Test" && uaGyHas gShrink ⟨0⟩ "Vanilla Bear Ua Test" && uaGyHas gShrink ⟨0⟩ "Hyena Umbra"
  -- (d) Sacrifice bypasses Umbra armor
  let gSac0 := addToHand (uaEveryColor g1 ⟨1⟩ 10) uaSacEdict ⟨1⟩
  let gSac1 := mustApply gSac0 ⟨0⟩ .pass
  let sacCid := (handCardNamed gSac1 ⟨1⟩ "Edict Ua Test").id
  let gSac2 := Idle.settle (mustApply (mustApply (mustApply gSac1 ⟨1⟩ (.cast sacCid)) ⟨1⟩ (.target (.player ⟨0⟩))) ⟨1⟩ .pay) 60
  let sacOk := !uaBfHas gSac2 "Vanilla Bear Ua Test" && uaGyHas gSac2 ⟨0⟩ "Hyena Umbra"
  -- (e) Legend rule (CR 704.5j) is NOT destruction -> Umbra armor does NOT save the unkept legendary creature!
  let gLeg0 := addPermanent uaMain uaLegendHero ⟨0⟩ ⟨0⟩
  let leg1Id := (namedPermanent gLeg0 "Gideon Clone Ua Test").id
  let gLeg1 := uaCastTargetPerm gLeg0 ⟨0⟩ uaHyenaUmbra leg1Id
  let gLeg2 := uaCastToBf gLeg1 ⟨0⟩ uaLegendHero
  -- Keep the NEW unenchanted Gideon Clone so the Hyena-Umbra-enchanted one is put into graveyard by Legend rule!
  let newLegId := (gLeg2.battlefield.find? (fun o => o.name == "Gideon Clone Ua Test" && o.id != leg1Id)).get!.id
  let gLeg3 := match gLeg2.pending with
    | .chooseLegend p _ _ => Idle.settle (mustApply gLeg2 p (.keepLegend newLegId)) 60
    | _ => gLeg2
  let legendOk :=
    !(gLeg3.findObject? leg1Id).any (·.isOnBattlefield) &&
    (gLeg3.object! newLegId).isOnBattlefield &&
    !uaBfHas gLeg3 "Hyena Umbra"
  -- (f) Umbra armor destroys Aura (NOT sacrifice!):
  -- - Does NOT trigger Sac Watcher; DOES work despite `Permanents you control can't be sacrificed`
  -- - Fires Enchantment-dies watcher (+1 life), does NOT fire Creature-dies watcher!
  let gTr0 := addPermanent (addPermanent (addPermanent (addPermanent g1 uaSacWatcher ⟨0⟩ ⟨0⟩) uaCantSacStatic ⟨0⟩ ⟨0⟩) uaEnchDiesWatcher ⟨0⟩ ⟨0⟩) uaCreatureDiesWatcher ⟨1⟩ ⟨1⟩
  let gTr1 := uaCastTargetPerm gTr0 ⟨1⟩ uaMurder bearId
  let triggerOk :=
    (gTr1.object! bearId).isOnBattlefield &&
    !uaBfHas gTr1 "Hyena Umbra" &&
    (gTr1.player ⟨0⟩).life == 21 && -- +1 from EnchDiesWatcher, +0 from SacWatcher!
    (gTr1.player ⟨1⟩).life == 20    -- +0 from CreatureDiesWatcher!
  -- (g) Rest in Peace exiles the destroyed Umbra Aura instead of putting it in graveyard while STILL saving Bear!
  let gRip0 := addPermanent g1 uaRestInPeace ⟨1⟩ ⟨1⟩
  let gRip1 := uaCastTargetPerm gRip0 ⟨1⟩ uaMurder bearId
  let ripOk :=
    (gRip1.object! bearId).isOnBattlefield &&
    !uaBfHas gRip1 "Hyena Umbra" &&
    uaExileHas gRip1 "Hyena Umbra"
  exileOk && bounceOk && shrinkOk && sacOk && legendOk && triggerOk && ripOk

/-! ### 4. Indestructible, Simultaneous Destruction (*Planar Cleansing*), Nested Auras & CR 616.1 Choices -/

#guard
  -- (a) Indestructible enchanted creature (CR 702.12b / 614.1): Umbra armor does NOT apply; Aura stays!
  let gInd0 := addPermanent uaMain uaIndestructibleBear ⟨0⟩ ⟨0⟩
  let indBearId := (namedPermanent gInd0 "Iron Bear Ua Test").id
  let gInd1 := uaCastTargetPerm gInd0 ⟨0⟩ uaHyenaUmbra indBearId
  let gInd2 := uaCastTargetPerm gInd1 ⟨1⟩ uaMurder indBearId
  let gInd3 := uaCastToBf gInd1 ⟨0⟩ uaWrath
  let indHostOk :=
    (gInd2.object! indBearId).isOnBattlefield &&
    uaBfHas gInd2 "Hyena Umbra" &&
    (gInd3.object! indBearId).isOnBattlefield &&
    uaBfHas gInd3 "Hyena Umbra"
  -- (b) Indestructible Umbra Aura: removes marked damage on Bear, fails to destroy Aura, BOTH survive!
  let gIa0 := addPermanent uaMain uaVanillaBear ⟨0⟩ ⟨0⟩
  let iaBearId := (namedPermanent gIa0 "Vanilla Bear Ua Test").id
  let gIa1 := uaCastTargetPerm gIa0 ⟨0⟩ uaIndestructibleUmbra iaBearId
  let gIa2 := uaCastTargetPerm gIa1 ⟨1⟩ uaPing1 iaBearId -- mark 1 damage
  let gIa3 := uaCastTargetPerm gIa2 ⟨1⟩ uaMurder iaBearId
  let indAuraOk :=
    (gIa2.object! iaBearId).status.damage == 1 &&
    (gIa3.object! iaBearId).isOnBattlefield &&
    (gIa3.object! iaBearId).status.damage == 0 &&
    uaBfHas gIa3 "Indestructible Umbra Test"
  -- (c) Simultaneous destruction (*Planar Cleansing*) saves creature in BOTH ID orders
  let gPc0 := addPermanent uaMain uaVanillaBear ⟨0⟩ ⟨0⟩
  let pcBearId := (namedPermanent gPc0 "Vanilla Bear Ua Test").id
  let gPc1 := uaCastTargetPerm gPc0 ⟨0⟩ uaHyenaUmbra pcBearId
  let pcAuraId := (namedPermanent gPc1 "Hyena Umbra").id
  let gPc2 := uaCastToBf gPc1 ⟨0⟩ uaPlanarCleansing
  -- Also directly test reversed ID order #[pcAuraId, pcBearId] in destroyPermanentsLoop!
  let gPcRev := Idle.settle (gPc1.destroyPermanentsLoop #[pcAuraId, pcBearId]) 40
  let planarOk :=
    (gPc2.object! pcBearId).isOnBattlefield &&
    !uaBfHas gPc2 "Hyena Umbra" &&
    (gPcRev.object! pcBearId).isOnBattlefield &&
    !uaBfHas gPcRev "Hyena Umbra"
  -- (d) Planar Cleansing when Aura has 1 shield counter: Aura is destroyed ONLY ONCE (Official Gatherer ruling)!
  -- Bear survives AND Aura survives with 0 shield counters!
  let gPcs0 := gPc1.recordPutCounters pcAuraId .shield 1 (byPlayer := some ⟨0⟩)
  let gPcs1 := uaCastToBf gPcs0 ⟨0⟩ uaPlanarCleansing
  let gPcsRev := Idle.settle (gPcs0.destroyPermanentsLoop #[pcAuraId, pcBearId]) 40
  let planarShieldOk :=
    (gPcs1.object! pcBearId).isOnBattlefield &&
    (gPcs1.object! pcAuraId).isOnBattlefield &&
    (gPcs1.object! pcAuraId).status.shield == 0 &&
    (gPcsRev.object! pcBearId).isOnBattlefield &&
    (gPcsRev.object! pcAuraId).isOnBattlefield &&
    (gPcsRev.object! pcAuraId).status.shield == 0
  -- (e) Wrath of God ("Destroy all creatures. They can't be regenerated.") when Aura has a regeneration shield:
  -- Aura is NOT a creature, so Umbra armor's destruction of the Aura CAN be regenerated -> BOTH survive!
  let gWrReg0 := uaCastTargetPerm gPc1 ⟨0⟩ uaRegenerateTarget pcAuraId
  let gWrReg1 := uaCastToBf gWrReg0 ⟨0⟩ uaWrath
  let wrathRegenAuraOk :=
    (gWrReg1.object! pcBearId).isOnBattlefield &&
    (gWrReg1.object! pcAuraId).isOnBattlefield &&
    (gWrReg1.object! pcAuraId).status.tapped &&
    (gWrReg1.object! pcAuraId).status.regenerationShields == 0
  -- (f) Simultaneous Wrath of God destroying BOTH Umbra Mystic AND a creature enchanted by a plain Aura:
  -- Pre-batch snapshot sees Umbra Mystic granting Umbra armor, so Plain Aura saves Bear while Mystic dies!
  let gWm0 := addPermanent (addPermanent uaMain uaUmbraMystic ⟨0⟩ ⟨0⟩) uaVanillaBear ⟨0⟩ ⟨0⟩
  let wmBearId := (namedPermanent gWm0 "Vanilla Bear Ua Test").id
  let gWm1 := uaCastTargetPerm gWm0 ⟨0⟩ uaPlainAura wmBearId
  let gWm2 := uaCastToBf gWm1 ⟨0⟩ uaWrath
  let wrathMysticOk :=
    (gWm2.object! wmBearId).isOnBattlefield &&
    !uaBfHas gWm2 "Plain Blessing Test" &&
    !uaBfHas gWm2 "Umbra Mystic"
  -- (g) Nested Umbra Auras: Mask Umbra enchants Hyena Umbra which enchants Bear -> Murder on Bear
  -- triggers Hyena Umbra -> Mask Umbra saves Hyena Umbra -> Mask dies, BOTH Bear and Hyena Umbra survive!
  let gNest0 := uaCastTargetPerm gPc1 ⟨0⟩ uaMaskPermanent pcAuraId
  let gNest1 := uaCastTargetPerm gNest0 ⟨1⟩ uaMurder pcBearId
  let nestedOk :=
    (gNest1.object! pcBearId).isOnBattlefield &&
    (gNest1.object! pcAuraId).isOnBattlefield &&
    !uaBfHas gNest1 "Mask Umbra Test"
  indHostOk && indAuraOk && planarOk && planarShieldOk && wrathRegenAuraOk &&
    wrathMysticOk && nestedOk

#guard
  -- CR 616.1 non-commuting interactive replacement choices:
  -- (a) Two Umbra Auras on same creature (Hyena Umbra controlled by P0 + Spider Umbra controlled by P1 on P0's Bear):
  -- Enchanted permanent's controller (P0!) chooses which Aura is destroyed; the other Aura stays!
  let g2a0 := addPermanent uaMain uaVanillaBear ⟨0⟩ ⟨0⟩
  let bId := (namedPermanent g2a0 "Vanilla Bear Ua Test").id
  let g2a1 := uaCastTargetPerm (uaAdvanceToMainOf (uaCastTargetPerm g2a0 ⟨0⟩ uaHyenaUmbra bId) ⟨1⟩) ⟨1⟩ uaSpiderUmbra bId
  let hId := (namedPermanent g2a1 "Hyena Umbra").id
  let sId := (namedPermanent g2a1 "Spider Umbra").id
  let g2aPrompt := uaCastTargetPermToPrompt g2a1 ⟨1⟩ uaMurder bId
  let gPickHyena := uaPickRepl (fun r => r.kind == .umbraArmorDestroy && r.object == some hId) g2aPrompt
  let gPickSpider := uaPickRepl (fun r => r.kind == .umbraArmorDestroy && r.object == some sId) g2aPrompt
  let dualAuraOk :=
    (match g2aPrompt.pending with
     | .chooseReplacement chooser cs =>
       chooser == ⟨0⟩ && cs.size == 2 &&
       cs.any (fun r => r.kind == .umbraArmorDestroy && r.object == some hId) &&
       cs.any (fun r => r.kind == .umbraArmorDestroy && r.object == some sId)
     | _ => false) &&
    (gPickHyena.object! bId).isOnBattlefield &&
    !uaBfHas gPickHyena "Hyena Umbra" &&
    uaBfHas gPickHyena "Spider Umbra" &&
    (gPickSpider.object! bId).isOnBattlefield &&
    uaBfHas gPickSpider "Hyena Umbra" &&
    !uaBfHas gPickSpider "Spider Umbra"
  -- (b) Umbra armor + Regeneration shield on same creature:
  -- Under Murder -> CR 616.1 prompt (Umbra keeps regen shield & untapped; Regen keeps Aura & taps)
  -- Under Wrath of God (`cantBeRegenerated = true`) -> NO prompt, Umbra applies automatically!
  let gReg0 := uaCastTargetPerm (uaCastTargetPerm g2a0 ⟨0⟩ uaHyenaUmbra bId) ⟨0⟩ uaRegenerateTarget bId
  let gRegPrompt := uaCastTargetPermToPrompt gReg0 ⟨1⟩ uaMurder bId
  let gRegPickUmbra := uaPickRepl (fun r => r.kind == .umbraArmorDestroy) gRegPrompt
  let gRegPickRegen := uaPickRepl (fun r => r.kind == .regenerateDestroy) gRegPrompt
  let gRegWrath := uaCastToPrompt gReg0 ⟨0⟩ uaWrath
  let umbraRegenOk :=
    (match gRegPrompt.pending with
     | .chooseReplacement chooser cs =>
       chooser == ⟨0⟩ &&
       cs.any (fun r => r.kind == .umbraArmorDestroy) &&
       cs.any (fun r => r.kind == .regenerateDestroy)
     | _ => false) &&
    (gRegPickUmbra.object! bId).isOnBattlefield &&
    !(gRegPickUmbra.object! bId).status.tapped &&
    (gRegPickUmbra.object! bId).status.regenerationShields == 1 &&
    !uaBfHas gRegPickUmbra "Hyena Umbra" &&
    (gRegPickRegen.object! bId).isOnBattlefield &&
    (gRegPickRegen.object! bId).status.tapped &&
    (gRegPickRegen.object! bId).status.regenerationShields == 0 &&
    uaBfHas gRegPickRegen "Hyena Umbra" &&
    gRegWrath.pending == .none &&
    (gRegWrath.object! bId).isOnBattlefield &&
    !uaBfHas gRegWrath "Hyena Umbra"
  -- (c) Umbra armor + Shield counter on same creature with pre-marked 1 damage under Murder (CR 122.1c + CR 616.1):
  let gShM0 := uaCastTargetPerm g2a0 ⟨0⟩ uaHyenaUmbra bId
  let gShM1 := (uaCastTargetPerm gShM0 ⟨1⟩ uaPing1 bId).recordPutCounters bId .shield 1 (byPlayer := some ⟨0⟩)
  let gShPrompt := uaCastTargetPermToPrompt gShM1 ⟨1⟩ uaMurder bId
  let gShPickUmbra := uaPickRepl (fun r => r.kind == .umbraArmorDestroy) gShPrompt
  let gShPickShield := uaPickRepl (fun r => r.kind == .shieldCounterDestroy) gShPrompt
  let umbraShieldOk :=
    (match gShPrompt.pending with
     | .chooseReplacement chooser cs =>
       chooser == ⟨0⟩ &&
       cs.any (fun r => r.kind == .umbraArmorDestroy) &&
       cs.any (fun r => r.kind == .shieldCounterDestroy)
     | _ => false) &&
    -- Choosing Umbra clears the 1 marked damage, destroys Aura, keeps shield counter!
    (gShPickUmbra.object! bId).isOnBattlefield &&
    (gShPickUmbra.object! bId).status.damage == 0 &&
    (gShPickUmbra.object! bId).status.shield == 1 &&
    !uaBfHas gShPickUmbra "Hyena Umbra" &&
    -- Choosing Shield counter removes shield counter, keeps Aura, leaves 1 marked damage!
    (gShPickShield.object! bId).isOnBattlefield &&
    (gShPickShield.object! bId).status.damage == 1 &&
    (gShPickShield.object! bId).status.shield == 0 &&
    uaBfHas gShPickShield "Hyena Umbra"
  dualAuraOk && umbraRegenOk && umbraShieldOk

/-! ### 5. Layers 1a/3/4/6, Non-Aura Guard, Morph, DFCs, Phasing, 3P FFA, 2HG & `replayEvents` Determinism -/

#guard
  -- (a) Layer 1a token copy of Hyena Umbra inherits Umbra armor; Layer 3 color text-change immunity
  let g0 := addPermanent uaMain uaVanillaBear ⟨0⟩ ⟨0⟩
  let bearId := (namedPermanent g0 "Vanilla Bear Ua Test").id
  let g1 := uaCastTargetPerm g0 ⟨0⟩ uaHyenaUmbra bearId
  let hyenaId := (namedPermanent g1 "Hyena Umbra").id
  let gCopy := uaCastTargetPerm g1 ⟨0⟩ uaCopyAura hyenaId
  let copyAuras := gCopy.battlefield.filter (fun o => o.name == "Hyena Umbra")
  let gTc := g1.createEffect (.layered (.objects #[hyenaId]) (.text (.replaceColorWord .white .green)) .untilEndOfTurn)
    |>.createEffect (.layered (.objects #[hyenaId]) (.text (.replaceCreatureType .bear .elf)) .untilEndOfTurn)
  let gTcMurder := uaCastTargetPerm gTc ⟨1⟩ uaMurder bearId
  let layer13Ok :=
    copyAuras.size == 2 &&
    copyAuras.all (fun a => gCopy.hasUmbraArmor a) &&
    gTc.hasUmbraArmor (gTc.object! hyenaId) &&
    (gTcMurder.object! bearId).isOnBattlefield &&
    !uaBfHas gTcMurder "Hyena Umbra"
  -- (b) Layer 4 non-Aura guard: Equipment attached to a creature granted Umbra armor does NOT save it!
  let gEq0 := addPermanent (addPermanent (addPermanent uaMain uaVanillaBear ⟨0⟩ ⟨0⟩) uaEquipSword ⟨0⟩ ⟨0⟩) uaAllPermsUmbra ⟨0⟩ ⟨0⟩
  let eqBearId := (namedPermanent gEq0 "Vanilla Bear Ua Test").id
  let eqId := (namedPermanent gEq0 "Plain Sword Ua Test").id
  let gEq1 := Idle.settle
    (mustApply (mustApply (mustApply (uaEveryColor gEq0 ⟨0⟩ 10) ⟨0⟩ (.activate eqId 0)) ⟨0⟩ (.target (.permanent eqBearId))) ⟨0⟩ .pay) 60
  let gEq2 := uaCastTargetPerm gEq1 ⟨1⟩ uaMurder eqBearId
  let nonAuraGuardOk :=
    gEq1.hasUmbraArmor (gEq1.object! eqId) &&
    (gEq1.object! eqId).attachedTo == some eqBearId &&
    !uaBfHas gEq2 "Vanilla Bear Ua Test" &&
    (gEq2.object! eqId).isOnBattlefield
  -- (c) Layer 6 removals (`loseAllAbilities`, `loseKeywords`, `cantHaveKeywords`), temporary grants
  -- + cleanup expiry (CR 514.2), Emblem, `Max speed —` (CR 702.178b), `Solved —`, `∞ —`,
  -- CR 613.8 dependencies, and `"with umbra armor"` predicates
  let gLoseAll := uaCastTargetPerm (addPermanent g1 uaLoseAllEnchantments ⟨1⟩ ⟨1⟩) ⟨1⟩ uaMurder bearId
  let gLoseKw := uaCastTargetPerm (addPermanent g1 uaLoseUmbraAura ⟨1⟩ ⟨1⟩) ⟨1⟩ uaMurder bearId
  let gCant := uaCastTargetPerm (addPermanent g1 uaCantHaveUmbra ⟨1⟩ ⟨1⟩) ⟨1⟩ uaMurder bearId
  -- Temporary grant saves this turn, expires at cleanup!
  let gTmp0 := uaCastTargetPerm g0 ⟨0⟩ uaPlainAura bearId
  let tmpAuraId := (namedPermanent gTmp0 "Plain Blessing Test").id
  let gTmp1 := uaCastTargetPerm gTmp0 ⟨0⟩ uaGrantTempUmbra tmpAuraId
  let gTmpSave := uaCastTargetPerm gTmp1 ⟨1⟩ uaMurder bearId
  let gTmpNext := uaAdvanceToMainOf gTmp1 ⟨1⟩
  let gTmpExpired := uaCastTargetPerm gTmpNext ⟨1⟩ uaMurder bearId
  -- Emblem grant
  let gEmb0 := uaCastToBf gTmp0 ⟨0⟩ uaEmblemMaker
  let gEmb1 := uaCastTargetPerm gEmb0 ⟨1⟩ uaMurder bearId
  -- Max speed — (CR 702.178b: off-battlefield hand card does NOT have Umbra armor even at speed 4!)
  let gMs0 := addToHand (addPermanent uaMain uaVanillaBear ⟨0⟩ ⟨0⟩) uaMaxSpeedAura ⟨0⟩
  let msHandId := (handCardNamed gMs0 ⟨0⟩ "Max Speed Umbra Test").id
  let gMsSpd4 := gMs0.record (GameEvent.speedSet gMs0.turnNumber ⟨0⟩ 4 (cause := .gameRule .speedIncrease))
  let msBearId := (namedPermanent gMsSpd4 "Vanilla Bear Ua Test").id
  let gMsBf := uaCastTargetPerm gMsSpd4 ⟨0⟩ uaMaxSpeedAura msBearId
  let msAuraId := (namedPermanent gMsBf "Max Speed Umbra Test").id
  let gMsBf0 := uaCastTargetPerm g0 ⟨0⟩ uaMaxSpeedAura bearId -- speed 0 -> no umbra armor
  let gMsBf0Murder := uaCastTargetPerm gMsBf0 ⟨1⟩ uaMurder bearId
  let gMsBf4Murder := uaCastTargetPerm gMsBf ⟨1⟩ uaMurder msBearId
  -- Solved — Case
  let gCase0 := addPermanent gTmp0 uaSolvedCase ⟨0⟩ ⟨0⟩
  let gCaseSolved := uaAdvanceToMainOf gCase0 ⟨1⟩ -- end step solves Case since P0 controls Bear!
  -- ∞ — Infinity (Harnessed)
  let gInf0 := uaCastTargetPerm g0 ⟨0⟩ uaInfinityAura bearId
  let infId := (namedPermanent gInf0 "Infinity Umbra Test").id
  let gInf1 := gInf0.applyAbilityEffect ⟨0⟩ { body := .permanent (.setDesignation .this .harnessed true) } #[] (some infId)
  -- CR 613.8 dependency (`Auras with umbra armor have lifelink.` + `Umbra Mystic` in both timestamp orders!)
  let gDepA := addPermanent (addPermanent gTmp0 uaDepUmbraLifelink ⟨0⟩ ⟨0⟩) uaUmbraMystic ⟨0⟩ ⟨0⟩
  let gDepB := addPermanent (addPermanent gTmp0 uaUmbraMystic ⟨0⟩ ⟨0⟩) uaDepUmbraLifelink ⟨0⟩ ⟨0⟩
  -- Predicate (`Creatures you control get +1/+1 as long as you control an Aura with umbra armor.`)
  let gPred0 := addPermanent gTmp0 uaUmbraPredWatcher ⟨0⟩ ⟨0⟩
  let gPred1 := addPermanent g1 uaUmbraPredWatcher ⟨0⟩ ⟨0⟩
  let layer6Ok :=
    !uaBfHas gLoseAll "Vanilla Bear Ua Test" &&
    !uaBfHas gLoseKw "Vanilla Bear Ua Test" &&
    !uaBfHas gCant "Vanilla Bear Ua Test" &&
    gTmp1.hasUmbraArmor (gTmp1.object! tmpAuraId) &&
    (gTmpSave.object! bearId).isOnBattlefield &&
    !gTmpNext.hasUmbraArmor (gTmpNext.object! tmpAuraId) &&
    !uaBfHas gTmpExpired "Vanilla Bear Ua Test" &&
    (gEmb1.object! bearId).isOnBattlefield &&
    !gMsSpd4.hasUmbraArmor (gMsSpd4.object! msHandId) &&
    gMsBf.hasUmbraArmor (gMsBf.object! msAuraId) &&
    !uaBfHas gMsBf0Murder "Vanilla Bear Ua Test" &&
    (gMsBf4Murder.object! msBearId).isOnBattlefield &&
    !gCase0.hasUmbraArmor (gCase0.object! tmpAuraId) &&
    gCaseSolved.hasUmbraArmor (gCaseSolved.object! tmpAuraId) &&
    !gInf0.hasUmbraArmor (gInf0.object! infId) &&
    gInf1.hasUmbraArmor (gInf1.object! infId) &&
    gDepA.hasLifelink (gDepA.object! tmpAuraId) &&
    gDepB.hasLifelink (gDepB.object! tmpAuraId) &&
    gPred0.power (gPred0.object! bearId) == 3 && -- 2/2 + 1/1 plain aura only
    gPred1.power (gPred1.object! bearId) == 4    -- 2/2 + 1/1 Hyena + 1/1 Umbra Lord
  -- (d) Morph masking (CR 708.2a), Transforming DFC Aura (CR 712.15), and Phasing (CR 702.26b)
  let gM0 := addToHand (uaEveryColor uaMain ⟨0⟩ 10) uaMorphUmbra ⟨0⟩
  let mCid := (handCardNamed gM0 ⟨0⟩ "Morph Umbra Creature Test").id
  let gM1 := Idle.settle
    (mustApply (mustApply (mustApply gM0 ⟨0⟩ (.cast mCid)) ⟨0⟩ (.announceAlternativeCast true)) ⟨0⟩ .pay) 40
  let mPerm := (gM1.permanentsOf ⟨0⟩).find? (·.status.faceDown) |>.get!
  let gMUp := Idle.settle (mustApply (mustApply (uaEveryColor gM1 ⟨0⟩ 5) ⟨0⟩ (.activate mPerm.id 0)) ⟨0⟩ .pay) 40
  -- DFC Aura: front has no Umbra armor; after transforming to back face, it has Umbra armor and saves Bear!
  let gDfc0 := uaCastTargetPerm g0 ⟨0⟩ uaDfcAura bearId
  let dfcAuraId := (namedPermanent gDfc0 "Dormant Mantle Ua Test").id
  let gDfcFrontMurder := uaCastTargetPerm gDfc0 ⟨1⟩ uaMurder bearId
  let gDfcBack := Idle.settle (mustApply gDfc0 ⟨0⟩ (.activate dfcAuraId 0)) 40
  let gDfcBackMurder := uaCastTargetPerm gDfcBack ⟨1⟩ uaMurder bearId
  -- Phasing (CR 702.26b): phased-out Hyena Umbra cannot save phased-in Bear!
  let gPh0 := uaCastTargetPerm g1 ⟨0⟩ uaPhaseOut hyenaId
  let gPhMurder := uaCastTargetPerm gPh0 ⟨1⟩ uaMurder bearId
  let morphDfcPhaseOk :=
    !gM1.hasUmbraArmor mPerm &&
    gMUp.hasUmbraArmor (gMUp.object! mPerm.id) &&
    !uaBfHas gDfcFrontMurder "Vanilla Bear Ua Test" &&
    gDfcBack.hasUmbraArmor (gDfcBack.object! dfcAuraId) &&
    (gDfcBackMurder.object! bearId).isOnBattlefield &&
    !(gDfcBackMurder.findObject? dfcAuraId).any (·.isOnBattlefield) &&
    !uaBfHas gPhMurder "Vanilla Bear Ua Test"
  -- (e) 3-player FFA: P0 enchants P1's Bear with Hyena Umbra, P2 enchants P1's Bear with Spider Umbra:
  -- P1 (affected creature's controller) chooses! When P0 leaves (CR 800.4a), Hyena Umbra leaves too!
  let g3p0 := skipTo miniThreePlayer .precombatMain 40
  let p0_3 := g3p0.activePlayer
  let opps3 := g3p0.livingOpponents p0_3
  let p1_3 := opps3[0]!.id
  let p2_3 := opps3[1]!.id
  let g3p1 := addPermanent g3p0 uaVanillaBear p1_3 p1_3
  let b3Id := (namedPermanent g3p1 "Vanilla Bear Ua Test").id
  let g3p2 := uaCastTargetPerm g3p1 p0_3 uaHyenaUmbra b3Id
  let g3p3 := uaCastTargetPerm (uaAdvanceToMainOf g3p2 p2_3) p2_3 uaSpiderUmbra b3Id
  let g3pPrompt := uaCastTargetPermToPrompt g3p3 p2_3 uaMurder b3Id
  let g3pDep := mustApply g3p2 p0_3 .concede
  let g3pDepMurder := uaCastTargetPerm (uaAdvanceToMainOf g3pDep p2_3) p2_3 uaMurder b3Id
  let ffaOk :=
    (match g3pPrompt.pending with
     | .chooseReplacement chooser cs => chooser == p1_3 && cs.size == 2
     | _ => false) &&
    !uaBfHas g3pDep "Hyena Umbra" &&
    !uaBfHas g3pDepMurder "Vanilla Bear Ua Test"
  -- (f) Two-Headed Giant (CR 810.5):
  -- Umbra Mystic only grants Umbra armor to Auras on permanents YOU control (not teammate's permanents!),
  -- and Dog Umbra on a teammate's creature sees "another player" (locks down, no Umbra armor)!
  let g2h0 := skipTo miniTwoHeadedGiant .precombatMain 40
  let p0 := g2h0.activePlayer
  let mate := (g2h0.players.find? (fun pl => pl.id != p0 && g2h0.areTeammates p0 pl.id)).get!.id
  let g2h1 := addPermanent (addPermanent (addPermanent g2h0 uaUmbraMystic p0 p0) uaVanillaBear p0 p0) uaVanillaHillGiant mate mate
  let thgOwnBear := (namedPermanent g2h1 "Vanilla Bear Ua Test").id
  let thgMateGiant := (namedPermanent g2h1 "Hill Giant Ua Test").id
  let g2h2 := uaCastTargetPerm (uaCastTargetPerm g2h1 p0 uaPlainAura thgOwnBear) p0 uaPlainAura thgMateGiant
  let thgOwnAura := (g2h2.battlefield.find? (fun o => o.name == "Plain Blessing Test" && o.attachedTo == some thgOwnBear)).get!.id
  let thgMateAura := (g2h2.battlefield.find? (fun o => o.name == "Plain Blessing Test" && o.attachedTo == some thgMateGiant)).get!.id
  let g2hDog := uaCastTargetPerm g2h1 p0 uaDogUmbra thgMateGiant
  let thgDogId := (namedPermanent g2hDog "Dog Umbra").id
  let twoHgOk :=
    g2h2.hasUmbraArmor (g2h2.object! thgOwnAura) &&
    !g2h2.hasUmbraArmor (g2h2.object! thgMateAura) &&
    !g2hDog.hasUmbraArmor (g2hDog.object! thgDogId) &&
    !g2hDog.canAttack (g2hDog.object! thgMateGiant)
  -- (g) Deterministic `Game.replayEvents` replay across Umbra armor + CR 616.1 choice!
  let gRp0 := uaCastTargetPerm (uaCastTargetPerm g0 ⟨0⟩ uaHyenaUmbra bearId) ⟨0⟩ uaSpiderUmbra bearId
  let rpHId := (namedPermanent gRp0 "Hyena Umbra").id
  let gRpPrompt := uaCastTargetPermToPrompt gRp0 ⟨1⟩ uaMurder bearId
  let gRpEnd := uaPickRepl (fun r => r.kind == .umbraArmorDestroy && r.object == some rpHId) gRpPrompt
  let replayed := gRp0.replayEvents (gRpEnd.events.extract gRp0.events.size gRpEnd.events.size)
  let replayOk :=
    (replayed.object! bearId).isOnBattlefield &&
    !uaBfHas replayed "Hyena Umbra" &&
    uaBfHas replayed "Spider Umbra" &&
    replayed.events.size == gRpEnd.events.size
  layer13Ok && nonAuraGuardOk && layer6Ok && morphDfcPhaseOk && ffaOk && twoHgOk && replayOk

end Mtg.Engine.Tests
