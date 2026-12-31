import Mtg.Engine.Card.Primitives
import Mtg.Engine.Card.TextChangeDerive
import Mtg.Engine.Card.ManaTypes
import Mtg.Engine.Mana
import Mtg.Engine.Card.Counter

/-!
# Pure Expression Algebra Leaf Types (`Card.ExprTypes`)

Non-mutual Layer-1 expression leaf enums, operators, keyword tags, cast-context
predicates, and scalar helpers (`VarId` through `ObjectCategory`) compiled ahead
of `Mtg.Engine.Card.Expr`'s mutually recursive expression core.
-/

namespace Mtg.Engine

/-- Lexical binding slot for an earlier step's post-replacement outcome
(CR 608.2c / 614.6). -/
structure VarId where
  idx : Nat
deriving DecidableEq, Inhabited, BEq

/-- Comparison operator for numeric conditions and predicates (CR 107.1). -/
inductive CmpOp where
  | eq | ne | lt | le | gt | ge
deriving DecidableEq, Inhabited, BEq

namespace CmpOp

/-- Evaluate `op` on two integers. -/
def eval : CmpOp → Int → Int → Bool
  | .eq, a, b => a == b
  | .ne, a, b => a != b
  | .lt, a, b => a < b
  | .le, a, b => a ≤ b
  | .gt, a, b => a > b
  | .ge, a, b => a ≥ b

end CmpOp

/-- Binary arithmetic operator for `ValueExpr.binary` (CR 107.1a). -/
inductive ArithOp where
  | add | sub | mul | divFloor | divCeil | max | min | absDiff | pow
deriving DecidableEq, Inhabited, BEq

namespace ArithOp

/-- Evaluate `op` on two integers. Division by zero yields `0` (CR 107.1a).
Exponentiation clamps negative exponents to `0` and positive exponents to `30`
to prevent runaway integer allocation. -/
def eval : ArithOp → Int → Int → Int
  | .add, a, b => a + b
  | .sub, a, b => a - b
  | .mul, a, b => a * b
  | .divFloor, a, b => if b == 0 then 0 else Int.fdiv a b
  | .divCeil, a, b =>
    if b == 0 then 0
    else if b > 0 then Int.fdiv (a + b - 1) b
    else -Int.fdiv (-a + (-b) - 1) (-b)
  | .max, a, b => Max.max a b
  | .min, a, b => Min.min a b
  | .absDiff, a, b => Int.ofNat (a - b).natAbs
  | .pow, a, b => if b < 0 then 0 else a ^ (Min.min b.toNat 30)

end ArithOp

/-- Aggregation operator over an evaluated set of objects (`ValueExpr.aggregate`). -/
inductive AggOp where
  | count | sum | max | min | countDistinct
deriving DecidableEq, Inhabited, BEq

/-- Numeric object characteristic (CR 109.3 / 202.3 / 208 / 209 / 210). -/
inductive StatKind where
  | power
  | toughness
  | powerPlusToughness
  | manaValue
  | loyalty
  | defense
  | toxicTotal
deriving DecidableEq, Inhabited, BEq

namespace StatKind

def oracleWord : StatKind → String
  | .power => "power"
  | .toughness => "toughness"
  | .powerPlusToughness => "total power and toughness"
  | .manaValue => "mana value"
  | .loyalty => "loyalty"
  | .defense => "defense"
  | .toxicTotal => "total toxic value"

def pluralOracleWord : StatKind → String
  | .power => "powers"
  | .toughness => "toughnesses"
  | .powerPlusToughness => "total powers and toughnesses"
  | .manaValue => "mana values"
  | .loyalty => "loyalties"
  | .defense => "defenses"
  | .toxicTotal => "total toxic values"

end StatKind

/-- Per-object numeric or distinctness metric aggregated by `ValueExpr.aggregate`. -/
inductive ObjectMetric where
  | one
  | stat (kind : StatKind)
  | counterCount (kind? : Option CounterKind := none)
  | colorCount
  | name
  /-- Number of times this creature has been declared as an attacker this turn (Moraug, Fury of Akoum). -/
  | timesAttackedThisTurn
deriving DecidableEq, Inhabited, BEq

/-- Numeric metric queried on a player (`ValueExpr.playerMetric` / `PlayerPred.metric`). -/
inductive PlayerMetric where
  | one
  | life
  | handSize
  | librarySize
  | graveyardSize
  | landsPlayedThisTurn
  | spellsCastThisTurn
  | cardsDrawnThisTurn
  | cardsDiscardedThisTurn
  | cardsMilledThisTurn
  | otherSpellsManaValueThisTurn
  | lifeGainedThisTurn
  | lifeLostThisTurn
  | unspentMana
  | unspentManaOfColor (color : Color)
  | poisonCounters
  | opponentsCount
  | dilemmasFacedThisTurn
  | spellsCastThisGame
  | extraTurnsBegunThisGame
  | opponentsAttackedThisTurn
  | opponentsAttackedThisCombat
  | opponentsDealtCombatDamageThisTurn
  | damageDealtToOpponentsThisTurn
  | speed
  | startingDeckSize
  | startingLife
  | commanderCastCount
  | commanderColorIdentityCount
  | turnsTakenThisGame
  | counterCount (kind : CounterKind)
  /-- Total number of counters of `kind` paid or lost by this player this turn (e.g. Blaster Hulk). -/
  | countersLostThisTurn (kind : CounterKind)
  /-- Number of permanent cards put into this player's graveyard from anywhere this turn (CR 700.11). -/
  | timesDescendedThisTurn
  /-- Total number of counters of all kinds currently on this player (CR 122.1, e.g. Lumbering Megasloth). -/
  | totalCounters
  /-- Total number of cards put into this player's graveyard from anywhere this turn (e.g. Fraying Sanity). -/
  | cardsPutIntoGraveyardThisTurn
  /-- Number of opponents of this player who lost life this turn, including opponents who
  subsequently lost the game (CR 119 / Teysa, Opulent Oligarch ruling 11503). -/
  | opponentsWhoLostLifeThisTurn
  /-- Number of creatures in this player's party: maximum distinct-creature assignment across
  Cleric, Rogue, Warrior, and Wizard creatures they control (0–4, CR 700.8a–b). -/
  | partySize
  /-- Number of lands that entered the battlefield under this player's control this turn
  (Smuggler's Share; counts both played lands and lands put onto the battlefield). -/
  | landsEnteredThisTurn
  /-- Number of times the Ring has tempted this player this game (CR 701.54, e.g. Frodo, Sauron's Bane). -/
  | timesRingTemptedThisGame
  /-- Total damage dealt to this player this turn from all sources (CR 120, e.g. Knollspine Dragon). -/
  | damageDealtThisTurn
deriving DecidableEq, Inhabited, BEq

/-- Kind of turn event counted by `ValueExpr.countTurnEvents`. -/
inductive TurnEventCountKind where
  /-- Permanents that entered the battlefield under matching player's control this turn (even if they later left). -/
  | enteredBattlefield
  /-- Permanents that were put into a graveyard from the battlefield (under matching player's control) this turn. -/
  | died
  /-- Distinct creatures that were declared as attackers (under matching player's control) this turn (even if they later left the battlefield). -/
  | attacked
  /-- Tokens created under matching player's control this turn (CR 111.1 / 701.7; excludes resolving copies of permanent spells). -/
  | createdTokens
  /-- Cards put into matching player's graveyard from their hand or library this turn (e.g. Welcome the Dead). -/
  | putIntoGraveyardFromHandOrLibrary
  /-- Permanents exiled from the battlefield under matching player's control this turn (e.g. Vren, the Relentless). -/
  | exiledFromBattlefield
  /-- Distinct source objects controlled by matching player when they dealt damage this turn
  (CR 400.7 / Case of the Burning Masks). -/
  | distinctDamageSources
  /-- Non-token cards matching `pred` (by arrival characteristics) put into matching player's
  graveyard from anywhere this turn (Case of the Gorgon's Kiss / Macabre Reconstruction). -/
  | cardPutIntoGraveyardFromAnywhere
  /-- Non-token cards matching `pred` (by arrival characteristics) put into matching player's
  graveyard from anywhere other than the battlefield this turn (Dimir Strandcatcher). -/
  | cardPutIntoGraveyardFromOtherThanBattlefield
  /-- Permanents matching `pred` (by LKI characteristics) that left the battlefield under
  matching player's control this turn (Kutzil's Flanker). -/
  | leftBattlefield
deriving DecidableEq, Inhabited, BEq

/-- Multiplicity kind queried by `ValueExpr.castCount` (CR 700.2 / 702.33c / 702.40 / 702.56 / 702.157). -/
inductive CastCountKind where
  | kicked
  | squad
  | replicate
  | modesChosen
  | storm
  | casualty
  | conspire
  | offspring
deriving DecidableEq, Inhabited, BEq

/-- Post-replacement numeric outcome read from a bound step (`ValueExpr.stepMetric`, CR 614.6). -/
inductive StepMetric where
  /-- Number of objects / permanents affected or moved in the step (CR 713.8e: 1 for a melded permanent). -/
  | movedCount
  /-- Number of physical cards that changed zones in the step (CR 713.8e: 2 for a split melded permanent). -/
  | movedCardsCount
  /-- Number of cards revealed during the step (e.g. Audacious Reshapers). -/
  | revealedCardsCount
  /-- Number of cards moved from a hand in the step (e.g. Deadly Cover-Up). -/
  | movedFromHandCount
  /-- Number of cards put into a graveyard in the step (e.g. Intrude on the Mind). -/
  | movedToGraveyardCount
  | maxMovedPerPlayer
  | createdCount
  | damageDealt
  | excessDamage
  | lifeChanged
  | countersChanged
  | sumPower
  | chosenNumber
  | dieResult
  | oddCount
  | evenCount
  /-- Number of dice rolled in the step whose result was exactly 6 (Luck Bobblehead). -/
  | rolledSixCount
  /-- Number of objects in `stepObjects` that share a mana value with at least one other object in `stepObjects` (Vault 21: House Gambit). -/
  | matchingManaValueCount
  | distinctPlayersAffected
  | headsCount
  | powerDiff
  | clashWon
  | controllerLifeLost
  /-- Number of cards put on top of a library during a surveil/scry step (Starving Revenant). -/
  | putOnTopCount
  /-- Number of votes cast for option A in a `PlayerOp.secretVoteCount` step (Truth or Consequences). -/
  | optACount
  /-- Number of votes cast for option B in a `PlayerOp.secretVoteCount` step (Truth or Consequences). -/
  | optBCount
deriving DecidableEq, Inhabited, BEq

/-- Named player role carried by a triggering event (`PlayerExpr.triggerPlayer`). -/
inductive TriggerPlayerRole where
  | actor
  | caster
  | damagedPlayer
  | defendingPlayer
  | controllerOfSubject
  | ownerOfSubject
  | giftOpponent
  | assistingPlayer
deriving DecidableEq, Inhabited, BEq

/-- Relationship of a player to the evaluating controller (CR 102 / 810). -/
inductive PlayerRelation where
  | you
  | opponent
  | teammate
  | yourTeam
  | anyPlayer
deriving DecidableEq, Inhabited, BEq

/-- Count / arity range for selections and target slots (CR 115.1 / 601.2c). -/
inductive CountRange where
  | exact (n : Nat)
  | exactX
  | upToX
  | upTo (n : Nat)
  | between (lo hi : Nat)
  | anyNumber
deriving DecidableEq, Inhabited, BEq

/-- Subtype reference: printed literal, creature type chosen on the source (CR 614.12),
or creature type chosen by an earlier step (`VarId`). -/
inductive SubtypeRef where
  | literal (subtype : CardSubtype)
  | chosenOnSource
  | fromStep (v : VarId)
  /-- Any creature type chosen in step `v` (e.g. Harsh Mercy: "Each player chooses a creature type"). -/
  | anyFromStep (v : VarId)
deriving DecidableEq, Inhabited, BEq, HasTextChange

/-- Color reference: printed literal, color chosen on the source, commander color identity,
or color chosen by an earlier step (`VarId`) (CR 105 / 614.12 / 903.4). -/
inductive ColorRef where
  | literal (color : Color)
  | chosenOnSource
  | commanderIdentity
  | fromStep (v : VarId)
deriving DecidableEq, Inhabited, BEq, HasTextChange

/-- Card name reference: printed literal, last card name chosen on the source (CR 201.4 / 614.12),
or any card name chosen for the source (Day of the Moon). -/
inductive NameRef where
  | literal (name : String)
  | chosenOnSource
  | anyChosenOnSource
deriving DecidableEq, Inhabited, BEq

/-- Parity reference: literal odd/even, parity chosen on the source (CR 614.12),
or parity chosen by an earlier step (`VarId`). -/
inductive ParityRef where
  | odd
  | even
  | chosenOnSource
  | fromStep (v : VarId)
deriving DecidableEq, Inhabited, BEq

/-- Non-evergreen / expansion-mechanic parameter-free CR 702 keyword abilities,
nested under `SimpleKeyword.mechanic` so `SimpleKeyword` stays well within the
`< 100` constructor budget. -/
inductive MechanicKeyword where
  /-- CR 702.91 -/
  | battleCry
  /-- CR 702.121 -/
  | melee
  /-- CR 702.88 -/
  | rebound
  /-- CR 702.125 -/
  | undaunted
  /-- CR 702.124: You can have two commanders if both have partner. -/
  | partner
  /-- CR 702.66: Each card you exile from your graveyard while casting this spell pays for {1}. -/
  | delve
  /-- CR 702.40: When you cast this spell, copy it for each spell cast before it this turn. -/
  | storm
  /-- CR 702.100: Whenever a creature you control enters, if it has greater power or toughness than this creature, put a +1/+1 counter on this creature. -/
  | evolve
  /-- CR 702.90: Deals damage to creatures as `-1 / -1` counters and to players as poison counters. -/
  | infect
  /-- CR 702.172: Choose one or more additional costs as you cast this spell. -/
  | spree
  /-- CR 702.191: Whenever you cast a spell, if this permanent is a creature and the amount of mana
  spent to cast that spell is greater than this creature's power or toughness, put a +1/+1 counter on it. -/
  | increment
  /-- CR 702.192: First time a spell you control with this name resolves, create a recurring
  precombat-main delayed trigger to copy and cast it free; then exile this spell. -/
  | paradigm
  /-- CR 702.118: This creature can't be blocked by creatures with greater power. -/
  | skulk
  /-- CR 702.114: CDA — This card has no color (in all zones). -/
  | devoid
  /-- CR 702.69: When you cast this spell, copy it for each permanent put into a graveyard from the battlefield this turn. -/
  | gravestorm
  /-- CR 702.81: You may cast this card from your graveyard by discarding a land card in addition to paying its other costs. -/
  | retrace
  /-- CR 702.102: You may cast one or both halves of this split card from your hand. -/
  | fuse
  /-- CR 702.136: This permanent enters with your choice of a +1/+1 counter or haste. -/
  | riot
  /-- CR 702.13: This creature can't be blocked except by artifact creatures and/or creatures that share a color with it. -/
  | intimidate
  /-- CR 702.31: This creature can't be blocked by creatures without horsemanship. -/
  | horsemanship
  /-- CR 702.79: When this permanent is put into a graveyard from the battlefield, if it had no `-1 / -1` counters on it, return it to the battlefield under its owner's control with a `-1 / -1` counter on it. -/
  | persist
  /-- CR 702.80: This deals damage to creatures in the form of `-1 / -1` counters. -/
  | wither
  /-- CR 702.78: As an additional cost to cast this spell, you may tap two untapped creatures you control that each share a color with it. When you do, copy it. -/
  | conspire
  /-- CR 702.150: If life was paid for Phyrexian mana symbols while casting this planeswalker, it enters with two fewer loyalty counters for each such symbol. -/
  | compleated
  /-- CR 702.115: Whenever this creature deals combat damage to a player, that player exiles the top card of their library. -/
  | ingest
  /-- CR 702.134: Whenever this creature attacks, put a +1/+1 counter on target attacking creature with lesser power. -/
  | mentor
  /-- CR 702.182: When this Equipment enters, create a 1/1 colorless Hero creature token, then attach this Equipment to it. -/
  | jobSelect
  /-- CR 702.163: When this Equipment enters, create a 2/2 red Rebel creature token, then attach this Equipment to it. -/
  | forMirrodin
  /-- CR 702.105: Whenever this creature attacks the player with the most life or tied for most life, put a +1/+1 counter on this creature. -/
  | dethrone
  /-- CR 702.25: Whenever this creature becomes blocked by a creature without flanking, the blocking creature gets `-1 / -1` until end of turn. -/
  | flanking
  /-- CR 702.149: Whenever this creature and at least one other creature with power greater than this creature's power attack, put a +1/+1 counter on this creature. -/
  | training
  /-- CR 702.161: During your turn, this permanent is an artifact creature in addition to its other types. -/
  | livingMetal
  /-- CR 702.54b: This permanent enters with X +1/+1 counters on it, where X is the total damage your opponents have been dealt this turn. -/
  | bloodthirstX
  /-- CR 702.183: Tiered — choose one additional cost as you cast this modal spell. -/
  | tiered
  /-- CR 702.98a: You may have this permanent enter with an additional +1/+1 counter on it; it can't block as long as it has a +1/+1 counter on it. -/
  | unleash
  /-- CR 702.127a: Cast this half of this split card only from your graveyard; exile it instead if it would leave the stack. -/
  | aftermath
  /-- CR 702.156a: This permanent enters with X +1/+1 counters on it; when this permanent enters, if X is 5 or more, draw a card. -/
  | ravenous
  /-- CR 702.95a: Pair this creature with another unpaired creature when either enters under your control. -/
  | soulbond
  /-- CR 702.110a: When this creature enters, you may sacrifice a creature. -/
  | exploit
  /-- CR 702.89a: If enchanted permanent would be destroyed, instead remove all damage marked on it and destroy this Aura. -/
  | umbraArmor
  /-- CR 702.155a: Read ahead — as this Saga enters, choose a chapter and start with that many lore counters; skipped chapters don't trigger on the turn it enters. -/
  | readAhead
  /-- CR 702.22: Banding — creatures with banding and up to one without can attack in a band; controller divides combat damage among creatures in the band. -/
  | banding
  /-- CR 702.133a: Jump-start — you may cast this card from your graveyard if the resulting spell is an instant or sorcery spell by discarding a card as an additional cost; if cast using its jump-start ability, exile it instead of putting it anywhere else any time it would leave the stack. -/
  | jumpStart
  /-- CR 702.39a: Provoke — whenever this creature attacks, you may choose to have target creature defending player controls block this creature this combat if able; if you do, untap that creature. -/
  | provoke
  /-- CR 702.99a: Cipher — if this spell is represented by a card, you may exile this card encoded on a creature you control; for as long as it's encoded on that creature, that creature has "Whenever this creature deals combat damage to a player, you may copy the encoded card and you may cast the copy without paying its mana cost." -/
  | cipher
  /-- CR 702.154a: Enlist — as this creature attacks, you may tap a nonattacking creature you control without summoning sickness; when you do, add its power to this creature's until end of turn. -/
  | enlist
  /-- CR 702.55a: Haunt — on a permanent, when this permanent is put into a graveyard from the battlefield, exile it haunting target creature; on an instant or sorcery spell, when this spell is put into a graveyard during its resolution, exile it haunting target creature. -/
  | haunt
  /-- CR 702.26a: Phasing — during your untap step before untapping, phased-in permanents with phasing you control phase out simultaneously as phased-out permanents phase in. -/
  | phasing
  /-- CR 702.124m: Doctor's companion — you can have two commanders if the other is the Doctor. -/
  | doctorsCompanion
  /-- CR 702.166a: Bargain — you may sacrifice an artifact, enchantment, or token as you cast this spell. -/
  | bargain
deriving DecidableEq, Inhabited, BEq

namespace MechanicKeyword

def oracleName : MechanicKeyword → String
  | .battleCry => "battle cry"
  | .melee => "melee"
  | .rebound => "rebound"
  | .undaunted => "undaunted"
  | .partner => "partner"
  | .delve => "delve"
  | .storm => "storm"
  | .evolve => "evolve"
  | .infect => "infect"
  | .spree => "spree"
  | .increment => "increment"
  | .paradigm => "paradigm"
  | .skulk => "skulk"
  | .devoid => "devoid"
  | .gravestorm => "gravestorm"
  | .retrace => "retrace"
  | .fuse => "fuse"
  | .riot => "riot"
  | .intimidate => "intimidate"
  | .horsemanship => "horsemanship"
  | .persist => "persist"
  | .wither => "wither"
  | .conspire => "conspire"
  | .compleated => "compleated"
  | .ingest => "ingest"
  | .mentor => "mentor"
  | .jobSelect => "job select"
  | .forMirrodin => "for Mirrodin!"
  | .dethrone => "dethrone"
  | .flanking => "flanking"
  | .training => "training"
  | .livingMetal => "living metal"
  | .bloodthirstX => "bloodthirst X"
  | .tiered => "tiered"
  | .unleash => "unleash"
  | .aftermath => "aftermath"
  | .ravenous => "ravenous"
  | .soulbond => "soulbond"
  | .exploit => "exploit"
  | .umbraArmor => "umbra armor"
  | .readAhead => "read ahead"
  | .banding => "banding"
  | .jumpStart => "jump-start"
  | .provoke => "provoke"
  | .cipher => "cipher"
  | .enlist => "enlist"
  | .haunt => "haunt"
  | .phasing => "phasing"
  | .doctorsCompanion => "Doctor's companion"
  | .bargain => "bargain"

def all : List MechanicKeyword := [
  .battleCry, .melee, .rebound, .undaunted, .partner, .delve, .storm, .evolve,
  .infect, .spree, .increment, .paradigm, .skulk, .devoid, .gravestorm, .retrace, .fuse, .riot,
  .intimidate, .horsemanship, .persist, .wither, .conspire, .compleated, .ingest, .mentor, .jobSelect,
  .forMirrodin, .dethrone, .flanking, .training, .livingMetal, .bloodthirstX, .tiered, .unleash, .aftermath, .ravenous,
  .soulbond, .exploit, .umbraArmor, .readAhead, .banding, .jumpStart, .provoke, .cipher, .enlist, .haunt, .phasing, .doctorsCompanion, .bargain
]

def ofName? : String → Option MechanicKeyword
  | "battle cry" => some .battleCry
  | "melee" => some .melee
  | "rebound" => some .rebound
  | "undaunted" => some .undaunted
  | "partner" => some .partner
  | "delve" => some .delve
  | "storm" => some .storm
  | "evolve" => some .evolve
  | "infect" => some .infect
  | "spree" => some .spree
  | "increment" => some .increment
  | "paradigm" => some .paradigm
  | "skulk" => some .skulk
  | "devoid" => some .devoid
  | "gravestorm" => some .gravestorm
  | "retrace" => some .retrace
  | "fuse" => some .fuse
  | "riot" => some .riot
  | "intimidate" => some .intimidate
  | "horsemanship" => some .horsemanship
  | "persist" => some .persist
  | "wither" => some .wither
  | "conspire" => some .conspire
  | "compleated" => some .compleated
  | "ingest" => some .ingest
  | "mentor" => some .mentor
  | "job select" => some .jobSelect
  | "for mirrodin!" | "for Mirrodin!" => some .forMirrodin
  | "dethrone" => some .dethrone
  | "flanking" => some .flanking
  | "training" => some .training
  | "living metal" => some .livingMetal
  | "bloodthirst x" | "bloodthirst X" => some .bloodthirstX
  | "tiered" => some .tiered
  | "unleash" => some .unleash
  | "aftermath" => some .aftermath
  | "ravenous" => some .ravenous
  | "soulbond" => some .soulbond
  | "exploit" => some .exploit
  | "umbra armor" => some .umbraArmor
  | "read ahead" => some .readAhead
  | "banding" => some .banding
  | "jump-start" => some .jumpStart
  | "provoke" => some .provoke
  | "cipher" => some .cipher
  | "enlist" => some .enlist
  | "haunt" => some .haunt
  | "phasing" => some .phasing
  | "doctor's companion" | "Doctor's companion" => some .doctorsCompanion
  | "bargain" => some .bargain
  | _ => none

def isCumulative : MechanicKeyword → Bool
  | .battleCry | .melee | .undaunted | .storm | .evolve | .increment | .gravestorm | .riot | .conspire | .ingest | .mentor | .jobSelect | .forMirrodin | .dethrone | .flanking | .training | .bloodthirstX | .unleash | .ravenous | .soulbond | .exploit | .provoke | .enlist | .haunt => true
  | _ => false

def displayOffset : MechanicKeyword → Nat
  | .battleCry => 0
  | .melee => 1
  | .rebound => 2
  | .undaunted => 3
  | .partner => 4
  | .delve => 5
  | .storm => 6
  | .evolve => 7
  | .infect => 8
  | .spree => 9
  | .increment => 10
  | .paradigm => 11
  | .skulk => 12
  | .devoid => 13
  | .gravestorm => 14
  | .retrace => 15
  | .fuse => 16
  | .riot => 17
  | .intimidate => 18
  | .horsemanship => 19
  | .persist => 20
  | .wither => 21
  | .conspire => 22
  | .compleated => 23
  | .ingest => 24
  | .mentor => 25
  | .jobSelect => 26
  | .forMirrodin => 27
  | .dethrone => 28
  | .flanking => 29
  | .training => 30
  | .livingMetal => 31
  | .bloodthirstX => 32
  | .tiered => 33
  | .unleash => 34
  | .aftermath => 35
  | .ravenous => 36
  | .soulbond => 37
  | .exploit => 38
  | .umbraArmor => 39
  | .readAhead => 40
  | .banding => 41
  | .jumpStart => 42
  | .provoke => 43
  | .cipher => 44
  | .enlist => 45
  | .haunt => 46
  | .phasing => 47
  | .doctorsCompanion => 48
  | .bargain => 49

instance : ToString MechanicKeyword := ⟨oracleName⟩

end MechanicKeyword

/-- Parameter-free MB2 playtest keyword abilities, nested under
`SimpleKeyword.playtest` so `SimpleKeyword` stays well within the `< 100`
constructor budget. -/
inductive PlaytestSimpleKeyword where
  | annihinfect
  | sinecure
  | nimble
  | thoughtweft
  | buddyList
  | positioning
  | coststorm
  | deworded
  | planeswalkerwalk
  | hope
  | planet
  | forbidden
  | bedtimeStory
  | tantrum
  | legacy
  | grazingType
  | proliferatelink
  | daunt
  | partnerWithItself
deriving DecidableEq, Inhabited, BEq

namespace PlaytestSimpleKeyword

def oracleName : PlaytestSimpleKeyword → String
  | .annihinfect => "annihinfect"
  | .sinecure => "sinecure"
  | .nimble => "nimble"
  | .thoughtweft => "thoughtweft"
  | .buddyList => "buddy list"
  | .positioning => "positioning"
  | .coststorm => "coststorm"
  | .deworded => "deworded"
  | .planeswalkerwalk => "planeswalkerwalk"
  | .hope => "hope"
  | .planet => "planet"
  | .forbidden => "forbidden"
  | .bedtimeStory => "bedtime story"
  | .tantrum => "tantrum"
  | .legacy => "legacy"
  | .grazingType => "grazing type"
  | .proliferatelink => "proliferatelink"
  | .daunt => "daunt"
  | .partnerWithItself => "partner with itself"

def all : List PlaytestSimpleKeyword := [
  .annihinfect, .sinecure, .nimble, .thoughtweft, .buddyList, .positioning,
  .coststorm, .deworded, .planeswalkerwalk, .hope, .planet, .forbidden,
  .bedtimeStory, .tantrum, .legacy, .grazingType, .proliferatelink, .daunt,
  .partnerWithItself
]

def ofName? : String → Option PlaytestSimpleKeyword
  | "annihinfect" => some .annihinfect
  | "sinecure" => some .sinecure
  | "nimble" => some .nimble
  | "thoughtweft" => some .thoughtweft
  | "buddy list" => some .buddyList
  | "positioning" => some .positioning
  | "coststorm" => some .coststorm
  | "deworded" => some .deworded
  | "planeswalkerwalk" => some .planeswalkerwalk
  | "hope" => some .hope
  | "planet" => some .planet
  | "forbidden" => some .forbidden
  | "bedtime story" => some .bedtimeStory
  | "tantrum" => some .tantrum
  | "legacy" => some .legacy
  | "grazing type" => some .grazingType
  | "proliferatelink" => some .proliferatelink
  | "daunt" => some .daunt
  | "partner with itself" => some .partnerWithItself
  | _ => none

def isCumulative : PlaytestSimpleKeyword → Bool
  | .annihinfect | .coststorm | .planet | .grazingType => true
  | _ => false

def displayOffset : PlaytestSimpleKeyword → Nat
  | .annihinfect => 0
  | .sinecure => 1
  | .nimble => 2
  | .thoughtweft => 3
  | .buddyList => 4
  | .positioning => 5
  | .coststorm => 6
  | .deworded => 7
  | .planeswalkerwalk => 8
  | .hope => 9
  | .planet => 10
  | .forbidden => 11
  | .bedtimeStory => 12
  | .tantrum => 13
  | .legacy => 14
  | .grazingType => 15
  | .proliferatelink => 16
  | .daunt => 17
  | .partnerWithItself => 18

instance : ToString PlaytestSimpleKeyword := ⟨oracleName⟩

end PlaytestSimpleKeyword

/-- Parameter-free CR 702 keyword abilities (stratified via `MechanicKeyword` so
the top-level inductive stays well within the `< 100` constructor budget). -/
inductive SimpleKeyword where
  /-- CR 702.9 -/
  | flying
  /-- CR 702.7 -/
  | firstStrike
  /-- CR 702.4 -/
  | doubleStrike
  /-- CR 702.2 -/
  | deathtouch
  /-- CR 702.147: can't block; when it attacks, sacrifice it at end of combat. -/
  | decayed
  /-- CR 702.3 -/
  | defender
  /-- CR 702.83: whenever a creature you control attacks alone, it gets +1/+1 until EOT. -/
  | exalted
  /-- CR 702.8 -/
  | flash
  /-- CR 702.10 -/
  | haste
  /-- CR 702.12 -/
  | indestructible
  /-- CR 702.15 -/
  | lifelink
  /-- CR 702.111 -/
  | menace
  /-- CR 702.17 -/
  | reach
  /-- CR 702.19 -/
  | trample
  /-- CR 702.20 -/
  | vigilance
  /-- CR 702.28 -/
  | shadow
  /-- CR 702.73 -/
  | changeling
  /-- CR 702.61 -/
  | splitSecond
  /-- CR 702.51 -/
  | convoke
  /-- CR 702.126 -/
  | improvise
  /-- CR 702.131 -/
  | ascend
  /-- HOB keyword ability granting `PlayerDesignation.enduringStory`. -/
  | storied
  /-- CR 702.145 -/
  | daybound
  /-- CR 702.145 -/
  | nightbound
  /-- CR 702.108 -/
  | prowess
  /-- CR 702.85 -/
  | cascade
  /-- CR 702.116 -/
  | myriad
  /-- CR 702.93 -/
  | undying
  /-- CR 702.101 -/
  | extort
  /-- CR 702.184 -/
  | station
  /-- CR 702.44 -/
  | sunburst
  /-- CR 702.18 -/
  | shroud
  /-- CR 702.36 -/
  | fear
  /-- Non-evergreen / expansion-mechanic parameter-free keywords (`MechanicKeyword`). -/
  | mechanic (kw : MechanicKeyword)
  /-- MB2 playtest parameter-free keywords (`PlaytestSimpleKeyword`). -/
  | playtest (kw : PlaytestSimpleKeyword)
deriving DecidableEq, Inhabited, BEq

namespace SimpleKeyword

/-- Lowercase Oracle name of `kw`. -/
def oracleName : SimpleKeyword → String
  | .flying => "flying"
  | .firstStrike => "first strike"
  | .doubleStrike => "double strike"
  | .deathtouch => "deathtouch"
  | .decayed => "decayed"
  | .defender => "defender"
  | .exalted => "exalted"
  | .flash => "flash"
  | .haste => "haste"
  | .indestructible => "indestructible"
  | .lifelink => "lifelink"
  | .menace => "menace"
  | .reach => "reach"
  | .trample => "trample"
  | .vigilance => "vigilance"
  | .shadow => "shadow"
  | .changeling => "changeling"
  | .splitSecond => "split second"
  | .convoke => "convoke"
  | .improvise => "improvise"
  | .ascend => "ascend"
  | .storied => "storied"
  | .daybound => "daybound"
  | .nightbound => "nightbound"
  | .prowess => "prowess"
  | .cascade => "cascade"
  | .myriad => "myriad"
  | .undying => "undying"
  | .extort => "extort"
  | .station => "station"
  | .sunburst => "sunburst"
  | .shroud => "shroud"
  | .fear => "fear"
  | .mechanic m => m.oracleName
  | .playtest p => p.oracleName

/-- Every `SimpleKeyword` in canonical display order. -/
def all : List SimpleKeyword := [
  .flash, .haste, .vigilance, .flying, .menace, .shroud, .indestructible, .reach,
  .trample, .deathtouch, .decayed, .defender, .exalted, .lifelink,
  .firstStrike, .doubleStrike, .fear, .storied, .prowess, .ascend, .shadow,
  .changeling, .splitSecond, .convoke, .improvise, .daybound, .nightbound,
  .cascade, .myriad, .undying, .extort, .station, .sunburst
] ++ MechanicKeyword.all.map .mechanic ++ PlaytestSimpleKeyword.all.map .playtest

/-- Parse a case-insensitive Oracle name into a `SimpleKeyword`. -/
def ofName? (s : String) : Option SimpleKeyword :=
  let low := s.trimAscii.copy.map Char.toLower
  match low with
  | "flying" => some .flying
  | "first strike" => some .firstStrike
  | "double strike" => some .doubleStrike
  | "deathtouch" => some .deathtouch
  | "decayed" => some .decayed
  | "defender" => some .defender
  | "exalted" => some .exalted
  | "flash" => some .flash
  | "haste" => some .haste
  | "indestructible" => some .indestructible
  | "lifelink" => some .lifelink
  | "menace" => some .menace
  | "reach" => some .reach
  | "trample" => some .trample
  | "vigilance" => some .vigilance
  | "shadow" => some .shadow
  | "changeling" => some .changeling
  | "split second" => some .splitSecond
  | "convoke" => some .convoke
  | "improvise" => some .improvise
  | "ascend" => some .ascend
  | "storied" => some .storied
  | "daybound" => some .daybound
  | "nightbound" => some .nightbound
  | "prowess" => some .prowess
  | "cascade" => some .cascade
  | "myriad" => some .myriad
  | "undying" => some .undying
  | "extort" => some .extort
  | "station" => some .station
  | "sunburst" => some .sunburst
  | "shroud" => some .shroud
  | "fear" => some .fear
  | _ =>
    match MechanicKeyword.ofName? low with
    | some m => some (.mechanic m)
    | none => (PlaytestSimpleKeyword.ofName? low).map .playtest

/-- True when multiple instances of `kw` trigger or apply separately
(CR 113.2c; 702.25b / 702.39b / 702.40b / 702.44d / 702.54c / 702.83b / 702.85 / 702.91b / 702.98a /
702.100d / 702.101b / 702.105b / 702.108b / 702.115b / 702.116b / 702.121b / 702.125c / 702.136b /
702.149b / 702.163a / 702.182a). -/
def isCumulative : SimpleKeyword → Bool
  | .sunburst | .prowess | .cascade | .exalted | .myriad | .extort => true
  | .mechanic m => m.isCumulative
  | .playtest p => p.isCumulative
  | _ => false

instance : ToString SimpleKeyword := ⟨oracleName⟩

end SimpleKeyword

/-- Pure `Nat`-counted CR 702 keywords shared by `KeywordAbility.counted` and
`ParamKeywordTag.counted` so both inductives stay well under the `< 100`
constructor budget. -/
inductive CountedKeyword where
  /-- Hideaway `count` (CR 702.75). -/
  | hideaway
  /-- Saddle `power` (CR 702.171). -/
  | saddle
  /-- Vanishing `n` (CR 702.63; `0` = Vanishing without number per CR 702.63b). -/
  | vanishing
  /-- Dredge `n` (CR 702.52). -/
  | dredge
  /-- Firebending `n` (CR 702.189). -/
  | firebending
  /-- Devour `factor` (CR 702.82). -/
  | devour
  /-- Casualty `power` (CR 702.153). -/
  | casualty
  /-- Annihilator `count` (CR 702.86). -/
  | annihilator
  /-- Backup `count` (CR 702.165). -/
  | backup
  /-- Graft `count` (CR 702.58). -/
  | graft
  /-- Modular `count` (CR 702.43). -/
  | modular
  /-- Afterlife `count` (CR 702.135). -/
  | afterlife
  /-- Bushido `count` (CR 702.45). -/
  | bushido
  /-- Poisonous `count` (CR 702.70). -/
  | poisonous
  /-- Frenzy `count` (CR 702.68). -/
  | frenzy
  /-- Afflict `count` (CR 702.130). -/
  | afflict
  /-- Rampage `count` (CR 702.23). -/
  | rampage
  /-- Soulshift `count` (CR 702.46). -/
  | soulshift
  /-- Fading `count` (CR 702.32). -/
  | fading
  /-- Devour land `count` (CR 702.82c, e.g. Famished Worldsire). -/
  | devourLand
  /-- Devour Food `count` (CR 702.82c, e.g. Feasting Hobbit). -/
  | devourFood
  /-- Fabricate `count` (CR 702.123). -/
  | fabricate
  /-- Bloodthirst `count` (CR 702.54a). -/
  | bloodthirst
  /-- Absorb `count` (CR 702.64a). -/
  | absorb
  /-- Renown `count` (CR 702.112a). -/
  | renown
  /-- Mobilize `count` (CR 702.181a). -/
  | mobilize
  /-- Amplify `count` (CR 702.38a). -/
  | amplify
deriving DecidableEq, Inhabited, BEq, HasTextChange

namespace CountedKeyword

def oracleName : CountedKeyword → String
  | .hideaway => "hideaway"
  | .saddle => "saddle"
  | .vanishing => "vanishing"
  | .dredge => "dredge"
  | .firebending => "firebending"
  | .devour => "devour"
  | .casualty => "casualty"
  | .annihilator => "annihilator"
  | .backup => "backup"
  | .graft => "graft"
  | .modular => "modular"
  | .afterlife => "afterlife"
  | .bushido => "bushido"
  | .poisonous => "poisonous"
  | .frenzy => "frenzy"
  | .afflict => "afflict"
  | .rampage => "rampage"
  | .soulshift => "soulshift"
  | .fading => "fading"
  | .devourLand => "devour land"
  | .devourFood => "devour Food"
  | .fabricate => "fabricate"
  | .bloodthirst => "bloodthirst"
  | .absorb => "absorb"
  | .renown => "renown"
  | .mobilize => "mobilize"
  | .amplify => "amplify"

def all : List CountedKeyword := [
  .hideaway, .saddle, .vanishing, .dredge, .firebending, .devour, .casualty,
  .annihilator, .backup, .graft, .modular, .afterlife, .bushido, .poisonous, .frenzy, .afflict, .rampage,
  .soulshift, .fading, .devourLand, .fabricate, .bloodthirst, .absorb, .renown, .mobilize, .amplify, .devourFood
]

def ofOracle? : String → Option CountedKeyword
  | "hideaway" => some .hideaway
  | "saddle" => some .saddle
  | "vanishing" => some .vanishing
  | "dredge" => some .dredge
  | "firebending" => some .firebending
  | "devour" => some .devour
  | "casualty" => some .casualty
  | "annihilator" => some .annihilator
  | "backup" => some .backup
  | "graft" => some .graft
  | "modular" => some .modular
  | "afterlife" => some .afterlife
  | "bushido" => some .bushido
  | "poisonous" => some .poisonous
  | "frenzy" => some .frenzy
  | "afflict" => some .afflict
  | "rampage" => some .rampage
  | "soulshift" => some .soulshift
  | "fading" => some .fading
  | "devour land" => some .devourLand
  | "devour Food" | "devour food" => some .devourFood
  | "fabricate" => some .fabricate
  | "bloodthirst" => some .bloodthirst
  | "absorb" => some .absorb
  | "renown" => some .renown
  | "mobilize" => some .mobilize
  | "amplify" => some .amplify
  | _ => none

def isCumulative : CountedKeyword → Bool
  | .hideaway | .vanishing | .firebending | .devour | .devourLand | .devourFood | .casualty
  | .annihilator | .backup | .graft | .modular | .afterlife | .bushido
  | .poisonous | .frenzy | .afflict | .rampage | .soulshift | .fading | .fabricate | .bloodthirst | .absorb | .renown | .mobilize | .amplify => true
  | .saddle | .dredge => false

def displayOffset : CountedKeyword → Nat
  | .hideaway => 0
  | .saddle => 1
  | .vanishing => 2
  | .dredge => 3
  | .firebending => 4
  | .devour => 5
  | .casualty => 6
  | .annihilator => 7
  | .backup => 8
  | .graft => 9
  | .modular => 10
  | .afterlife => 11
  | .bushido => 12
  | .poisonous => 13
  | .frenzy => 14
  | .afflict => 15
  | .rampage => 16
  | .soulshift => 17
  | .fading => 18
  | .devourLand => 19
  | .fabricate => 20
  | .bloodthirst => 21
  | .absorb => 22
  | .renown => 23
  | .mobilize => 24
  | .amplify => 25
  | .devourFood => 26

instance : ToString CountedKeyword := ⟨oracleName⟩

end CountedKeyword

/-- Parameterized MB2 playtest keyword tags nested under `ParamKeywordTag.playtest`. -/
inductive PlaytestParamKeywordTag where
  | equipmentSwap
  | shackle
  | libraryNinjutsu
  | multicleave
  | spliceInstantOrSorcery
  | assistKicker
  | flashforward
  | host
  | teach
  | spaceship
  | negamorph
  | landCasualty
deriving DecidableEq, Inhabited, BEq, HasTextChange

namespace PlaytestParamKeywordTag

def oracleName : PlaytestParamKeywordTag → String
  | .equipmentSwap => "equipment swap"
  | .shackle => "shackle"
  | .libraryNinjutsu => "library ninjutsu"
  | .multicleave => "multicleave"
  | .spliceInstantOrSorcery => "splice onto instant or sorcery"
  | .assistKicker => "assist kicker"
  | .flashforward => "flashforward"
  | .host => "host"
  | .teach => "teach"
  | .spaceship => "spaceship"
  | .negamorph => "negamorph"
  | .landCasualty => "land casualty"

def ofOracle? : String → Option PlaytestParamKeywordTag
  | "equipment swap" => some .equipmentSwap
  | "shackle" => some .shackle
  | "library ninjutsu" => some .libraryNinjutsu
  | "multicleave" => some .multicleave
  | "splice onto instant or sorcery" => some .spliceInstantOrSorcery
  | "assist kicker" => some .assistKicker
  | "flashforward" => some .flashforward
  | "host" => some .host
  | "teach" => some .teach
  | "spaceship" => some .spaceship
  | "negamorph" => some .negamorph
  | "land casualty" => some .landCasualty
  | _ => none

end PlaytestParamKeywordTag

/-- Parameterized CR 702 keyword tag matched by `KeywordTag.param`. -/
inductive ParamKeywordTag where
  | hexproof
  | ward
  | toxic
  | protection
  | landwalk (subtype? : Option CardSubtype := none)
  | affinity
  | equip
  | cycling
  | kicker
  | gift
  | flashback
  | morph
  | megamorph
  | disguise
  | impending
  | sneak
  | crew
  | teamwork
  | beamMeUp
  | squad
  | multikicker
  | suspend
  | replicate
  | livingWeapon
  | assist
  | demonstrate
  | startYourEngines
  | evoke
  | escape
  | champion
  | overload
  | webSlinging
  | mayhem
  | unearth
  | miracle
  | escalate
  | entwine
  | buyback
  | echo
  | encore
  | bestow
  | partnerLabel
  | partnerWith
  | foretell
  | companion
  | cumulativeUpkeep
  | outlast
  | warp
  | ninjutsu
  | commanderNinjutsu
  | blitz
  | dash
  | spectacle
  | reinforce
  | transfigure
  | transmute
  | harmonize
  | eternalize
  | embalm
  | madness
  | emerge
  | offering
  | disturb
  | splice
  | freerunning
  | surge
  | prowl
  | levelUp
  | scavenge
  | offspring
  | reconfigure
  | prototype
  | plot
  | cleave
  | recover
  | fortify
  | auraSwap
  | mutate
  | craft
  | moreThanMeetsTheEye
  | counted (kind : CountedKeyword)
  | playtest (tag : PlaytestParamKeywordTag)
deriving DecidableEq, Inhabited, BEq, HasTextChange

namespace ParamKeywordTag

def oracleName : ParamKeywordTag → String
  | .hexproof => "hexproof"
  | .ward => "ward"
  | .toxic => "toxic"
  | .protection => "protection"
  | .landwalk (some sub) => s!"{sub.englishName.map Char.toLower}walk"
  | .landwalk none => "landwalk"
  | .affinity => "affinity"
  | .equip => "equip"
  | .cycling => "cycling"
  | .kicker => "kicker"
  | .gift => "gift"
  | .flashback => "flashback"
  | .morph => "morph"
  | .megamorph => "megamorph"
  | .disguise => "disguise"
  | .impending => "impending"
  | .sneak => "sneak"
  | .crew => "crew"
  | .teamwork => "teamwork"
  | .beamMeUp => "beam me up"
  | .squad => "squad"
  | .multikicker => "multikicker"
  | .suspend => "suspend"
  | .replicate => "replicate"
  | .livingWeapon => "living weapon"
  | .assist => "assist"
  | .demonstrate => "demonstrate"
  | .startYourEngines => "start your engines!"
  | .evoke => "evoke"
  | .escape => "escape"
  | .champion => "champion"
  | .overload => "overload"
  | .webSlinging => "web-slinging"
  | .mayhem => "mayhem"
  | .unearth => "unearth"
  | .miracle => "miracle"
  | .escalate => "escalate"
  | .entwine => "entwine"
  | .buyback => "buyback"
  | .echo => "echo"
  | .encore => "encore"
  | .bestow => "bestow"
  | .partnerLabel => "partner"
  | .partnerWith => "partner with"
  | .foretell => "foretell"
  | .companion => "companion"
  | .cumulativeUpkeep => "cumulative upkeep"
  | .outlast => "outlast"
  | .warp => "warp"
  | .ninjutsu => "ninjutsu"
  | .commanderNinjutsu => "commander ninjutsu"
  | .blitz => "blitz"
  | .dash => "dash"
  | .spectacle => "spectacle"
  | .reinforce => "reinforce"
  | .transfigure => "transfigure"
  | .transmute => "transmute"
  | .harmonize => "harmonize"
  | .eternalize => "eternalize"
  | .embalm => "embalm"
  | .madness => "madness"
  | .emerge => "emerge"
  | .offering => "offering"
  | .disturb => "disturb"
  | .splice => "splice"
  | .freerunning => "freerunning"
  | .surge => "surge"
  | .prowl => "prowl"
  | .levelUp => "level up"
  | .scavenge => "scavenge"
  | .offspring => "offspring"
  | .reconfigure => "reconfigure"
  | .prototype => "prototype"
  | .plot => "plot"
  | .cleave => "cleave"
  | .recover => "recover"
  | .fortify => "fortify"
  | .auraSwap => "aura swap"
  | .mutate => "mutate"
  | .craft => "craft"
  | .moreThanMeetsTheEye => "more than meets the eye"
  | .counted k => k.oracleName
  | .playtest p => p.oracleName

/-- Parse a case-insensitive Oracle keyword name into its `ParamKeywordTag`. -/
def ofOracle? (raw : String) : Option ParamKeywordTag :=
  let low := raw.trimAscii.copy.map Char.toLower
  match low with
  | "hexproof" => some .hexproof
  | "ward" => some .ward
  | "toxic" => some .toxic
  | "protection" => some .protection
  | "landwalk" => some (.landwalk none)
  | "affinity" => some .affinity
  | "equip" => some .equip
  | "cycling" => some .cycling
  | "kicker" => some .kicker
  | "gift" => some .gift
  | "flashback" => some .flashback
  | "morph" => some .morph
  | "megamorph" => some .megamorph
  | "disguise" => some .disguise
  | "impending" => some .impending
  | "sneak" => some .sneak
  | "crew" => some .crew
  | "teamwork" => some .teamwork
  | "beam me up" => some .beamMeUp
  | "squad" => some .squad
  | "multikicker" => some .multikicker
  | "suspend" => some .suspend
  | "replicate" => some .replicate
  | "living weapon" => some .livingWeapon
  | "assist" => some .assist
  | "demonstrate" => some .demonstrate
  | "start your engines!" | "start your engines" => some .startYourEngines
  | "evoke" => some .evoke
  | "escape" => some .escape
  | "champion" => some .champion
  | "overload" => some .overload
  | "web-slinging" | "enweb" => some .webSlinging
  | "mayhem" => some .mayhem
  | "unearth" => some .unearth
  | "miracle" => some .miracle
  | "escalate" => some .escalate
  | "entwine" => some .entwine
  | "buyback" => some .buyback
  | "echo" => some .echo
  | "encore" => some .encore
  | "bestow" => some .bestow
  | "partner with" => some .partnerWith
  | "foretell" => some .foretell
  | "companion" => some .companion
  | "cumulative upkeep" => some .cumulativeUpkeep
  | "outlast" => some .outlast
  | "warp" => some .warp
  | "ninjutsu" => some .ninjutsu
  | "commander ninjutsu" => some .commanderNinjutsu
  | "blitz" => some .blitz
  | "dash" => some .dash
  | "spectacle" => some .spectacle
  | "reinforce" => some .reinforce
  | "transfigure" => some .transfigure
  | "transmute" => some .transmute
  | "harmonize" => some .harmonize
  | "eternalize" => some .eternalize
  | "embalm" => some .embalm
  | "madness" => some .madness
  | "emerge" => some .emerge
  | "offering" => some .offering
  | "disturb" => some .disturb
  | "splice" => some .splice
  | "freerunning" => some .freerunning
  | "surge" => some .surge
  | "prowl" => some .prowl
  | "level up" => some .levelUp
  | "scavenge" => some .scavenge
  | "offspring" => some .offspring
  | "reconfigure" => some .reconfigure
  | "prototype" => some .prototype
  | "plot" => some .plot
  | "cleave" => some .cleave
  | "recover" => some .recover
  | "fortify" => some .fortify
  | "aura swap" => some .auraSwap
  | "mutate" => some .mutate
  | "craft" => some .craft
  | "more than meets the eye" => some .moreThanMeetsTheEye
  | _ =>
    match CountedKeyword.ofOracle? low with
    | some ck => some (.counted ck)
    | none =>
      match PlaytestParamKeywordTag.ofOracle? low with
      | some pt => some (.playtest pt)
      | none =>
        if low.endsWith "walk" && low.length > 4 then
          let stem := (low.dropEnd 4).copy
          match CardSubtype.ofOracle? stem with
          | some sub => if sub.kind == .land then some (.landwalk (some sub)) else none
          | none => none
        else none

end ParamKeywordTag

/-- Keyword identity tested by `ObjectPred.hasKeyword` (CR 702), wrapping
`SimpleKeyword` and `ParamKeywordTag` without duplicating keyword constructors. -/
inductive KeywordTag where
  | simple (k : SimpleKeyword)
  | param (k : ParamKeywordTag)
deriving DecidableEq, Inhabited, BEq, HasTextChange

namespace KeywordTag

def oracleName : KeywordTag → String
  | .simple k => k.oracleName
  | .param k => k.oracleName

/-- Parse an Oracle keyword name into its `KeywordTag` (case-insensitive). -/
def ofOracle? (raw : String) : Option KeywordTag :=
  match SimpleKeyword.ofName? raw with
  | some k => some (.simple k)
  | none => (ParamKeywordTag.ofOracle? raw).map .param

end KeywordTag

/-- Bound single-object reference for `ObjectPred.sameAs` / `ObjectPred.otherThan`. -/
inductive ObjectRef where
  | this
  | target (slot : Nat := 0)
  | attachedHost
  | triggerSubject
  | stepVar (v : VarId)
  /-- Permanent chosen and linked on the source object (CR 607.2d, e.g. Zenos yae Galvus). -/
  | chosenObject
  /-- Candidate object currently being evaluated by an enclosing predicate/expression (e.g. Coat of Arms). -/
  | candidate
deriving DecidableEq, Inhabited, BEq

/-- Shared characteristic queried by `ObjectPred.shares` (CR 105.2c / 201.2a / 205). -/
inductive SharedCharacteristic where
  | color
  | cardType
  | permanentType
  | creatureType
  | landType
  | subtype
  | name
deriving DecidableEq, Inhabited, BEq

/-- Direction for `ObjectExpr.extremum`. -/
inductive ExtremumDir where
  | max
  | min
deriving DecidableEq, Inhabited, BEq

/-- Predicate over mana spent to cast a spell (`CastContextPred.manaSpentMatches`, CR 106.6 / 400.7d). -/
inductive ManaSpentPred where
  | fromTreasure
  | fromSource
  | ofColor (color : Color)
  | amount (op : CmpOp) (n : Nat)
  | colorCount (op : CmpOp) (n : Nat)
  | withRider (rider : SpellRiderSpec)
  | byAnotherPlayer
  /-- Total mana spent to cast this spell includes at least the multiset `types` (e.g. `{W}{W}` = `#[.colored .white, .colored .white]`). -/
  | manaTypes (types : Array ManaType)
  /-- At least one mana from a snow source (`{S}`) was spent to cast this spell (CR 107.4h / Berg Strider). -/
  | fromSnow
deriving DecidableEq, Inhabited, BEq, HasTextChange

/-- Predicate over a spell's CR 400.7d cast history (`Condition.castPred`). -/
inductive CastContextPred where
  | wasKicked (obj : ObjectRef := .this)
  /-- CR 702.33b: True when `obj` was kicked with its specific `cost` kicker (e.g. Wastescape Battlemage). -/
  | wasKickedWith (cost : ManaCost) (obj : ObjectRef := .this)
  | giftPromised (obj : ObjectRef := .this)
  | impendingPaid (obj : ObjectRef := .this)
  | teamworkPaid (obj : ObjectRef := .this)
  | sneakPaid (obj : ObjectRef := .this) (thisTurn : Bool := false)
  | beamMeUpPaid (obj : ObjectRef := .this)
  | evokePaid (obj : ObjectRef := .this)
  | escapePaid (obj : ObjectRef := .this)
  | castFrom (zone : ZoneKind) (obj : ObjectRef := .this) (yourZone : Bool := false)
  | castDuringYourMainPhase (obj : ObjectRef := .this)
  | manaSpentMatches (pred : ManaSpentPred) (obj : ObjectRef := .this)
  | hasXInManaCost (obj : ObjectRef := .this)
  | additionalCostPaid (obj : ObjectRef := .this)
  | beheld (subtype : CardSubtype) (obj : ObjectRef := .this)
  | castByYouFromOtherThanHand (obj : ObjectRef := .this)
  | wasForetold (obj : ObjectRef := .this)
  | mayhemPaid (obj : ObjectRef := .this)
  | webSlingingPaid (obj : ObjectRef := .this)
  | warpPaid (obj : ObjectRef := .this)
  | blitzPaid (obj : ObjectRef := .this)
  | dashPaid (obj : ObjectRef := .this)
  | harmonizePaid (obj : ObjectRef := .this)
  | freerunningPaid (obj : ObjectRef := .this)
  | surgePaid (obj : ObjectRef := .this)
  | prowlPaid (obj : ObjectRef := .this)
  | emergePaid (obj : ObjectRef := .this)
  | jumpStartPaid (obj : ObjectRef := .this)
  | offspringPaid (obj : ObjectRef := .this)
  /-- True when the spell's controller controlled a permanent with `subtype` as casting finished (CR 601.2i, e.g. Steer Clear). -/
  | controlledSubtypeWhenCast (subtype : CardSubtype) (obj : ObjectRef := .this)
  /-- MB2 Multicleave: true when square-bracketed segment `idx` was removed while casting `obj`. -/
  | cleaveBracketRemoved (idx : Nat) (obj : ObjectRef := .this)
  /-- CR 118.9 / 601.2b: True when `obj` was cast using its own printed non-keyword alternative cost
  (e.g. Baleful Mastery `{1}{B}`). Inherited by copies of that spell (CR 707.2). -/
  | selfAltCostPaid (obj : ObjectRef := .this)
  /-- CR 702.34a: True when `obj` is being cast / was cast using flashback (e.g. Visions of Glory). -/
  | flashbackPaid (obj : ObjectRef := .this)
  /-- CR 702.35a: True when `obj` is being cast / was cast for its madness cost (e.g. Avacyn's Judgment). -/
  | madnessPaid (obj : ObjectRef := .this)
  /-- CR 702.166b: True when `obj` was bargained (sacrificed an artifact, enchantment, or token as an additional cost). -/
  | wasBargained (obj : ObjectRef := .this)
deriving DecidableEq, Inhabited, BEq, HasTextChange

namespace CastContextPred

/-- Object reference inspected by `pred` (exhaustive across all variants). -/
def objRef : CastContextPred → ObjectRef
  | .wasKicked obj => obj
  | .wasKickedWith _ obj => obj
  | .giftPromised obj => obj
  | .impendingPaid obj => obj
  | .teamworkPaid obj => obj
  | .sneakPaid obj _ => obj
  | .beamMeUpPaid obj => obj
  | .evokePaid obj => obj
  | .escapePaid obj => obj
  | .castFrom _ obj _ => obj
  | .castDuringYourMainPhase obj => obj
  | .manaSpentMatches _ obj => obj
  | .hasXInManaCost obj => obj
  | .additionalCostPaid obj => obj
  | .beheld _ obj => obj
  | .castByYouFromOtherThanHand obj => obj
  | .wasForetold obj => obj
  | .mayhemPaid obj => obj
  | .webSlingingPaid obj => obj
  | .warpPaid obj => obj
  | .blitzPaid obj => obj
  | .dashPaid obj => obj
  | .harmonizePaid obj => obj
  | .freerunningPaid obj => obj
  | .surgePaid obj => obj
  | .prowlPaid obj => obj
  | .emergePaid obj => obj
  | .jumpStartPaid obj => obj
  | .offspringPaid obj => obj
  | .controlledSubtypeWhenCast _ obj => obj
  | .cleaveBracketRemoved _ obj => obj
  | .selfAltCostPaid obj => obj
  | .flashbackPaid obj => obj
  | .madnessPaid obj => obj
  | .wasBargained obj => obj

/-- Replace the `ObjectRef` carried by `pred` (exhaustive across all variants). -/
def mapObjRef (f : ObjectRef → ObjectRef) : CastContextPred → CastContextPred
  | .wasKicked obj => .wasKicked (f obj)
  | .wasKickedWith c obj => .wasKickedWith c (f obj)
  | .giftPromised obj => .giftPromised (f obj)
  | .impendingPaid obj => .impendingPaid (f obj)
  | .teamworkPaid obj => .teamworkPaid (f obj)
  | .sneakPaid obj tt => .sneakPaid (f obj) tt
  | .beamMeUpPaid obj => .beamMeUpPaid (f obj)
  | .evokePaid obj => .evokePaid (f obj)
  | .escapePaid obj => .escapePaid (f obj)
  | .castFrom z obj yourZ => .castFrom z (f obj) yourZ
  | .castDuringYourMainPhase obj => .castDuringYourMainPhase (f obj)
  | .manaSpentMatches mp obj => .manaSpentMatches mp (f obj)
  | .hasXInManaCost obj => .hasXInManaCost (f obj)
  | .additionalCostPaid obj => .additionalCostPaid (f obj)
  | .beheld sub obj => .beheld sub (f obj)
  | .castByYouFromOtherThanHand obj => .castByYouFromOtherThanHand (f obj)
  | .wasForetold obj => .wasForetold (f obj)
  | .mayhemPaid obj => .mayhemPaid (f obj)
  | .webSlingingPaid obj => .webSlingingPaid (f obj)
  | .warpPaid obj => .warpPaid (f obj)
  | .blitzPaid obj => .blitzPaid (f obj)
  | .dashPaid obj => .dashPaid (f obj)
  | .harmonizePaid obj => .harmonizePaid (f obj)
  | .freerunningPaid obj => .freerunningPaid (f obj)
  | .surgePaid obj => .surgePaid (f obj)
  | .prowlPaid obj => .prowlPaid (f obj)
  | .emergePaid obj => .emergePaid (f obj)
  | .jumpStartPaid obj => .jumpStartPaid (f obj)
  | .offspringPaid obj => .offspringPaid (f obj)
  | .controlledSubtypeWhenCast sub obj => .controlledSubtypeWhenCast sub (f obj)
  | .cleaveBracketRemoved idx obj => .cleaveBracketRemoved idx (f obj)
  | .selfAltCostPaid obj => .selfAltCostPaid (f obj)
  | .flashbackPaid obj => .flashbackPaid (f obj)
  | .madnessPaid obj => .madnessPaid (f obj)
  | .wasBargained obj => .wasBargained (f obj)

end CastContextPred

/-- Object category tested by `ObjectPred.isKind` (CR 108.2 / 110.4a / 111.6 / 112.1). -/
inductive ObjectCategory where
  /-- Represented by a card (not a token, stack ability, emblem, or non-card copy; CR 108.2 / 111.6). -/
  | card
  /-- A card with at least one permanent card type (CR 110.4a / 111.6). -/
  | permanentCard
  /-- A spell on the stack (card or copy of a card on the stack, never an ability; CR 112.1). -/
  | spell
  /-- A modal spell on the stack (CR 700.2). -/
  | modalSpell
  /-- A spell on the stack that has a single target (CR 115.1 / 115.7d, e.g. Imp's Mischief). -/
  | singleTargetSpell
  /-- A creature or creature card with no abilities (CR 113.1, e.g. Ruxa, Patient Professor). -/
  | noAbilities
  /-- A permanent with at least one mana ability (CR 605.1, e.g. Power Sink). -/
  | hasManaAbility
  /-- An object whose card types include the card type chosen on the source permanent (CR 614.12, e.g. Cloud Key). -/
  | ofChosenCardType
  /-- A card or spell whose mana cost contains `{X}` (CR 107.3, e.g. Paradox Surveyor). -/
  | hasXInManaCost
  /-- A card currently exiled with this ability's source (`o.exiledBy == some sourceId`, CR 607). -/
  | exiledWithSource
  /-- An object currently stored as the last chosen linked object on this ability's source
  (`src.status.linkedObjects.contains o.id`, CR 607, e.g. Koh, the Face Stealer). -/
  | lastChosenBySource
  /-- A legal choice for a source of damage under CR 120.7: a permanent, a spell on the stack,
  an object referred to by an object on the stack or a waiting prevention/replacement effect or
  delayed triggered ability, or a face-up object in the command zone. -/
  | damageSource
  /-- A card currently in exile that was exiled by the delayed triggered ability created by a warp
  ability (CR 702.185b, e.g. Close Encounter). -/
  | warpedInExile
  /-- CR 712.11: A transforming double-faced permanent with its back face up (excludes modal
  double-faced permanents and melded permanents; e.g. Gargantuan Slabhorn, Mutagen Connoisseur,
  Oculus Whelp, Corruption of Towashi). -/
  | transformed
  /-- An activated or triggered ability on the stack (not a spell; CR 113.1c / 405, e.g. Summary Dismissal). -/
  | stackAbility
  /-- A permanent with at least one activated ability that isn't a mana ability (CR 605.1, e.g. Tsabo's Web). -/
  | hasNonManaActivatedAbility
  /-- A creature with at least one activated ability other than the granted ability being checked (CR 602.1, e.g. Tazri, Stalwart Survivor). -/
  | hasAnotherActivatedAbility
  /-- A permanent with any ability other than CR 702 keyword abilities (MB2 TL;DR). -/
  | hasNonKeywordAbility
  /-- A creature with the activated ability `"Sacrifice this creature: Add {C}."` (MB2 Oddric). -/
  | hasSacrificeAddColorless
  /-- A Bat, Bird, Cat, Dragon, Faerie, Fox, Frog, Imp, Lizard, or Spider, or a creature with `"Familiar"` in its name (MB2 Chea). -/
  | familiar
  /-- CR 700.12a: An Assassin, Mercenary, Pirate, Rogue, or Warlock (immune to Layer 3 creature-type text-changing effects per CR 612.2). -/
  | outlaw
  /-- CR 708.2a / 201.2: An object with no name (such as a face-down creature; Pompous Gadabout). -/
  | nameless
  /-- A permanent with at least one activated ability with `{T}` in its cost (e.g. Magewright's Stone). -/
  | hasTapActivatedAbility
  /-- CR 712: A double-faced card or permanent (printed card has an `otherFace`). -/
  | doubleFaced
  /-- CR 702.62b: A card in exile that has suspend and one or more time counters on it. -/
  | suspended
  /-- CR 702.143a: A face-down card in exile that was foretold. -/
  | foretold
deriving DecidableEq, Inhabited, BEq

end Mtg.Engine
