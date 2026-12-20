import Mtg.Engine.Catalog
import Mtg.Engine.Game
import Mtg.Engine.Agent
import Mtg.Engine.Tests.Common

/-!
# Learn (CR 701.48)

End-to-end parser, canonical `ToOracle` round-trip, and runtime gameplay tests
covering **CR 701.48** (sole subrule **CR 701.48a**: *"‘Learn’ means ‘You may
discard a card. If you do, draw a card. If you didn’t discard a card, you may
reveal a Lesson card you own from outside the game and put it into your hand.’"*):

1. **Parser, AST (`PlayerOp.learn`, `StaticReplacementSpec.replaceLearnReturnSelf`),
   `HasTextChange`, CR 605.1a, Negative Parse Guards, & Canonical `ToOracle`
   Round-Trips**:
   - Official Gatherer Strixhaven Learn cards (both with and without reminder text):
     *Professor of Symbology*, *Eyetwitch*, *Cram Session*, *Pop Quiz*,
     *Overgrown Arch*, *Poet's Quill*, *Guiding Voice*, *Igneous Inspiration*,
     *Study Break*, *Divide by Zero*, *First Day of Class*, *Hunt for Specimens*,
     *Field Trip*, *Gnarled Professor*, *Sparring Regimen*, *Arcane Subtraction*,
     *Enthusiastic Study*, *Dream Strix*, and *Retriever Phoenix* (both modern
     `"this card"` and legacy self-name `"Retriever Phoenix"` / `"it"` forms)
   - Official Gatherer Lesson cards: *Environmental Sciences*,
     *Introduction to Annihilation*, and *Expanded Anatomy*
   - Synthetic grammatical forms: `"Learn."`, `"Learn twice."`, `"Learn three times."`,
     `"Learn 0 times."`, `"Learn X times."`, `"Learn X times, where X is the number of
     blue permanents you control."`, optional `"You may learn. If you do, you gain 2 life."`,
     subject-verb `"Each player learns."`, `"Each opponent learns twice."`,
     `"Target player learns 2 times."`, and chained `"Target player draws a card, then learns."`
   - CR 605.1a mana-ability classification: `{T}: Add {U}. Learn.` has
     `movesToOrFromLibrary = true` (not a mana ability), whereas `{T}: Add {U}. Learn 0 times.`
     has `movesToOrFromLibrary = false`
   - CR 612.2 / 613.1c `HasTextChange` functoriality on `PlayerOp.learn` and
     `StaticReplacementSpec.replaceLearnReturnSelf`
   - Negative parse guard for malformed `"Learn foo."`
2. **Core CR 701.48a Gameplay — All Three Outcomes, Persistence, & Validation Guards**:
   - Outcome A (Discard to draw): choosing a card in hand (via `.choosePermanents #[id]` or
     `.discard id` alias) discards it, draws 1 card, and skips the Lesson step completely
   - Outcome B (Decline discard → reveal Lesson from outside the game & put into hand):
     declining discard (via `.decline` or `.choosePermanents #[]`) opens an optional
     `.outside` choice listing ONLY owned Lesson cards, emits `PlayerEvent.revealed`
     (CR 701.20a), moves the chosen Lesson from `.outside` into `.hand`, and leaves the
     library untouched
   - Official 2021-04-16 Gatherer ruling on permanence: once brought in from outside the
     game, the Lesson remains in the game (castable from hand → goes to graveyard, never
     back to `.outside`) and cannot be chosen again by a second Learn
   - Outcome C (Official 2021-04-16 Gatherer ruling — do nothing): declining both discard
     and Lesson leaves hand, library, and sideboard unchanged
   - Empty hand + Lesson in sideboard skips the discard prompt and goes straight to Lesson
   - Empty hand + no Lessons resolves with zero prompts
   - Non-empty hand + no Lessons prompts for discard and resolves cleanly on decline
   - Validation rejections: wrong player, >1 card, non-Lesson sideboard card, opponent's card
3. **CR 205.3k / 712.6a / 108.2 / 108.2b / 111.6 / 707.10 Outside-the-Game Lesson Filtering**:
   - Non-Lesson Sorcery / Creature cards in sideboard excluded
   - Changeling creature card in sideboard excluded (CR 205.3k: Lesson is a spell subtype)
   - DFC whose front face is NOT a Lesson and back face IS a Lesson excluded (CR 712.6a),
     while a DFC whose front face IS a Lesson is eligible
   - Opponent's Lesson card in opponent's `.outside` excluded
   - Token object (CR 108.2b / 111.6) and copy object (CR 108.2 / 707.10) in `.outside` excluded
4. **CR 701.9c / 121.2 / 603.3 Discard & Draw Replacement Interactions**:
   - *Rest in Peace* (`exileInsteadOfGraveyard`): discarded card exiled instead still counts
     as discarded → draws 1 card and does NOT offer a Lesson
   - *Madness* (*Fiery Temper*): discarded Madness card exiled & queues Madness cast trigger
     (deferred until resolution completes per CR 603.3) → still draws 1 card and skips Lesson
   - *Library of Leng* (`discardToLibraryTop`, interactive `Pending.chooseReplacement` pause):
     choosing top-of-library still counts as discarded → draws the card just placed on top
     and skips Lesson
   - `cantDrawCards` (CR 101.2 / 121.2): discarding still skips Lesson even when the draw is blocked
   - Empty library draw (CR 121.4 / 704.5b): discarding attempts empty-library draw and skips Lesson
5. **CR 614.1a / 614.4 / 614.6 Graveyard Learn Replacements (*Retriever Phoenix* & All Official
   2021-04-16 Gatherer Rulings)**:
   - Casting *Retriever Phoenix* triggers `"When this creature enters, if you cast it, learn."`
   - Returning *Retriever Phoenix* from graveyard when you learn replaces the entire learn
     event (no discard/draw, no Lesson) and does NOT trigger `"if you cast it"`
   - Official 2021-04-16 Gatherer ruling: if *Retriever Phoenix* dies while its own ETB learn
     trigger is on the stack, it IS in your graveyard when that trigger resolves and MAY return
     itself via its replacement effect
   - *Retriever Phoenix* on battlefield, in hand, or in exile does NOT apply
   - Declining *Retriever Phoenix* proceeds normally to CR 701.48a Learn
   - Two *Retriever Phoenix*es in graveyard: choosing both is rejected; choosing one returns
     only that one and replaces the learn event (CR 614.5 / 614.6)
   - `"Learn twice."` with 2 *Retriever Phoenix*es returns both across the two learn events;
     with 1 *Retriever Phoenix* returns it on the first learn and learns normally on the second
   - *Containment Priest* (`exileIfNotCast`): choosing *Retriever Phoenix* attempts graveyard
     entry → exiled instead → learn event is still replaced (CR 614.6)
6. **Iconic Card Replays, Multi-Round, Multiplayer, CR 724.5b Control, `Agent.choose`, &
   `Game.replayEvents` Determinism**:
   - *Pop Quiz*, *Eyetwitch*, *Overgrown Arch*, *Guiding Voice* (including target fizzle
     skipping Learn), and `"Learn 0 times."` complete no-op
   - 3-player FFA APNAP `"Each player learns."` (CR 101.4) + CR 800.4a mid-prompt actor departure
   - Two-Headed Giant (CR 810.5): per-player hand & outside-the-game sideboard isolation
   - CR 724.5b player control (*Mindslaver*): controller decides discard/decline for controlled
     player, but cannot choose a Lesson card from outside the game
   - `Agent.choose`: handles Learn prompts cleanly (returns *Retriever Phoenix*, or declines
     discard to grab a sideboard Lesson)
   - `Game.replayEvents` exact determinism across discard+draw, Lesson reveal+hand, do-nothing,
     *Library of Leng* replacement pause, and *Retriever Phoenix* graveyard replacement
-/

namespace Mtg.Engine.Tests.Learn

open Mtg.Engine
open Mtg.Engine.Catalog
open Mtg.Engine.Tests

private def lnMain : Game :=
  emptyHand (emptyHand (skipTo started .precombatMain 40) ⟨0⟩) ⟨1⟩

private def lnEveryColor (g : Game) (p : PlayerId) (n : Nat) : Game :=
  [Color.white, .blue, .black, .red, .green].foldl (fun acc c => withMana acc p c n) g

private def lnRoundtripOk (c : CardDef) : Bool :=
  c.modellingError?.isNone &&
    match parseOracleCard c.renderFullOracle with
    | .ok c2 => c2 == c
    | .error _ => false

private def lnPassAll (g : Game) : Game := Id.run do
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

private def lnWithSideboard (g : Game) (p : PlayerId) (cards : Array CardDef) : Game :=
  g.change (.player p (.sideboard cards))

private def lnCastAndResolve (g : Game) (p : PlayerId) (name : String) : Game :=
  let cid := (handCardNamed g p name).id
  lnPassAll (mustApply (mustApply g p (.cast cid)) p .pay)

private def lnIsHandPrompt (g : Game) (p : PlayerId) : Bool :=
  match g.pending with
  | .resolutionChoice q (.chooseObjects spec) =>
    q == p && spec.liveZone? == some .hand && spec.action == .resumeInterp
  | _ => false

private def lnIsOutsidePrompt (g : Game) (p : PlayerId) : Bool :=
  match g.pending with
  | .resolutionChoice q (.chooseObjects spec) =>
    q == p && spec.liveZone? == some .outside && spec.action == .resumeInterp
  | _ => false

private def lnIsGraveyardReplPrompt (g : Game) (p : PlayerId) : Bool :=
  match g.pending with
  | .resolutionChoice q (.chooseObjects spec) =>
    q == p && spec.liveZone? == some .graveyard && spec.action == .resumeInterp
  | _ => false

private def lnPromptCandidates (g : Game) : Array ObjectId :=
  match g.pending with
  | .resolutionChoice _ (.chooseObjects spec) => spec.candidates
  | _ => #[]

private def lnFindCandByName? (g : Game) (name : String) : Option ObjectId :=
  (lnPromptCandidates g).find? fun id => (g.findObject? id).any (·.name == name)

private def lnHasRevealEventFor (g : Game) (p : PlayerId) (id : ObjectId)
    (lo : Nat := 0) : Bool :=
  (g.events.extract lo g.events.size).any fun e =>
    match e.change with
    | .rules (.player (.revealed q ids)) => q == p && ids.contains id
    | _ => false

/-! ### Official Gatherer Strixhaven Learn & Lesson Fixtures -/

private def lnProfSymbology : CardDef :=
  fromOracle [
    "Professor of Symbology", "{1}{W}", "Creature — Kor Cleric", "2/1",
    "When this creature enters, learn. (You may reveal a Lesson card you own from outside the game and put it into your hand, or discard a card to draw a card.)"
  ]

private def lnProfSymbologyNoRem : CardDef :=
  fromOracle [
    "Professor of Symbology", "{1}{W}", "Creature — Kor Cleric", "2/1",
    "When this creature enters, learn."
  ]

private def lnEyetwitch : CardDef :=
  fromOracle [
    "Eyetwitch", "{B}", "Creature — Eye Bat", "1/1",
    "Flying",
    "When this creature dies, learn. (You may reveal a Lesson card you own from outside the game and put it into your hand, or discard a card to draw a card.)"
  ]

private def lnCramSession : CardDef :=
  fromOracle [
    "Cram Session", "{1}{B/G}", "Sorcery",
    "You gain 4 life.",
    "Learn. (You may reveal a Lesson card you own from outside the game and put it into your hand, or discard a card to draw a card.)"
  ]

private def lnPopQuiz : CardDef :=
  fromOracle [
    "Pop Quiz", "{2}{U}", "Instant",
    "Draw a card.",
    "Learn. (You may reveal a Lesson card you own from outside the game and put it into your hand, or discard a card to draw a card.)"
  ]

private def lnOvergrownArch : CardDef :=
  fromOracle [
    "Overgrown Arch", "{1}{G}", "Creature — Plant Wall", "0/4",
    "Defender",
    "{T}: You gain 1 life.",
    "{2}, Sacrifice this creature: Learn. (You may reveal a Lesson card you own from outside the game and put it into your hand, or discard a card to draw a card.)"
  ]

private def lnPoetsQuill : CardDef :=
  fromOracle [
    "Poet's Quill", "{1}{B}", "Artifact — Equipment",
    "When this Equipment enters, learn. (You may reveal a Lesson card you own from outside the game and put it into your hand, or discard a card to draw a card.)",
    "Equipped creature gets +1/+1 and has lifelink.",
    "Equip {1}{B}"
  ]

private def lnGuidingVoice : CardDef :=
  fromOracle [
    "Guiding Voice", "{W}", "Sorcery",
    "Put a +1/+1 counter on target creature.",
    "Learn. (You may reveal a Lesson card you own from outside the game and put it into your hand, or discard a card to draw a card.)"
  ]

private def lnIgneousInspiration : CardDef :=
  fromOracle [
    "Igneous Inspiration", "{2}{R}", "Sorcery",
    "Igneous Inspiration deals 3 damage to any target.",
    "Learn. (You may reveal a Lesson card you own from outside the game and put it into your hand, or discard a card to draw a card.)"
  ]

private def lnStudyBreak : CardDef :=
  fromOracle [
    "Study Break", "{1}{W}", "Instant",
    "Tap up to two target creatures.",
    "Learn. (You may reveal a Lesson card you own from outside the game and put it into your hand, or discard a card to draw a card.)"
  ]

private def lnDivideByZero : CardDef :=
  fromOracle [
    "Divide by Zero", "{2}{U}", "Instant",
    "Return target spell or permanent with mana value 1 or greater to its owner's hand.",
    "Learn. (You may reveal a Lesson card you own from outside the game and put it into your hand, or discard a card to draw a card.)"
  ]

private def lnFirstDayOfClass : CardDef :=
  fromOracle [
    "First Day of Class", "{1}{R}", "Instant",
    "Whenever a creature you control enters this turn, put a +1/+1 counter on it and it gains haste until end of turn.",
    "Learn. (You may reveal a Lesson card you own from outside the game and put it into your hand, or discard a card to draw a card.)"
  ]

private def lnHuntForSpecimens : CardDef :=
  fromOracle [
    "Hunt for Specimens", "{1}{B}", "Sorcery",
    "Create a 1/1 black and green Pest creature token with \"When this token dies, you gain 1 life.\"",
    "Learn. (You may reveal a Lesson card you own from outside the game and put it into your hand, or discard a card to draw a card.)"
  ]

private def lnFieldTrip : CardDef :=
  fromOracle [
    "Field Trip", "{2}{G}", "Sorcery",
    "Search your library for a basic Forest card, put that card onto the battlefield tapped, then shuffle.",
    "Learn. (You may reveal a Lesson card you own from outside the game and put it into your hand, or discard a card to draw a card.)"
  ]

private def lnGnarledProfessor : CardDef :=
  fromOracle [
    "Gnarled Professor", "{2}{G}{G}", "Creature — Treefolk Druid", "5/4",
    "Trample",
    "When this creature enters, learn. (You may reveal a Lesson card you own from outside the game and put it into your hand, or discard a card to draw a card.)"
  ]

private def lnSparringRegimen : CardDef :=
  fromOracle [
    "Sparring Regimen", "{2}{W}", "Enchantment",
    "When this enchantment enters, learn. (You may reveal a Lesson card you own from outside the game and put it into your hand, or discard a card to draw a card.)",
    "Whenever you attack, put a +1/+1 counter on target attacking creature and untap it."
  ]

private def lnArcaneSubtraction : CardDef :=
  fromOracle [
    "Arcane Subtraction", "{1}{U}", "Instant",
    "Target creature gets -4/-0 until end of turn.",
    "Learn. (You may reveal a Lesson card you own from outside the game and put it into your hand, or discard a card to draw a card.)"
  ]

private def lnEnthusiasticStudy : CardDef :=
  fromOracle [
    "Enthusiastic Study", "{2}{R}", "Instant",
    "Target creature gets +3/+1 and gains trample until end of turn.",
    "Learn. (You may reveal a Lesson card you own from outside the game and put it into your hand, or discard a card to draw a card.)"
  ]

private def lnDreamStrix : CardDef :=
  fromOracle [
    "Dream Strix", "{2}{U}", "Creature — Bird Illusion", "3/2",
    "Flying",
    "When this creature becomes the target of a spell, sacrifice it.",
    "When this creature dies, learn. (You may reveal a Lesson card you own from outside the game and put it into your hand, or discard a card to draw a card.)"
  ]

private def lnRetrieverPhoenix : CardDef :=
  fromOracle [
    "Retriever Phoenix", "{3}{R}", "Creature — Phoenix", "2/2",
    "Flying, haste",
    "When this creature enters, if you cast it, learn. (You may reveal a Lesson card you own from outside the game and put it into your hand, or discard a card to draw a card.)",
    "As long as this card is in your graveyard, if you would learn, you may instead return this card to the battlefield."
  ]

private def lnRetrieverPhoenixLegacy : CardDef :=
  fromOracle [
    "Retriever Phoenix", "{3}{R}", "Creature — Phoenix", "2/2",
    "Flying, haste",
    "When Retriever Phoenix enters, if you cast it, learn.",
    "As long as Retriever Phoenix is in your graveyard, if you would learn, you may instead return it to the battlefield."
  ]

private def lnEnvSciences : CardDef :=
  fromOracle [
    "Environmental Sciences", "{2}", "Sorcery — Lesson",
    "Search your library for a basic land card, reveal it, put it into your hand, then shuffle. You gain 2 life."
  ]

private def lnIntroAnnihilation : CardDef :=
  fromOracle [
    "Introduction to Annihilation", "{5}", "Sorcery — Lesson",
    "Exile target nonland permanent. Its controller draws a card."
  ]

private def lnExpandedAnatomy : CardDef :=
  fromOracle [
    "Expanded Anatomy", "{3}", "Sorcery — Lesson",
    "Put two +1/+1 counters on target creature. It gains vigilance until end of turn."
  ]

/-! ### Synthetic & Supporting Fixtures -/

private def lnSimpleLearn : CardDef :=
  fromOracle ["Simple Learn", "{U}", "Sorcery", "Learn."]

private def lnLearnTwice : CardDef :=
  fromOracle ["Learn Twice Spell", "{1}{U}", "Sorcery", "Learn twice."]

private def lnLearnThree : CardDef :=
  fromOracle ["Learn Three Spell", "{2}{U}", "Sorcery", "Learn three times."]

private def lnYouLearnThree : CardDef :=
  fromOracle ["You Learn Three Spell", "{2}{U}", "Sorcery", "You learn three times."]

private def lnLearnZero : CardDef :=
  fromOracle ["Learn Zero Spell", "{U}", "Sorcery", "Learn 0 times."]

private def lnLearnX : CardDef :=
  fromOracle ["Learn X Spell", "{X}{U}", "Sorcery", "Learn X times."]

private def lnLearnDynBlue : CardDef :=
  fromOracle [
    "Learn Dynamic Blue", "{2}{U}", "Sorcery",
    "Learn X times, where X is the number of blue permanents you control."
  ]

private def lnMayLearn : CardDef :=
  fromOracle [
    "Optional Learn Spell", "{1}{U}", "Sorcery",
    "You may learn. If you do, you gain 2 life."
  ]

private def lnEachPlayer : CardDef :=
  fromOracle ["Each Player Learns Spell", "{2}{U}", "Sorcery", "Each player learns."]

private def lnEachOppTwice : CardDef :=
  fromOracle ["Each Opponent Learns Twice", "{2}{U}", "Sorcery", "Each opponent learns twice."]

private def lnTargetPlayerTwo : CardDef :=
  fromOracle ["Target Player Learns Two", "{1}{U}", "Sorcery", "Target player learns 2 times."]

private def lnChainedDrawThenLearn : CardDef :=
  fromOracle ["Draw Then Learn", "{2}{U}", "Sorcery", "Target player draws a card, then learns."]

private def lnNotManaAbility : CardDef :=
  fromOracle [
    "Learn Mana Rock", "{2}", "Artifact",
    "{T}: Add {U}. Learn."
  ]

private def lnZeroLearnManaAbility : CardDef :=
  fromOracle [
    "Zero Learn Mana Rock", "{2}", "Artifact",
    "{T}: Add {U}. Learn 0 times."
  ]

private def lnChangelingCard : CardDef :=
  fromOracle [
    "Sideboard Changeling", "{1}{U}", "Creature — Shapeshifter", "2/2",
    "Changeling"
  ]

private def lnPlainBear : CardDef :=
  fromOracle ["Sideboard Bear", "{1}{G}", "Creature — Bear", "2/2"]

private def lnPlainSorcery : CardDef :=
  fromOracle ["Sideboard Nonlesson", "{1}{U}", "Sorcery", "Draw a card."]

private def lnDfcBackLessonOnly : CardDef :=
  { lnPlainBear with
    name := "Front Nonlesson DFC"
    otherFace := some { lnEnvSciences with name := "Back Lesson Face" } }

private def lnDfcFrontLesson : CardDef :=
  { lnEnvSciences with
    name := "Front Lesson DFC"
    otherFace := some { lnPlainBear with name := "Back Creature Face" } }

private def lnRestInPeace : CardDef :=
  fromOracle [
    "Rest in Peace", "{1}{W}", "Enchantment",
    "When this enchantment enters, exile all graveyards.",
    "If a card or token would be put into a graveyard from anywhere, exile it instead."
  ]

private def lnFieryTemper : CardDef :=
  fromOracle [
    "Fiery Temper", "{1}{R}{R}", "Instant",
    "Fiery Temper deals 3 damage to any target.",
    "Madness {R}"
  ]

private def lnLibraryOfLeng : CardDef :=
  fromOracle [
    "Library of Leng", "{1}", "Artifact",
    "You have no maximum hand size.",
    "If an effect causes you to discard a card, discard it, but you may put it on top of your library instead of into your graveyard."
  ]

private def lnCantDraw : CardDef :=
  fromOracle [
    "Draw Lock", "{2}{W}", "Enchantment",
    "Players can't draw cards."
  ]

private def lnContainmentPriest : CardDef :=
  fromOracle [
    "Containment Priest", "{1}{W}", "Creature — Human Cleric", "2/2",
    "Flash",
    "If a nontoken creature would enter and it wasn't cast, exile it instead."
  ]

private def lnShock : CardDef :=
  fromOracle ["Shock", "{R}", "Instant", "Shock deals 2 damage to any target."]

/-! ### Section 1: Parser, AST, `HasTextChange`, CR 605.1a, Negative Guards, & Round-Trips -/

#guard
  let officialCards : Array CardDef := #[
    lnProfSymbology, lnProfSymbologyNoRem, lnEyetwitch, lnCramSession, lnPopQuiz,
    lnOvergrownArch, lnPoetsQuill, lnGuidingVoice, lnIgneousInspiration, lnStudyBreak,
    lnDivideByZero, lnFirstDayOfClass, lnHuntForSpecimens, lnFieldTrip, lnGnarledProfessor,
    lnSparringRegimen, lnArcaneSubtraction, lnEnthusiasticStudy, lnDreamStrix,
    lnRetrieverPhoenix, lnRetrieverPhoenixLegacy,
    lnEnvSciences, lnIntroAnnihilation, lnExpandedAnatomy
  ]
  let synthCards : Array CardDef := #[
    lnSimpleLearn, lnLearnTwice, lnLearnThree, lnYouLearnThree, lnLearnZero, lnLearnX, lnLearnDynBlue,
    lnMayLearn, lnEachPlayer, lnEachOppTwice, lnTargetPlayerTwo, lnChainedDrawThenLearn,
    lnNotManaAbility, lnZeroLearnManaAbility
  ]
  let allRtOk := (officialCards ++ synthCards).all lnRoundtripOk
  let remMatchesNoRem := lnProfSymbology == lnProfSymbologyNoRem
  let phoenixModernMatchesLegacy := lnRetrieverPhoenix == lnRetrieverPhoenixLegacy
  -- Exact AST checks
  let astChecks :=
    (lnSimpleLearn.spellAbility.any fun sa => sa.effect.body == .player (.learn .you (.const 1))) &&
    (lnLearnTwice.spellAbility.any fun sa => sa.effect.body == .player (.learn .you (.const 2))) &&
    (lnLearnThree.spellAbility.any fun sa => sa.effect.body == .player (.learn .you (.const 3))) &&
    (lnYouLearnThree.spellAbility.any fun sa => sa.effect.body == .player (.learn .you (.const 3))) &&
    (lnLearnZero.spellAbility.any fun sa => sa.effect.body == .player (.learn .you (.const 0))) &&
    (lnLearnX.spellAbility.any fun sa => sa.effect.body == .player (.learn .you .chosenX)) &&
    (lnEachPlayer.spellAbility.any fun sa => sa.effect.body == .player (.learn .eachPlayer (.const 1))) &&
    (lnEachOppTwice.spellAbility.any fun sa => sa.effect.body == .player (.learn .opponents (.const 2))) &&
    (lnTargetPlayerTwo.spellAbility.any fun sa => sa.effect.body == .player (.learn (.target 0) (.const 2))) &&
    (lnRetrieverPhoenix.staticAbilities == #[
      .replacement (some (.exists (.inZones .yourGraveyard (.sameAs .this))))
        (.replaceLearnReturnSelf .you true)
    ])
  -- CR 605.1a: `{T}: Add {U}. Learn.` moves from a library (draw branch) -> NOT a mana ability!
  -- Whereas `{T}: Add {U}. Learn 0 times.` does not move from a library -> IS a mana ability.
  let manaCheck :=
    (lnNotManaAbility.activatedAbilities[0]?.any fun ab =>
      ab.effect.body.movesToOrFromLibrary && !ab.isManaAbility) &&
    (lnZeroLearnManaAbility.activatedAbilities[0]?.any fun ab =>
      !ab.effect.body.movesToOrFromLibrary && ab.isManaAbility)
  -- CR 612.2 / 613.1c: `HasTextChange` rewrites color words inside dynamic `Learn X times`
  let textChangeOk :=
    match lnLearnDynBlue.spellAbility with
    | some sa =>
      let tc : TextChange := .replaceColorWord .blue .red
      let rewritten := HasTextChange.applyTextChanges #[tc] sa.effect.body
      rewritten != sa.effect.body &&
        HasTextChange.applyTextChanges #[] sa.effect.body == sa.effect.body
    | none => false
  -- Negative parse guard: malformed `"Learn foo."` fails to parse cleanly
  let badParseOk :=
    match parseOracleCard "Bad Learn\n{U}\nSorcery\nLearn foo." with
    | .ok c => c.modellingError?.isSome
    | .error _ => true
  allRtOk && remMatchesNoRem && phoenixModernMatchesLegacy &&
    astChecks && manaCheck && textChangeOk && badParseOk

/-! ### Section 2: Core CR 701.48a Gameplay — Outcomes A/B/C, Persistence, & Validation -/

#guard
  let g0 := lnEveryColor lnMain ⟨0⟩ 10
  let g0 := lnWithSideboard g0 ⟨0⟩ #[lnEnvSciences, lnExpandedAnatomy, lnPlainBear, lnPlainSorcery]
  let g0 := addToHand g0 lnPlainBear ⟨0⟩
  let g0 := addToHand g0 lnCramSession ⟨0⟩
  let bearHandId := (handCardNamed g0 ⟨0⟩ "Sideboard Bear").id
  let libBefore := (g0.player ⟨0⟩).library.size
  let lifeBefore := (g0.player ⟨0⟩).life

  -- (a) Outcome A: Discard a card -> draw a card, skip Lesson completely
  let gPromptA := lnCastAndResolve g0 ⟨0⟩ "Cram Session"
  let promptAOk :=
    lnIsHandPrompt gPromptA ⟨0⟩ &&
    lnPromptCandidates gPromptA == #[bearHandId] &&
    (gPromptA.player ⟨0⟩).life == lifeBefore + 4
  -- Validation rejections on discard prompt:
  let rejectWrongPlayer := !(gPromptA.apply ⟨1⟩ .decline).isOk
  let rejectTooMany := !(gPromptA.apply ⟨0⟩ (.choosePermanents #[bearHandId, bearHandId])).isOk
  let rejectBadId := !(gPromptA.apply ⟨0⟩ (.choosePermanents #[⟨999999⟩])).isOk
  -- Choose via `.choosePermanents #[bearHandId]`
  let gDoneA := mustApply gPromptA ⟨0⟩ (.choosePermanents #[bearHandId])
  let outcomeAOk :=
    gDoneA.pending == .none &&
    (gDoneA.player ⟨0⟩).graveyard.any (fun id => (gDoneA.findObject? id).any (·.name == "Sideboard Bear")) &&
    (gDoneA.player ⟨0⟩).library.size == libBefore - 1 &&
    (gDoneA.player ⟨0⟩).hand.size == 1 &&
    -- Sideboard was not materialized / touched
    (gDoneA.player ⟨0⟩).sideboard.size == 4 &&
    (gDoneA.outsideCards ⟨0⟩).isEmpty
  -- Also test `.discard` CLI alias on the same prompt!
  let gDoneADiscardAlias := mustApply gPromptA ⟨0⟩ (.discard bearHandId)
  let discardAliasOk :=
    gDoneADiscardAlias.pending == .none &&
    (gDoneADiscardAlias.player ⟨0⟩).library.size == libBefore - 1 &&
    (gDoneADiscardAlias.player ⟨0⟩).hand.size == 1

  -- (b) Outcome B: Decline discard -> optional Lesson prompt (ONLY Lesson cards!) -> reveal & put into hand
  let evBeforeB := gPromptA.events.size
  let gLessonPrompt := mustApply gPromptA ⟨0⟩ .decline
  let envId? := lnFindCandByName? gLessonPrompt "Environmental Sciences"
  let expId? := lnFindCandByName? gLessonPrompt "Expanded Anatomy"
  let nonLessonInCands :=
    (lnFindCandByName? gLessonPrompt "Sideboard Bear").isSome ||
    (lnFindCandByName? gLessonPrompt "Sideboard Nonlesson").isSome
  let lessonPromptOk :=
    lnIsOutsidePrompt gLessonPrompt ⟨0⟩ &&
    (lnPromptCandidates gLessonPrompt).size == 2 &&
    envId?.isSome && expId?.isSome && !nonLessonInCands
  -- Non-Lesson sideboard object is rejected if submitted directly
  let nonLessonOutsideId? := (gLessonPrompt.outsideCards ⟨0⟩).find? (·.name == "Sideboard Bear") |>.map (·.id)
  let rejectNonLesson :=
    match nonLessonOutsideId? with
    | some badId => !(gLessonPrompt.apply ⟨0⟩ (.choosePermanents #[badId])).isOk
    | none => false
  -- Choosing >1 Lesson is rejected
  let rejectTwoLessons :=
    match envId?, expId? with
    | some a, some b => !(gLessonPrompt.apply ⟨0⟩ (.choosePermanents #[a, b])).isOk
    | _, _ => false
  let gDoneB := mustApply gLessonPrompt ⟨0⟩ (.choosePermanents #[envId?.get!])
  let outcomeBOk :=
    gDoneB.pending == .none &&
    lnHasRevealEventFor gDoneB ⟨0⟩ envId?.get! evBeforeB &&
    (gDoneB.player ⟨0⟩).hand.any (fun id => (gDoneB.findObject? id).any (·.name == "Environmental Sciences")) &&
    (gDoneB.player ⟨0⟩).hand.size == 2 &&
    (gDoneB.player ⟨0⟩).library.size == libBefore &&
    (gDoneB.outsideLessonCards ⟨0⟩).size == 1 &&
    !(gDoneB.outsideLessonCards ⟨0⟩).any (·.name == "Environmental Sciences")
  -- Official 2021-04-16 Gatherer ruling: Environmental Sciences stays in the game once brought in
  -- (cast it from hand -> goes to graveyard, NOT back to `.outside`), and a second Learn only offers Expanded Anatomy!
  let gAfterCastEnv := lnCastAndResolve gDoneB ⟨0⟩ "Environmental Sciences"
  -- Handle search prompt if Environmental Sciences opened library search
  let gAfterEnvDone :=
    match gAfterCastEnv.pending with
    | .resolutionChoice p (.chooseObjects _) => mustApply gAfterCastEnv p .decline
    | .resolutionChoice p (.chooseBool ..) => mustApply gAfterCastEnv p .decline
    | _ => gAfterCastEnv
  let gSecondLearn0 := addToHand gAfterEnvDone lnSimpleLearn ⟨0⟩
  let gSecondPrompt1 := lnCastAndResolve gSecondLearn0 ⟨0⟩ "Simple Learn"
  let gSecondPrompt2 := mustApply gSecondPrompt1 ⟨0⟩ .decline
  let permanenceOk :=
    (gAfterEnvDone.player ⟨0⟩).graveyard.any (fun id => (gAfterEnvDone.findObject? id).any (·.name == "Environmental Sciences")) &&
    !(gAfterEnvDone.outsideCards ⟨0⟩).any (·.name == "Environmental Sciences") &&
    lnIsOutsidePrompt gSecondPrompt2 ⟨0⟩ &&
    (lnPromptCandidates gSecondPrompt2).size == 1 &&
    (lnFindCandByName? gSecondPrompt2 "Expanded Anatomy").isSome &&
    (lnFindCandByName? gSecondPrompt2 "Environmental Sciences").isNone

  -- (c) Outcome C: Official 2021-04-16 Gatherer ruling — decline discard AND decline Lesson (do nothing)
  let gDoneC := mustApply gLessonPrompt ⟨0⟩ .decline
  let gDoneCEmptyVec := mustApply gLessonPrompt ⟨0⟩ (.choosePermanents #[])
  let outcomeCOk :=
    gDoneC.pending == .none &&
    (gDoneC.player ⟨0⟩).hand.size == 1 &&
    (gDoneC.player ⟨0⟩).library.size == libBefore &&
    (gDoneC.outsideLessonCards ⟨0⟩).size == 2 &&
    gDoneCEmptyVec.pending == .none &&
    (gDoneCEmptyVec.player ⟨0⟩).hand.size == 1 &&
    (gDoneCEmptyVec.outsideLessonCards ⟨0⟩).size == 2

  -- (d) Empty hand + Lesson in sideboard: skips discard prompt and opens Lesson prompt directly!
  let gEmptyHand0 := lnEveryColor lnMain ⟨0⟩ 6
  let gEmptyHand0 := lnWithSideboard gEmptyHand0 ⟨0⟩ #[lnEnvSciences]
  let gEmptyHand0 := addToHand gEmptyHand0 lnSimpleLearn ⟨0⟩
  let gEmptyPrompt := lnCastAndResolve gEmptyHand0 ⟨0⟩ "Simple Learn"
  let emptyHandWithLessonOk :=
    lnIsOutsidePrompt gEmptyPrompt ⟨0⟩ &&
    (lnPromptCandidates gEmptyPrompt).size == 1 &&
    (lnFindCandByName? gEmptyPrompt "Environmental Sciences").isSome

  -- (e) Empty hand + no Lessons in sideboard: resolves with zero prompts!
  let gNoBoth0 := lnEveryColor lnMain ⟨0⟩ 6
  let gNoBoth0 := lnWithSideboard gNoBoth0 ⟨0⟩ #[lnPlainBear]
  let gNoBoth0 := addToHand gNoBoth0 lnSimpleLearn ⟨0⟩
  let gNoBothDone := lnCastAndResolve gNoBoth0 ⟨0⟩ "Simple Learn"
  let emptyHandNoLessonOk :=
    gNoBothDone.pending == .none && (gNoBothDone.player ⟨0⟩).hand.isEmpty

  -- (f) Non-empty hand + no Lessons: prompts for discard, resolves cleanly on decline
  let gNoLesson0 := lnEveryColor lnMain ⟨0⟩ 6
  let gNoLesson0 := addToHand gNoLesson0 lnPlainBear ⟨0⟩
  let gNoLesson0 := addToHand gNoLesson0 lnSimpleLearn ⟨0⟩
  let gNoLessonPrompt := lnCastAndResolve gNoLesson0 ⟨0⟩ "Simple Learn"
  let gNoLessonDecline := mustApply gNoLessonPrompt ⟨0⟩ .decline
  let handNoLessonOk :=
    lnIsHandPrompt gNoLessonPrompt ⟨0⟩ &&
    gNoLessonDecline.pending == .none &&
    (gNoLessonDecline.player ⟨0⟩).hand.size == 1

  promptAOk && rejectWrongPlayer && rejectTooMany && rejectBadId &&
    outcomeAOk && discardAliasOk && lessonPromptOk && rejectNonLesson && rejectTwoLessons &&
    outcomeBOk && permanenceOk && outcomeCOk &&
    emptyHandWithLessonOk && emptyHandNoLessonOk && handNoLessonOk

/-! ### Section 3: CR 205.3k / 712.6a / 108.2 / 108.2b / 111.6 / 707.10 Lesson Filtering & Exclusions -/

#guard
  let g0 := lnEveryColor lnMain ⟨0⟩ 6
  -- Put Changeling (CR 205.3k), non-Lesson sorcery, DFC with back-only Lesson (CR 712.6a),
  -- DFC with front Lesson (eligible!), and regular Lesson into P0's sideboard;
  -- plus a Lesson in P1's sideboard and a token + copy Lesson directly in P0's `.outside`.
  let g0 := lnWithSideboard g0 ⟨0⟩ #[
    lnChangelingCard, lnPlainSorcery, lnDfcBackLessonOnly, lnDfcFrontLesson, lnEnvSciences
  ]
  let g0 := lnWithSideboard g0 ⟨1⟩ #[lnIntroAnnihilation]
  let g0 := g0.materializeSideboard ⟨1⟩
  let tokLesson : CardDef := { lnEnvSciences with name := "Token Lesson", isToken := true }
  let (g0, tokObj) := g0.allocObject tokLesson ⟨0⟩ (.outside ⟨0⟩)
  let (g0, copyObj) := g0.allocObject { lnEnvSciences with name := "Copy Lesson" } ⟨0⟩ (.outside ⟨0⟩)
  let g0 := { g0 with objects := g0.objects.map fun o => if o.id == copyObj.id then { o with isCopy := true } else o }
  let g0 := addToHand g0 lnSimpleLearn ⟨0⟩
  let gPrompt := lnCastAndResolve g0 ⟨0⟩ "Simple Learn"
  let cands := lnPromptCandidates gPrompt
  lnIsOutsidePrompt gPrompt ⟨0⟩ &&
    cands.size == 2 &&
    (lnFindCandByName? gPrompt "Environmental Sciences").isSome &&
    (lnFindCandByName? gPrompt "Front Lesson DFC").isSome &&
    (lnFindCandByName? gPrompt "Sideboard Changeling").isNone &&
    (lnFindCandByName? gPrompt "Sideboard Nonlesson").isNone &&
    (lnFindCandByName? gPrompt "Front Nonlesson DFC").isNone &&
    (lnFindCandByName? gPrompt "Introduction to Annihilation").isNone &&
    !cands.contains tokObj.id &&
    !cands.contains copyObj.id

/-! ### Section 4: CR 701.9c / 121.2 / 603.3 Discard & Draw Replacement Interactions -/

#guard
  -- (a) Rest in Peace (`exileInsteadOfGraveyard`): discarded card exiled instead STILL counts as
  --     discarded (CR 701.9c) -> draws 1 card and skips Lesson!
  let gRip0 := lnEveryColor lnMain ⟨0⟩ 6
  let gRip0 := addPermanent gRip0 lnRestInPeace ⟨1⟩ ⟨1⟩
  let gRip0 := lnWithSideboard gRip0 ⟨0⟩ #[lnEnvSciences]
  let gRip0 := addToHand gRip0 lnPlainBear ⟨0⟩
  let gRip0 := addToHand gRip0 lnSimpleLearn ⟨0⟩
  let ripBearId := (handCardNamed gRip0 ⟨0⟩ "Sideboard Bear").id
  let ripLibBefore := (gRip0.player ⟨0⟩).library.size
  let gRipPrompt := lnCastAndResolve gRip0 ⟨0⟩ "Simple Learn"
  let gRipDone := mustApply gRipPrompt ⟨0⟩ (.choosePermanents #[ripBearId])
  let ripOk :=
    gRipDone.pending == .none &&
    (gRipDone.zoneObjects .exile).any (·.name == "Sideboard Bear") &&
    (gRipDone.player ⟨0⟩).library.size == ripLibBefore - 1 &&
    (gRipDone.player ⟨0⟩).hand.size == 1 &&
    (gRipDone.outsideCards ⟨0⟩).isEmpty

  -- (b) Madness (Fiery Temper): discarded card exiled via Madness -> STILL draws 1 card, skips
  --     Lesson, and Madness trigger goes on stack after Simple Learn finishes (CR 603.3)!
  let gMad0 := lnEveryColor lnMain ⟨0⟩ 6
  let gMad0 := lnWithSideboard gMad0 ⟨0⟩ #[lnEnvSciences]
  let gMad0 := addToHand gMad0 lnFieryTemper ⟨0⟩
  let gMad0 := addToHand gMad0 lnSimpleLearn ⟨0⟩
  let temperId := (handCardNamed gMad0 ⟨0⟩ "Fiery Temper").id
  let madLibBefore := (gMad0.player ⟨0⟩).library.size
  let gMadPrompt := lnCastAndResolve gMad0 ⟨0⟩ "Simple Learn"
  let gMadAfter := mustApply gMadPrompt ⟨0⟩ (.choosePermanents #[temperId])
  let madOk :=
    (gMadAfter.zoneObjects .exile).any (·.name == "Fiery Temper") &&
    (gMadAfter.player ⟨0⟩).library.size == madLibBefore - 1 &&
    (gMadAfter.player ⟨0⟩).hand.size == 1 &&
    (gMadAfter.outsideCards ⟨0⟩).isEmpty &&
    !gMadAfter.stack.isEmpty

  -- (c) Library of Leng (interactive `Pending.chooseReplacement` pause during Learn!):
  --     putting discarded card on top of library STILL counts as discarded -> draws that exact
  --     card back into hand and skips Lesson!
  let gLeng0 := lnEveryColor lnMain ⟨0⟩ 6
  let gLeng0 := addPermanent gLeng0 lnLibraryOfLeng ⟨0⟩ ⟨0⟩
  let gLeng0 := lnWithSideboard gLeng0 ⟨0⟩ #[lnEnvSciences]
  let gLeng0 := addToHand gLeng0 lnPlainBear ⟨0⟩
  let gLeng0 := addToHand gLeng0 lnSimpleLearn ⟨0⟩
  let lengBearId := (handCardNamed gLeng0 ⟨0⟩ "Sideboard Bear").id
  let lengLibBefore := (gLeng0.player ⟨0⟩).library.size
  let gLengPrompt := lnCastAndResolve gLeng0 ⟨0⟩ "Simple Learn"
  let gLengRepl := mustApply gLengPrompt ⟨0⟩ (.choosePermanents #[lengBearId])
  let lengPausedOk :=
    match gLengRepl.pending with
    | .chooseReplacement p choices => p == ⟨0⟩ && choices.size ≥ 1
    | _ => false
  let gLengDone : Game :=
    match gLengRepl.pending with
    | .chooseReplacement p choices =>
      -- Pick the Library of Leng replacement (put on top of library)
      match choices.find? (fun (c : ReplacementId) => c.kind == .discardToLibraryTop) with
      | some rid => mustApply gLengRepl p (.chooseReplacement rid)
      | none => gLengRepl
    | _ => gLengRepl
  let lengOk :=
    lengPausedOk &&
    gLengDone.pending == .none &&
    -- Sideboard Bear was discarded to top of library, then immediately drawn back!
    (gLengDone.player ⟨0⟩).hand.any (fun id => (gLengDone.findObject? id).any (·.name == "Sideboard Bear")) &&
    (gLengDone.player ⟨0⟩).library.size == lengLibBefore &&
    (gLengDone.outsideCards ⟨0⟩).isEmpty

  -- (d) `cantDrawCards` (CR 101.2 / 121.2): player discards a card -> draw is prevented,
  --     and player STILL does NOT get a Lesson!
  let gLock0 := lnEveryColor lnMain ⟨0⟩ 6
  let gLock0 := addPermanent gLock0 lnCantDraw ⟨1⟩ ⟨1⟩
  let gLock0 := lnWithSideboard gLock0 ⟨0⟩ #[lnEnvSciences]
  let gLock0 := addToHand gLock0 lnPlainBear ⟨0⟩
  let gLock0 := addToHand gLock0 lnSimpleLearn ⟨0⟩
  let lockBearId := (handCardNamed gLock0 ⟨0⟩ "Sideboard Bear").id
  let lockLibBefore := (gLock0.player ⟨0⟩).library.size
  let gLockPrompt := lnCastAndResolve gLock0 ⟨0⟩ "Simple Learn"
  let gLockDone := mustApply gLockPrompt ⟨0⟩ (.choosePermanents #[lockBearId])
  let drawLockOk :=
    gLockDone.pending == .none &&
    (gLockDone.player ⟨0⟩).hand.isEmpty &&
    (gLockDone.player ⟨0⟩).library.size == lockLibBefore &&
    (gLockDone.outsideCards ⟨0⟩).isEmpty

  -- (e) Empty library draw (CR 121.4 / 704.5b): player discards with 0 cards in library ->
  --     attempts empty-library draw (loses on SBA) and never gets a Lesson!
  let gEmptyLib0 := lnEveryColor lnMain ⟨0⟩ 6
  let gEmptyLib0 := emptyLibrary gEmptyLib0 ⟨0⟩
  let gEmptyLib0 := lnWithSideboard gEmptyLib0 ⟨0⟩ #[lnEnvSciences]
  let gEmptyLib0 := addToHand gEmptyLib0 lnPlainBear ⟨0⟩
  let gEmptyLib0 := addToHand gEmptyLib0 lnSimpleLearn ⟨0⟩
  let emptyLibBearId := (handCardNamed gEmptyLib0 ⟨0⟩ "Sideboard Bear").id
  let gEmptyLibPrompt := lnCastAndResolve gEmptyLib0 ⟨0⟩ "Simple Learn"
  let gEmptyLibDone := mustApply gEmptyLibPrompt ⟨0⟩ (.choosePermanents #[emptyLibBearId])
  let emptyLibOk :=
    gEmptyLibDone.drewFromEmpty ⟨0⟩ &&
    gEmptyLibDone.over &&
    (gEmptyLibDone.outsideCards ⟨0⟩).isEmpty

  ripOk && madOk && lengOk && drawLockOk && emptyLibOk

/-! ### Section 5: CR 614.1a / 614.4 / 614.6 Graveyard Learn Replacements (*Retriever Phoenix*) -/

#guard
  -- (a) Official 2021-04-16 Ruling #1: Retriever Phoenix in graveyard replaces Learn, returns to
  --     battlefield, skips discard & Lesson, and does NOT trigger its own `"if you cast it"` ETB!
  let gPh0 := lnEveryColor lnMain ⟨0⟩ 10
  let gPh0 := lnWithSideboard gPh0 ⟨0⟩ #[lnEnvSciences]
  let gPh0 := addToGraveyard gPh0 lnRetrieverPhoenix ⟨0⟩
  let gPh0 := addToHand gPh0 lnPlainBear ⟨0⟩
  let gPh0 := addToHand gPh0 lnCramSession ⟨0⟩
  let phGyId := (namedGraveyardCard gPh0 ⟨0⟩ "Retriever Phoenix").id
  let gPhPrompt := lnCastAndResolve gPh0 ⟨0⟩ "Cram Session"
  let phPromptOk :=
    lnIsGraveyardReplPrompt gPhPrompt ⟨0⟩ &&
    lnPromptCandidates gPhPrompt == #[phGyId]
  let gPhRet := lnPassAll (mustApply gPhPrompt ⟨0⟩ (.choosePermanents #[phGyId]))
  let phReturnOk :=
    gPhRet.pending == .none &&
    gPhRet.stack.isEmpty &&
    onBattlefield gPhRet "Retriever Phoenix" &&
    !(gPhRet.player ⟨0⟩).graveyard.contains phGyId &&
    -- Bear stayed in hand (no discard), sideboard untouched (no Lesson), no ETB trigger!
    (gPhRet.player ⟨0⟩).hand.size == 1 &&
    (gPhRet.outsideCards ⟨0⟩).isEmpty

  -- (b) Declining Retriever Phoenix proceeds normally to CR 701.48a Learn!
  let gPhDecl := mustApply gPhPrompt ⟨0⟩ .decline
  let gPhDecl2 := mustApply gPhDecl ⟨0⟩ .decline
  let phEnvId := (lnFindCandByName? gPhDecl2 "Environmental Sciences").get!
  let gPhDeclDone := mustApply gPhDecl2 ⟨0⟩ (.choosePermanents #[phEnvId])
  let phDeclineOk :=
    lnIsHandPrompt gPhDecl ⟨0⟩ &&
    lnIsOutsidePrompt gPhDecl2 ⟨0⟩ &&
    gPhDeclDone.pending == .none &&
    !onBattlefield gPhDeclDone "Retriever Phoenix" &&
    (gPhDeclDone.player ⟨0⟩).hand.any (fun id => (gPhDeclDone.findObject? id).any (·.name == "Environmental Sciences"))

  -- (c) Official 2021-04-16 Ruling #2: Cast Retriever Phoenix -> ETB `"if you cast it"` learn
  --     trigger goes on stack -> Shock kills Retriever Phoenix while trigger is on stack ->
  --     when its own ETB trigger resolves, Retriever Phoenix IS in graveyard and MAY return itself!
  let gSelf0 := lnEveryColor lnMain ⟨0⟩ 10
  let gSelf0 := lnEveryColor gSelf0 ⟨1⟩ 6
  let gSelf0 := addToHand gSelf0 lnRetrieverPhoenix ⟨0⟩
  let gSelf0 := addToHand gSelf0 lnShock ⟨1⟩
  let phHandId := (handCardNamed gSelf0 ⟨0⟩ "Retriever Phoenix").id
  let gSelfCast := mustApply (mustApply gSelf0 ⟨0⟩ (.cast phHandId)) ⟨0⟩ .pay
  -- Pass priority once each so Retriever Phoenix resolves & puts its ETB trigger on stack
  let gSelfOnBf := mustApply (mustApply gSelfCast ⟨0⟩ .pass) ⟨1⟩ .pass
  let phBfId := (namedPermanent gSelfOnBf "Retriever Phoenix").id
  -- P0 passes priority with ETB trigger on stack; P1 casts Shock targeting Retriever Phoenix!
  let gSelfP1Prio := mustApply gSelfOnBf ⟨0⟩ .pass
  let shockId := (handCardNamed gSelfP1Prio ⟨1⟩ "Shock").id
  let gShockCast := mustApply (proposeTargeted gSelfP1Prio ⟨1⟩ shockId (.permanent phBfId)) ⟨1⟩ .pay
  -- Resolve Shock (kills Phoenix -> graveyard), then resolve Phoenix's ETB learn trigger!
  let gSelfTrigPrompt := lnPassAll gShockCast
  let phNewGyId := (namedGraveyardCard gSelfTrigPrompt ⟨0⟩ "Retriever Phoenix").id
  let gSelfReturned := lnPassAll (mustApply gSelfTrigPrompt ⟨0⟩ (.choosePermanents #[phNewGyId]))
  let selfOwnTriggerOk :=
    !gSelfOnBf.stack.isEmpty &&
    lnIsGraveyardReplPrompt gSelfTrigPrompt ⟨0⟩ &&
    lnPromptCandidates gSelfTrigPrompt == #[phNewGyId] &&
    gSelfReturned.pending == .none &&
    onBattlefield gSelfReturned "Retriever Phoenix"

  -- (d) Two Retriever Phoenixes in graveyard: choosing both rejected; choosing one replaces
  --     the entire learn event (second stays in graveyard per CR 614.5 / 614.6)!
  let gTwo0 := lnEveryColor lnMain ⟨0⟩ 10
  let gTwo0 := addToGraveyard gTwo0 lnRetrieverPhoenix ⟨0⟩
  let gTwo0 := addToGraveyard gTwo0 lnRetrieverPhoenix ⟨0⟩
  let gTwo0 := addToHand gTwo0 lnSimpleLearn ⟨0⟩
  let gTwoPrompt := lnCastAndResolve gTwo0 ⟨0⟩ "Simple Learn"
  let twoCands := lnPromptCandidates gTwoPrompt
  let twoRejectBoth :=
    twoCands.size == 2 &&
    !(gTwoPrompt.apply ⟨0⟩ (.choosePermanents twoCands)).isOk
  let gTwoOne := lnPassAll (mustApply gTwoPrompt ⟨0⟩ (.choosePermanents #[twoCands[0]!]))
  let twoPhoenixSingleLearnOk :=
    twoRejectBoth &&
    gTwoOne.pending == .none &&
    (gTwoOne.permanentsOf ⟨0⟩).size == 1 &&
    ((gTwoOne.player ⟨0⟩).graveyard.filter (fun id => (gTwoOne.findObject? id).any (·.name == "Retriever Phoenix"))).size == 1

  -- (e) `"Learn twice."` with 2 Retriever Phoenixes returns BOTH across the two learn events;
  --     `"Learn twice."` with 1 Retriever Phoenix returns it on learn #1, then learns normally on learn #2!
  let gTwice20 := lnEveryColor lnMain ⟨0⟩ 10
  let gTwice20 := addToGraveyard gTwice20 lnRetrieverPhoenix ⟨0⟩
  let gTwice20 := addToGraveyard gTwice20 lnRetrieverPhoenix ⟨0⟩
  let gTwice20 := addToHand gTwice20 lnLearnTwice ⟨0⟩
  let gTwP1 := lnCastAndResolve gTwice20 ⟨0⟩ "Learn Twice Spell"
  let gTwP2 := mustApply gTwP1 ⟨0⟩ (.choosePermanents #[(lnPromptCandidates gTwP1)[0]!])
  let gTwDone := lnPassAll (mustApply gTwP2 ⟨0⟩ (.choosePermanents #[(lnPromptCandidates gTwP2)[0]!]))
  let twiceTwoPhoenixOk :=
    lnIsGraveyardReplPrompt gTwP1 ⟨0⟩ &&
    (lnPromptCandidates gTwP1).size == 2 &&
    lnIsGraveyardReplPrompt gTwP2 ⟨0⟩ &&
    (lnPromptCandidates gTwP2).size == 1 &&
    gTwDone.pending == .none &&
    (gTwDone.permanentsOf ⟨0⟩).size == 2

  let gTwice10 := lnEveryColor lnMain ⟨0⟩ 10
  let gTwice10 := lnWithSideboard gTwice10 ⟨0⟩ #[lnEnvSciences]
  let gTwice10 := addToGraveyard gTwice10 lnRetrieverPhoenix ⟨0⟩
  let gTwice10 := addToHand gTwice10 lnLearnTwice ⟨0⟩
  let gTw1P1 := lnCastAndResolve gTwice10 ⟨0⟩ "Learn Twice Spell"
  let gTw1P2 := mustApply gTw1P1 ⟨0⟩ (.choosePermanents #[(lnPromptCandidates gTw1P1)[0]!])
  let tw1EnvId := (lnFindCandByName? gTw1P2 "Environmental Sciences").get!
  let gTw1Done := lnPassAll (mustApply gTw1P2 ⟨0⟩ (.choosePermanents #[tw1EnvId]))
  let twiceOnePhoenixOk :=
    lnIsGraveyardReplPrompt gTw1P1 ⟨0⟩ &&
    lnIsOutsidePrompt gTw1P2 ⟨0⟩ &&
    gTw1Done.pending == .none &&
    onBattlefield gTw1Done "Retriever Phoenix" &&
    (gTw1Done.player ⟨0⟩).hand.any (fun id => (gTw1Done.findObject? id).any (·.name == "Environmental Sciences"))

  -- (f) Containment Priest (`exileIfNotCast`, CR 614.6): choosing Retriever Phoenix attempts
  --     graveyard entry -> exiled instead -> learn event is still replaced (no Lesson)!
  let gCp0 := lnEveryColor lnMain ⟨0⟩ 10
  let gCp0 := addPermanent gCp0 lnContainmentPriest ⟨1⟩ ⟨1⟩
  let gCp0 := lnWithSideboard gCp0 ⟨0⟩ #[lnEnvSciences]
  let gCp0 := addToGraveyard gCp0 lnRetrieverPhoenix ⟨0⟩
  let gCp0 := addToHand gCp0 lnSimpleLearn ⟨0⟩
  let gCpPrompt := lnCastAndResolve gCp0 ⟨0⟩ "Simple Learn"
  let gCpDone := lnPassAll (mustApply gCpPrompt ⟨0⟩ (.choosePermanents #[(lnPromptCandidates gCpPrompt)[0]!]))
  let containmentPriestOk :=
    lnIsGraveyardReplPrompt gCpPrompt ⟨0⟩ &&
    gCpDone.pending == .none &&
    !onBattlefield gCpDone "Retriever Phoenix" &&
    (gCpDone.zoneObjects .exile).any (·.name == "Retriever Phoenix") &&
    (gCpDone.outsideCards ⟨0⟩).isEmpty

  phPromptOk && phReturnOk && phDeclineOk && selfOwnTriggerOk &&
    twoPhoenixSingleLearnOk && twiceTwoPhoenixOk && twiceOnePhoenixOk && containmentPriestOk

/-! ### Section 6: Iconic Cards, Multiplayer APNAP, 2HG, CR 724.5b Control, Agent, & Replay -/

#guard
  -- (a) Pop Quiz (draw 1, then learn — newly drawn card is in hand for the learn discard prompt!)
  let gPq0 := lnEveryColor lnMain ⟨0⟩ 6
  let gPq0 := addToHand gPq0 lnPopQuiz ⟨0⟩
  let pqLibBefore := (gPq0.player ⟨0⟩).library.size
  let gPqPrompt := lnCastAndResolve gPq0 ⟨0⟩ "Pop Quiz"
  let pqOk :=
    lnIsHandPrompt gPqPrompt ⟨0⟩ &&
    (gPqPrompt.player ⟨0⟩).hand.size == 1 &&
    (gPqPrompt.player ⟨0⟩).library.size == pqLibBefore - 1 &&
    (mustApply gPqPrompt ⟨0⟩ .decline).pending == .none

  -- (b) Overgrown Arch (`{2}, Sacrifice this creature: Learn.`)
  let gArch0 := lnEveryColor lnMain ⟨0⟩ 6
  let gArch0 := lnWithSideboard gArch0 ⟨0⟩ #[lnEnvSciences]
  let gArch0 := addPermanent gArch0 lnOvergrownArch ⟨0⟩ ⟨0⟩
  let archId := (namedPermanent gArch0 "Overgrown Arch").id
  -- Overgrown Arch has 2 activated abilities: index 0 (`{T}: You gain 1 life.`), index 1 (`{2}, Sacrifice: Learn.`)
  let gArchAct := mustApply (mustApply gArch0 ⟨0⟩ (.activate archId 1)) ⟨0⟩ .pay
  let gArchPrompt := lnPassAll gArchAct
  let archOk :=
    !onBattlefield gArchPrompt "Overgrown Arch" &&
    lnIsOutsidePrompt gArchPrompt ⟨0⟩ &&
    (lnFindCandByName? gArchPrompt "Environmental Sciences").isSome

  -- (c) Eyetwitch dies -> learn trigger
  let gEye0 := lnEveryColor lnMain ⟨0⟩ 6
  let gEye0 := lnWithSideboard gEye0 ⟨0⟩ #[lnEnvSciences]
  let gEye0 := addPermanent gEye0 lnEyetwitch ⟨0⟩ ⟨0⟩
  let gEye0 := addToHand gEye0 lnShock ⟨0⟩
  let eyeId := (namedPermanent gEye0 "Eyetwitch").id
  let shockEyeId := (handCardNamed gEye0 ⟨0⟩ "Shock").id
  let gEyePrompt := lnPassAll (mustApply (proposeTargeted gEye0 ⟨0⟩ shockEyeId (.permanent eyeId)) ⟨0⟩ .pay)
  let eyeOk :=
    !onBattlefield gEyePrompt "Eyetwitch" &&
    lnIsOutsidePrompt gEyePrompt ⟨0⟩ &&
    (lnFindCandByName? gEyePrompt "Environmental Sciences").isSome

  -- (d) Guiding Voice: put +1/+1 counter on target creature then learn; if target dies in response
  --     (CR 608.2b fizzle), NO learn!
  let gGv0 := lnEveryColor lnMain ⟨0⟩ 10
  let gGv0 := lnWithSideboard gGv0 ⟨0⟩ #[lnEnvSciences]
  let gGv0 := addPermanent gGv0 lnPlainBear ⟨0⟩ ⟨0⟩
  let gGv0 := addToHand gGv0 lnGuidingVoice ⟨0⟩
  let gvBearId := (namedPermanent gGv0 "Sideboard Bear").id
  let gvId := (handCardNamed gGv0 ⟨0⟩ "Guiding Voice").id
  let gGvPrompt := lnPassAll (mustApply (proposeTargeted gGv0 ⟨0⟩ gvId (.permanent gvBearId)) ⟨0⟩ .pay)
  let guidingVoiceOk :=
    (gGvPrompt.object! gvBearId).status.plusOnePlusOne == 1 &&
    lnIsOutsidePrompt gGvPrompt ⟨0⟩
  -- Fizzle case: kill the target creature in response -> Guiding Voice fizzles -> NO learn!
  let gGvFiz0 := addToHand gGv0 lnShock ⟨0⟩
  let gGvCast := mustApply (proposeTargeted gGvFiz0 ⟨0⟩ gvId (.permanent gvBearId)) ⟨0⟩ .pay
  let shFizId := (handCardNamed gGvCast ⟨0⟩ "Shock").id
  let gGvFizDone := lnPassAll (mustApply (proposeTargeted gGvCast ⟨0⟩ shFizId (.permanent gvBearId)) ⟨0⟩ .pay)
  let guidingVoiceFizzleOk :=
    gGvFizDone.pending == .none &&
    (gGvFizDone.outsideCards ⟨0⟩).isEmpty

  -- (e) `"Learn 0 times."` is a complete no-op (no prompt, no Retriever Phoenix trigger!)
  let gZero0 := lnEveryColor lnMain ⟨0⟩ 6
  let gZero0 := lnWithSideboard gZero0 ⟨0⟩ #[lnEnvSciences]
  let gZero0 := addToGraveyard gZero0 lnRetrieverPhoenix ⟨0⟩
  let gZero0 := addToHand gZero0 lnLearnZero ⟨0⟩
  let gZeroDone := lnCastAndResolve gZero0 ⟨0⟩ "Learn Zero Spell"
  let learnZeroOk :=
    gZeroDone.pending == .none &&
    !onBattlefield gZeroDone "Retriever Phoenix" &&
    (gZeroDone.outsideCards ⟨0⟩).isEmpty

  -- (f) 3-player FFA APNAP `"Each player learns."` (CR 101.4) + CR 800.4a mid-prompt departure
  let g3p0 := skipTo miniThreePlayer .precombatMain 40
  let ap3 := g3p0.activePlayer
  let opp1 := (g3p0.livingOpponents ap3)[0]!.id
  let opp2 := (g3p0.livingOpponents ap3)[1]!.id
  let g3p0 := emptyHand (emptyHand (emptyHand (lnEveryColor g3p0 ap3 10) ap3) opp1) opp2
  let g3p0 := lnWithSideboard g3p0 ap3 #[lnEnvSciences]
  let g3p0 := lnWithSideboard g3p0 opp1 #[lnExpandedAnatomy]
  let g3p0 := lnWithSideboard g3p0 opp2 #[lnIntroAnnihilation]
  let g3p0 := addToHand g3p0 lnEachPlayer ap3
  let g3Step1 := lnCastAndResolve g3p0 ap3 "Each Player Learns Spell"
  let g3Step2 := mustApply g3Step1 ap3 (.choosePermanents #[(lnPromptCandidates g3Step1)[0]!])
  let g3Step3 := mustApply g3Step2 opp1 (.choosePermanents #[(lnPromptCandidates g3Step2)[0]!])
  let g3Done := mustApply g3Step3 opp2 (.choosePermanents #[(lnPromptCandidates g3Step3)[0]!])
  let apnapOk :=
    lnIsOutsidePrompt g3Step1 ap3 &&
    lnIsOutsidePrompt g3Step2 opp1 &&
    lnIsOutsidePrompt g3Step3 opp2 &&
    g3Done.pending == .none &&
    (g3Done.player ap3).hand.any (fun id => (g3Done.findObject? id).any (·.name == "Environmental Sciences")) &&
    (g3Done.player opp1).hand.any (fun id => (g3Done.findObject? id).any (·.name == "Expanded Anatomy")) &&
    (g3Done.player opp2).hand.any (fun id => (g3Done.findObject? id).any (·.name == "Introduction to Annihilation"))
  -- CR 800.4a: opp1 concedes mid-prompt -> opp2 STILL gets to learn!
  let g3Leave := mustApply g3Step2 opp1 .concede
  let g3LeaveDone := mustApply g3Leave opp2 (.choosePermanents #[(lnPromptCandidates g3Leave)[0]!])
  let leaveActorOk :=
    lnIsOutsidePrompt g3Leave opp2 &&
    g3LeaveDone.pending == .none &&
    (g3LeaveDone.player opp2).hand.any (fun id => (g3LeaveDone.findObject? id).any (·.name == "Introduction to Annihilation"))

  -- (g) Two-Headed Giant (CR 810.5): teammate's sideboard Lessons are NOT accessible to you
  let g2h0 := skipTo miniTwoHeadedGiant .precombatMain 40
  let p0 := g2h0.activePlayer
  let mate := ((g2h0.teamMembers p0).filter (· != p0))[0]!
  let g2h0 := emptyHand (lnEveryColor g2h0 p0 6) p0
  let g2h0 := lnWithSideboard g2h0 mate #[lnEnvSciences]
  let g2h0 := g2h0.materializeSideboard mate
  let g2h0 := addToHand g2h0 lnSimpleLearn p0
  let g2hDone := lnCastAndResolve g2h0 p0 "Simple Learn"
  let twoHgOk :=
    g2hDone.pending == .none &&
    (g2hDone.player p0).hand.isEmpty &&
    (g2hDone.outsideLessonCards mate).size == 1

  -- (h) CR 724.5b player control (*Mindslaver*): P0 controls P1 while P1 learns.
  --     P0 decides for P1 on the discard prompt (P1 is rejected), CAN force P1 to discard+draw
  --     or decline, and when P0 declines discard, CR 724.5b BLOCKS P0 from choosing P1's Lesson
  --     from outside the game!
  let gCtrl0 := lnEveryColor lnMain ⟨0⟩ 10
  let gCtrl0 := lnWithSideboard gCtrl0 ⟨1⟩ #[lnEnvSciences]
  let gCtrl0 := addToHand gCtrl0 lnPlainBear ⟨1⟩
  let gCtrl0 := gCtrl0.createEffect (.playerControl ⟨0⟩ ⟨1⟩)
  let gCtrl0 := addToHand gCtrl0 lnTargetPlayerTwo ⟨0⟩
  let tgtLearnId := (handCardNamed gCtrl0 ⟨0⟩ "Target Player Learns Two").id
  let gCtrlCast := mustApply (proposeTargeted gCtrl0 ⟨0⟩ tgtLearnId (.player ⟨1⟩)) ⟨0⟩ .pay
  let gCtrlPrompt := lnPassAll gCtrlCast
  let p1BearId := (handCardNamed gCtrlPrompt ⟨1⟩ "Sideboard Bear").id
  let ctrlRejectP1 := !(gCtrlPrompt.apply ⟨1⟩ .decline).isOk
  -- Round 1: P0 declines discard for P1 -> CR 724.5b blocks Lesson choice and advances to Round 2!
  let gCtrlRound2 := mustApply gCtrlPrompt ⟨0⟩ .decline
  -- Round 2: P0 makes P1 discard Sideboard Bear -> P1 draws 1 card and spell finishes!
  let p1LibBefore := (gCtrlRound2.player ⟨1⟩).library.size
  let gCtrlDone := mustApply gCtrlRound2 ⟨0⟩ (.choosePermanents #[p1BearId])
  let ctrlOk :=
    lnIsHandPrompt gCtrlPrompt ⟨1⟩ &&
    gCtrlPrompt.actor == some ⟨0⟩ &&
    ctrlRejectP1 &&
    lnIsHandPrompt gCtrlRound2 ⟨1⟩ &&
    (gCtrlRound2.outsideCards ⟨1⟩).isEmpty &&
    (gCtrlRound2.player ⟨1⟩).sideboard.size == 1 &&
    gCtrlDone.pending == .none &&
    (gCtrlDone.player ⟨1⟩).library.size == p1LibBefore - 1 &&
    (gCtrlDone.outsideCards ⟨1⟩).isEmpty

  -- (i) `Agent.choose` handles Learn prompts (declines discard -> grabs Lesson; returns Phoenix)
  let gAg0 := lnEveryColor lnMain ⟨0⟩ 6
  let gAg0 := lnWithSideboard gAg0 ⟨0⟩ #[lnEnvSciences]
  let gAg0 := addToHand gAg0 lnPlainBear ⟨0⟩
  let gAg0 := addToHand gAg0 lnSimpleLearn ⟨0⟩
  let gAgP1 := lnCastAndResolve gAg0 ⟨0⟩ "Simple Learn"
  let gAgP2 := match Agent.choose gAgP1 ⟨0⟩ with | some a => mustApply gAgP1 ⟨0⟩ a | none => gAgP1
  let gAgDone := match Agent.choose gAgP2 ⟨0⟩ with | some a => mustApply gAgP2 ⟨0⟩ a | none => gAgP2
  let agentLessonOk :=
    lnIsHandPrompt gAgP1 ⟨0⟩ &&
    lnIsOutsidePrompt gAgP2 ⟨0⟩ &&
    gAgDone.pending == .none &&
    (gAgDone.player ⟨0⟩).hand.any (fun id => (gAgDone.findObject? id).any (·.name == "Environmental Sciences"))

  let gAgPh0 := lnEveryColor lnMain ⟨0⟩ 6
  let gAgPh0 := addToGraveyard gAgPh0 lnRetrieverPhoenix ⟨0⟩
  let gAgPh0 := addToHand gAgPh0 lnSimpleLearn ⟨0⟩
  let gAgPhP := lnCastAndResolve gAgPh0 ⟨0⟩ "Simple Learn"
  let gAgPhDone := match Agent.choose gAgPhP ⟨0⟩ with | some a => lnPassAll (mustApply gAgPhP ⟨0⟩ a) | none => gAgPhP
  let agentPhoenixOk :=
    lnIsGraveyardReplPrompt gAgPhP ⟨0⟩ &&
    gAgPhDone.pending == .none &&
    onBattlefield gAgPhDone "Retriever Phoenix"

  -- (j) `Game.replayEvents` exact determinism across 3-player FFA Learn & Retriever Phoenix!
  let replay3pOk :=
    g3p0.replayEvents (g3Done.events.extract g3p0.events.size g3Done.events.size) == g3Done
  let replayPhoenixOk :=
    gAgPh0.replayEvents (gAgPhDone.events.extract gAgPh0.events.size gAgPhDone.events.size) == gAgPhDone

  pqOk && archOk && eyeOk && guidingVoiceOk && guidingVoiceFizzleOk && learnZeroOk &&
    apnapOk && leaveActorOk && twoHgOk && ctrlOk &&
    agentLessonOk && agentPhoenixOk && replay3pOk && replayPhoenixOk

end Mtg.Engine.Tests.Learn
