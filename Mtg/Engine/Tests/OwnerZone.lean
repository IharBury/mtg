import Mtg.Engine.Catalog
import Mtg.Engine.Game
import Mtg.Engine.Agent
import Mtg.Engine.Tests.Common

/-!
# Owner-Zone Confinement (CR 400.3)

End-to-end runtime gameplay, reducer, replacement, special-object, multiplayer,
and replay determinism tests covering **CR 400.3** (*"If an object would go to
any library, graveyard, or hand other than its owner's, it goes to its owner's
corresponding zone."*):

1. **Core `Zone.toOwnerZone` & Low-Level Reducers (`Game.move`, `applyZoneMovedEvent`,
   `applyZoneCreatedEvent`, `returnToHand`, `moveIdsInOrder`)**:
   - All 9 `Zone` constructors + idempotence.
   - Direct `Game.move` moving P0's permanent to `.hand ⟨1⟩`, `.graveyard ⟨1⟩`,
     and `.library ⟨1⟩` (`.top`, `.bottom`, `.fromTop 1`, `.shuffledIn`) redirects
     to P0's corresponding zone while leaving P1's seat untouched.
   - Direct `applyZoneMovedEvent` (existing + fresh-object branches) and
     `applyZoneCreatedEvent` redirect non-owner owned zones with seat isolation.
   - `Game.returnToHand` ignores a non-owner `to` player and logs P0's name.
   - `Game.moveIdsInOrder` routes mixed-owner cards into their respective owners'
     libraries in relative order.
2. **Stolen Permanents via Spell/Ability Interpreter (CR 400.3 + CR 613.1b)**:
   - P1 controls P0's creature via Layer-2 `.control ⟨1⟩`:
     - Bounce explicitly specifying `.hand .you` (P1's hand) → P0's hand,
       owner-accurate log, P1's hand unchanged.
     - Standard Oracle bounce (`"Return target creature to its owner's hand."`).
     - Tuck via `.library .you .top`, `.bottom`, and `.fromTop (.const 1)` → P0's
       library at exact top/bottom/second-from-top position, P1's library untouched.
     - Shuffle into library (`.library .you .top`, `verb := .shuffleIntoLibrary`,
       `shuffleAfter := true`) → P0's library + `PlayerEvent.shuffled` for P0 only.
     - Multi-object `.library .you .bottomRandom false` across mixed-owner permanents
       (P1 controls 2 stolen P0 creatures + 2 own P1 creatures) → P0's 2 cards go to
       bottom of P0's library and P1's 2 cards go to bottom of P1's library, verified
       under both RNG and `--norandom` sequential `Pending.resolveRandom` prompts in
       APNAP order.
     - Destroy & sacrifice on stolen permanent → P0's graveyard, P1's graveyard unchanged.
     - `runMoveBatch` (`.toLibrary ⟨1⟩`, `.searchedToHand ⟨1⟩`, `.publicToHand ⟨1⟩`) on
       P0's cards → P0's library/hand with owner-accurate logs.
3. **Stolen Stack Spells (CR 400.3 + CR 112.2 / CR 613.1b / CR 702.27a)**:
   - P0 casts a spell, P1 steals control on the stack via Layer-2 `.control ⟨1⟩`:
     - Resolving instant → P0's graveyard.
     - Countered spell (`counterStackSpell`) → P0's graveyard.
     - Bounced stack spell (`returnStackSpell` / `.hand .you`) → P0's hand.
     - Tucked stack spell (`.library .you .top`) → top of P0's library.
     - Buyback-paid resolving stolen spell (CR 702.27a + CR 400.3) → P0's hand.
4. **CR 614.6 / CR 616.1 Replacement Interactions (Pre- & Post-Clamping)**:
   - Opponent-graveyard exile replacement (*Leyline of the Void* style) evaluated
     against the CR 400.3 clamped destination `.graveyard old.owner`:
     - P1 controls *Leyline of the Void* and P0's stolen creature → moving toward
       `.graveyard ⟨1⟩` clamps to `.graveyard ⟨0⟩`, so P1's opponent-graveyard
       replacement **does** exile it.
     - P0 controls *Leyline of the Void* while P1 controls P0's stolen creature →
       moving toward `.graveyard ⟨1⟩` clamps to `.graveyard ⟨0⟩`, so P0's
       opponent-graveyard replacement does **NOT** exile P0's own card.
   - Self shuffle-into-library replacement (*Blightsteel Colossus* style) on a
     stolen permanent → shuffles into P0's library, not P1's.
   - Pause-safe competing replacements (`Pending.chooseReplacement`, e.g.,
     *Rest in Peace* + self-shuffle replacement) when moving P0's stolen permanent
     toward `.graveyard ⟨1⟩` → choosing either replacement lands in exile or P0's
     library, never P1's zones, and `Agent.choose` + `Game.replayEvents` succeed.
5. **Special Objects (Tokens, Face-Down Manifest/Morph, Melded, Mutated, Linked Exile)**:
   - Stolen token bounced to `.hand ⟨1⟩` / tucked to `.library ⟨1⟩` / sent to
     `.graveyard ⟨1⟩` → `ZoneEvent.moved` targets P0's corresponding zone before
     CR 704.5d SBA ceases it to exist.
   - Stolen face-down manifested permanent bounced to `.hand ⟨1⟩` → revealed per
     CR 708.9 and placed face-up in P0's hand, P1's hand untouched.
   - Stolen melded permanent (CR 713.8) bounced to `.hand ⟨1⟩` / tucked to
     `.library ⟨1⟩` → both front-face cards arrive in P0's hand / P0's library.
   - Stolen mutated/merged permanent (CR 731.3) bounced to `.hand ⟨1⟩` → all
     merged components arrive in P0's hand.
   - `flushQueuedLinkedExile` with `returnToZone := some (.hand ⟨1⟩)` /
     `some (.graveyard ⟨1⟩)` on P0's exiled card → returns to P0's hand / graveyard.
6. **Multiplayer (3-Player FFA & Two-Headed Giant CR 810.5) & `Game.replayEvents`
   Determinism**.
-/

namespace Mtg.Engine.Tests.OwnerZone

open Mtg.Engine
open Mtg.Engine.Catalog
open Mtg.Engine.Tests

private def ozMain : Game :=
  emptyHand (emptyHand miniAfterDraw ⟨0⟩) ⟨1⟩

private def ozEveryColor (g : Game) (p : PlayerId) (n : Nat := 6) : Game :=
  [Color.white, .blue, .black, .red, .green].foldl (fun acc c => withMana acc p c n) g

private def ozPassAll (g : Game) : Game := Id.run do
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

private def ozAddStolenPerm (g : Game) (c : CardDef) (owner ctrl : PlayerId)
    (faceDown : Bool := false) : Game × ObjectId :=
  let (g1, obj) := g.allocObject c owner .battlefield (some owner)
    (status := {
      summoningSick := false
      faceDown := faceDown
      manifested := faceDown
    })
  let g2 :=
    if owner == ctrl then g1
    else g1.createEffect (.layered (.objects #[obj.id]) (.control ctrl) .indefinite)
  (g2, obj.id)

private def ozInHand (g : Game) (p : PlayerId) (cardName : String) : Bool :=
  (g.player p).hand.any fun id => (g.object! id).printed.name == cardName

private def ozInGraveyard (g : Game) (p : PlayerId) (cardName : String) : Bool :=
  (g.player p).graveyard.any fun id => (g.object! id).printed.name == cardName

private def ozInLibrary (g : Game) (p : PlayerId) (cardName : String) : Bool :=
  (g.player p).library.any fun id => (g.object! id).printed.name == cardName

private def ozInExile (g : Game) (cardName : String) : Bool :=
  (g.zoneObjects .exile).any fun o => o.printed.name == cardName

private def ozReplayOk (g : Game) : Bool :=
  Game.replayEvents g.events == g

private def ozVanilla (name : String) : CardDef :=
  creature name (ManaCost.ofGeneric 1) #[] 2 2

private def ozBounceToYouSpell : CardDef :=
  { name := "Mistargeted Bounce"
    manaCost := ManaCost.ofColor .blue
    types := #[.instant]
    spellAbility := some {
      effect := {
        targets := .creature
        body := .moveZone (.target 0) (.hand (.player .you)) .returnToHand
      }
    } }

private def ozStandardBounceSpell : CardDef :=
  fromOracle [
    "Owner Bounce",
    "{U}",
    "Instant",
    "Return target creature to its owner's hand."
  ]

private def ozTuckToYouSpell (pos : LibraryPosSpec) (verb : ZoneVerb := .put)
    (shuffleAfter : Bool := false) : CardDef :=
  { name := "Mistargeted Tuck"
    manaCost := ManaCost.ofColor .blue
    types := #[.instant]
    spellAbility := some {
      effect := {
        targets := .creature
        body := .moveZone (.target 0) (.library (.player .you) pos) verb
          { shuffleAfter := shuffleAfter }
      }
    } }

private def ozBottomRandomAllSpell : CardDef :=
  { name := "Mass Bottom Tuck"
    manaCost := ManaCost.ofColor .blue
    types := #[.sorcery]
    spellAbility := some {
      effect := {
        targets := .none
        body := .moveZone (.inZones .battlefield (.hasType .creature))
          (.library (.player .you) .bottomRandom) .put
      }
    } }

private def ozBounceStackToYouSpell : CardDef :=
  { name := "Stack Bounce To You"
    manaCost := ManaCost.ofColor .blue
    types := #[.instant]
    spellAbility := some {
      effect := {
        targets := .spell
        body := .moveZone (.target 0) (.hand (.player .you)) .returnToHand
      }
    } }

private def ozTuckStackToYouSpell : CardDef :=
  { name := "Stack Tuck To You"
    manaCost := ManaCost.ofColor .blue
    types := #[.instant]
    spellAbility := some {
      effect := {
        targets := .spell
        body := .moveZone (.target 0) (.library (.player .you) .top) .put
      }
    } }

private def ozBuybackPingSpell : CardDef :=
  fromOracle [
    "Owner Buyback Ping",
    "{R}",
    "Instant",
    "Buyback {1}",
    "Owner Buyback Ping deals 1 damage to any target."
  ]

private def ozOppGraveyardExileEnchantment : CardDef :=
  fromOracle [
    "Void Watcher",
    "{2}{B}{B}",
    "Enchantment",
    "If a card would be put into an opponent's graveyard from anywhere, exile it instead."
  ]

private def ozRestInPeaceCard : CardDef :=
  fromOracle [
    "Rest in Peace Test",
    "{1}{W}",
    "Enchantment",
    "If a card or token would be put into a graveyard from anywhere, exile it instead."
  ]

private def ozShuffleColossus : CardDef :=
  fromOracle [
    "Shuffling Colossus",
    "{2}",
    "Artifact Creature — Golem",
    "4/4",
    "If Shuffling Colossus would be put into a graveyard from anywhere, reveal Shuffling Colossus and shuffle it into its owner's library instead."
  ]

private def ozCastTargetSpell (g : Game) (caster : PlayerId) (spell : CardDef) (t : Target) : Game :=
  let g0 := ozEveryColor (addToHand g spell caster) caster
  let g1 := proposeTargeted g0 caster (handCardNamed g0 caster spell.name).id t
  let g2 := mustApply g1 caster .pay
  ozPassAll g2

/-! ### 1. Core `Zone.toOwnerZone` & Low-Level Reducers -/

-- 1a. `Zone.toOwnerZone` across all 9 constructors + idempotence.
#guard
  let p0 : PlayerId := ⟨0⟩
  let p1 : PlayerId := ⟨1⟩
  Zone.toOwnerZone (.library p1) p0 == .library p0 &&
  Zone.toOwnerZone (.hand p1) p0 == .hand p0 &&
  Zone.toOwnerZone (.graveyard p1) p0 == .graveyard p0 &&
  Zone.toOwnerZone .battlefield p0 == .battlefield &&
  Zone.toOwnerZone .stack p0 == .stack &&
  Zone.toOwnerZone .exile p0 == .exile &&
  Zone.toOwnerZone .command p0 == .command &&
  Zone.toOwnerZone .ante p0 == .ante &&
  Zone.toOwnerZone (.outside p1) p0 == .outside p1 &&
  Zone.toOwnerZone (Zone.toOwnerZone (.hand p1) p0) p0 == .hand p0 &&
  Zone.toOwnerZone (Zone.toOwnerZone (.library p1) p0) p0 == .library p0 &&
  Zone.toOwnerZone (Zone.toOwnerZone (.graveyard p1) p0) p0 == .graveyard p0

-- 1b. Direct `Game.move` moving P0's permanent to P1's hand, graveyard, and library
--     (.top, .bottom, .fromTop 1, .shuffledIn) always places it into P0's zone
--     and leaves P1's seat untouched.
#guard
  let p0 : PlayerId := ⟨0⟩
  let p1 : PlayerId := ⟨1⟩
  let cHand := ozVanilla "Direct Hand Bear"
  let cGy := ozVanilla "Direct Gy Bear"
  let cLibTop := ozVanilla "Direct Top Bear"
  let cLibBot := ozVanilla "Direct Bot Bear"
  let cLibFromTop := ozVanilla "Direct Second Bear"
  let (g0, hId) := ozAddStolenPerm ozMain cHand p0 p1
  let (g0, gId) := ozAddStolenPerm g0 cGy p0 p1
  let (g0, tId) := ozAddStolenPerm g0 cLibTop p0 p1
  let (g0, bId) := ozAddStolenPerm g0 cLibBot p0 p1
  let (g0, fId) := ozAddStolenPerm g0 cLibFromTop p0 p1
  let p1HandBefore := (g0.player p1).hand
  let p1GyBefore := (g0.player p1).graveyard
  let p1LibBefore := (g0.player p1).library
  let (g1, newH) := g0.move hId (.hand p1) none (verb := some .returnToHand)
  let (g2, newG) := g1.move gId (.graveyard p1) none (verb := some .put)
  let (g3, newT) := g2.move tId (.library p1) none (verb := some .put) (libraryPosition := some .top)
  let (g4, newB) := g3.move bId (.library p1) none (verb := some .put) (libraryPosition := some .bottom)
  let (g5, newF) := g4.move fId (.library p1) none (verb := some .put) (libraryPosition := some (.fromTop 1))
  let p0Lib := (g5.player p0).library
  -- After top (`newT`), bottom (`newB`), then fromTop 1 (`newF`), top is `newT`, second-from-top is `newF`, bottom is `newB`
  let libPositionsOk :=
    p0Lib.back? == some newT &&
    p0Lib[p0Lib.size - 2]? == some newF &&
    p0Lib[0]? == some newB
  (g5.object! newH).zone == .hand p0 &&
  (g5.object! newG).zone == .graveyard p0 &&
  (g5.object! newT).zone == .library p0 &&
  (g5.object! newB).zone == .library p0 &&
  (g5.object! newF).zone == .library p0 &&
  ozInHand g5 p0 "Direct Hand Bear" &&
  ozInGraveyard g5 p0 "Direct Gy Bear" &&
  libPositionsOk &&
  (g5.player p1).hand == p1HandBefore &&
  (g5.player p1).graveyard == p1GyBefore &&
  (g5.player p1).library == p1LibBefore &&
  ozReplayOk g5

-- 1c. Direct `applyZoneMovedEvent` (existing + fresh branches) & `applyZoneCreatedEvent`
--     centrally enforce CR 400.3 with complete P1 seat isolation.
#guard
  let p0 : PlayerId := ⟨0⟩
  let p1 : PlayerId := ⟨1⟩
  let cExist := ozVanilla "Reducer Existing"
  let cFresh := ozVanilla "Reducer Fresh"
  let cCreated := ozVanilla "Reducer Created"
  let (g0, exId) := ozAddStolenPerm ozMain cExist p0 p1
  let p1HandBefore := (g0.player p1).hand
  let p1GyBefore := (g0.player p1).graveyard
  let p1LibBefore := (g0.player p1).library
  let exObj := g0.object! exId
  let beforeSnap := g0.snapshot exObj
  let afterExist : EventObject := { beforeSnap with id := some ⟨90001⟩, zone := .hand p1, owner := p0 }
  let g1 := g0.applyZoneMovedEvent beforeSnap afterExist .battlefield (.hand p1) #[] none none
  let freshBefore : EventObject := { id := some ⟨90002⟩, name := cFresh.name, printed := some cFresh, owner := p0, zone := .exile }
  let freshAfter : EventObject := { freshBefore with id := some ⟨90003⟩, zone := .graveyard p1 }
  let g2 := g1.applyZoneMovedEvent freshBefore freshAfter .exile (.graveyard p1) #[] none none
  let createdObj : EventObject := { id := some ⟨90004⟩, name := cCreated.name, printed := some cCreated, owner := p0, zone := .library p1 }
  let g3 := g2.applyZoneCreatedEvent createdObj p1 none
  (g3.object! ⟨90001⟩).zone == .hand p0 &&
  (g3.player p0).hand.contains ⟨90001⟩ &&
  (g3.object! ⟨90003⟩).zone == .graveyard p0 &&
  (g3.player p0).graveyard.contains ⟨90003⟩ &&
  (g3.object! ⟨90004⟩).zone == .library p0 &&
  (g3.player p0).library.contains ⟨90004⟩ &&
  (g3.player p1).hand == p1HandBefore &&
  (g3.player p1).graveyard == p1GyBefore &&
  (g3.player p1).library == p1LibBefore

-- 1d. Direct `Game.returnToHand` ignores non-owner `to` and logs owner's name;
--     direct `Game.moveIdsInOrder` routes mixed-owner cards to their respective owners' libraries.
#guard
  let p0 : PlayerId := ⟨0⟩
  let p1 : PlayerId := ⟨1⟩
  let (g0, retId) := ozAddStolenPerm ozMain (ozVanilla "Returned Bear") p0 p1
  let g1 := g0.returnToHand retId p1
  let retLogOk := g1.log.any fun s =>
    s == s!"Returned Bear is returned to {g1.playerName p0}'s hand"
  let retOk := ozInHand g1 p0 "Returned Bear" && !ozInHand g1 p1 "Returned Bear" && retLogOk
  -- Mixed-owner `moveIdsInOrder` given `dest := .library p1`:
  let (g2, a0) := ozAddStolenPerm g1 (ozVanilla "Mix A0") p0 p1
  let (g2, b1) := ozAddStolenPerm g2 (ozVanilla "Mix B1") p1 p1
  let (g2, c0) := ozAddStolenPerm g2 (ozVanilla "Mix C0") p0 p1
  let (g2, d1) := ozAddStolenPerm g2 (ozVanilla "Mix D1") p1 p1
  let g3 := g2.moveIdsInOrder #[a0, b1, c0, d1] (.library p1)
  let p0Lib := (g3.player p0).library
  let p1Lib := (g3.player p1).library
  -- index 0 is bottommost, index 1 sits immediately above it in each owner's library
  let p0BottomOk :=
    (p0Lib[0]?.map (fun id => (g3.object! id).printed.name)) == some "Mix A0" &&
    (p0Lib[1]?.map (fun id => (g3.object! id).printed.name)) == some "Mix C0"
  let p1BottomOk :=
    (p1Lib[0]?.map (fun id => (g3.object! id).printed.name)) == some "Mix B1" &&
    (p1Lib[1]?.map (fun id => (g3.object! id).printed.name)) == some "Mix D1"
  retOk && p0BottomOk && p1BottomOk &&
    !ozInLibrary g3 p1 "Mix A0" && !ozInLibrary g3 p1 "Mix C0" &&
    !ozInLibrary g3 p0 "Mix B1" && !ozInLibrary g3 p0 "Mix D1" &&
    ozReplayOk g3

/-! ### 2. Stolen Permanents via Interpreter & Batch Helpers (CR 400.3 + CR 613.1b) -/

-- 2a. P1 controls P0's creature: `.hand .you` and standard `"to its owner's hand"`
--     both return the creature to P0's hand (not P1's) with owner-accurate logs.
#guard
  let p0 : PlayerId := ⟨0⟩
  let p1 : PlayerId := ⟨1⟩
  let (g0, cid1) := ozAddStolenPerm ozMain (ozVanilla "Stolen Elf") p0 p1
  let (g0, cid2) := ozAddStolenPerm g0 (ozVanilla "Stolen Goblin") p0 p1
  let g0 := mustApply g0 p0 .pass -- give P1 priority on P0's main phase
  let g1 := ozCastTargetSpell g0 p1 ozBounceToYouSpell (.permanent cid1)
  let g1 := mustApply g1 p0 .pass
  let g2 := ozCastTargetSpell g1 p1 ozStandardBounceSpell (.permanent cid2)
  ozInHand g2 p0 "Stolen Elf" &&
  ozInHand g2 p0 "Stolen Goblin" &&
  !ozInHand g2 p1 "Stolen Elf" &&
  !ozInHand g2 p1 "Stolen Goblin" &&
  !onBattlefield g2 "Stolen Elf" &&
  !onBattlefield g2 "Stolen Goblin" &&
  (g1.log.any fun s => s == s!"Stolen Elf is returned to {g1.playerName p0}'s hand") &&
  ozReplayOk g2

-- 2b. P1 controls P0's creatures: `.library .you` with `.top`, `.bottom`,
--     `.fromTop (.const 1)`, and `shuffleAfter := true` all target P0's library
--     (and emit `PlayerEvent.shuffled` for P0, never P1).
#guard
  let p0 : PlayerId := ⟨0⟩
  let p1 : PlayerId := ⟨1⟩
  let (g0, idTop) := ozAddStolenPerm ozMain (ozVanilla "Stolen Top") p0 p1
  let (g0, idBot) := ozAddStolenPerm g0 (ozVanilla "Stolen Bot") p0 p1
  let (g0, idSec) := ozAddStolenPerm g0 (ozVanilla "Stolen Second") p0 p1
  let p1LibBefore := (g0.player p1).library
  let g0 := mustApply g0 p0 .pass
  let g1 := ozCastTargetSpell g0 p1 (ozTuckToYouSpell .top) (.permanent idTop)
  let g1 := mustApply g1 p0 .pass
  let g2 := ozCastTargetSpell g1 p1 (ozTuckToYouSpell .bottom) (.permanent idBot)
  let g2 := mustApply g2 p0 .pass
  let g3 := ozCastTargetSpell g2 p1 (ozTuckToYouSpell (.fromTop (.const 1))) (.permanent idSec)
  let p0Lib := (g3.player p0).library
  let posOk :=
    (p0Lib.back?.map fun id => (g3.object! id).printed.name) == some "Stolen Top" &&
    (p0Lib[p0Lib.size - 2]?.map fun id => (g3.object! id).printed.name) == some "Stolen Second" &&
    (p0Lib[0]?.map fun id => (g3.object! id).printed.name) == some "Stolen Bot" &&
    (g3.player p1).library == p1LibBefore
  -- Shuffle-into-library on stolen permanent shuffles P0's library, not P1's
  let (gS0, idShuf) := ozAddStolenPerm ozMain (ozVanilla "Stolen Shuffled") p0 p1
  let p1LibShufBefore := (gS0.player p1).library
  let gS0 := mustApply gS0 p0 .pass
  let gS1 := ozCastTargetSpell gS0 p1
    (ozTuckToYouSpell .top (verb := .shuffleIntoLibrary) (shuffleAfter := true)) (.permanent idShuf)
  let pendingShuffleP0 := gS1.pending == .resolveRandom (.shuffleLibrary p0)
  let gS2 := mustApply gS1 p0 (.supplyOrder #[])
  let p0Shuffled := gS2.events.any fun ev =>
    match ev.change with | .rules (.player (.shuffled who _)) => who == p0 | _ => false
  let p1Shuffled := gS2.events.any fun ev =>
    match ev.change with | .rules (.player (.shuffled who _)) => who == p1 | _ => false
  posOk &&
  pendingShuffleP0 &&
  ozInLibrary gS2 p0 "Stolen Shuffled" &&
  (gS2.player p1).library == p1LibShufBefore &&
  p0Shuffled && !p1Shuffled &&
  ozReplayOk g3 && ozReplayOk gS2

-- 2c. Multi-object `.library .you .bottomRandom` across mixed-owner creatures:
--     P1 controls 2 stolen P0 creatures + 2 own P1 creatures.
--     Verified both with RNG and with `--norandom` sequential `Pending.resolveRandom` prompts.
#guard
  let p0 : PlayerId := ⟨0⟩
  let p1 : PlayerId := ⟨1⟩
  let setup (base : Game) : Game :=
    let (g, _) := ozAddStolenPerm base (ozVanilla "P0 First") p0 p1
    let (g, _) := ozAddStolenPerm g (ozVanilla "P1 First") p1 p1
    let (g, _) := ozAddStolenPerm g (ozVanilla "P0 Second") p0 p1
    let (g, _) := ozAddStolenPerm g (ozVanilla "P1 Second") p1 p1
    g
  -- (i) RNG resolution on P1's main phase (skip to P1's precombat main)
  let gP1Main := skipTo ozMain .precombatMain 80
  -- Advance to Turn 2 (P1's turn) precombat main
  let gT2 := Id.run do
    let mut cur := gP1Main
    for _ in [0:120] do
      if cur.turnNumber >= 2 && cur.step == .precombatMain && cur.activePlayer == p1 &&
          cur.stack.isEmpty && cur.pending == .none then break
      match cur.pending, cur.actor with
      | .declareAttackers, some a => cur := mustApply cur a (.declareAttackers #[])
      | .declareBlockers, some a => cur := mustApply cur a (.declareBlockers #[])
      | .none, some a => cur := mustApply cur a .pass
      | _, _ => break
    return cur
  let gCast := ozEveryColor (addToHand (setup gT2) ozBottomRandomAllSpell p1) p1
  let gPrompt1 := ozPassAll (mustApply (mustApply gCast p1 (.cast (handCardNamed gCast p1 ozBottomRandomAllSpell.name).id)) p1 .pay)
  -- (i) `--norandom` resolution: prompts P1's group first (APNAP: active player P1), then P0's group!
  let firstPromptIsP1 := match gPrompt1.pending with
    | .resolveRandom (.orderInto ids (.library owner) _ _) => owner == p1 && ids.size == 2
    | _ => false
  let gPrompt2 := mustApply gPrompt1 p1 (.supplyOrder #[])
  let secondPromptIsP0 := match gPrompt2.pending with
    | .resolveRandom (.orderInto ids (.library owner) _ _) => owner == p0 && ids.size == 2
    | _ => false
  let gNoRand3 := mustApply gPrompt2 p0 (.supplyOrder #[])
  let noRandOk :=
    firstPromptIsP1 && secondPromptIsP0 &&
    gNoRand3.pending == .none &&
    gNoRand3.battlefield.isEmpty &&
    ozInLibrary gNoRand3 p0 "P0 First" && ozInLibrary gNoRand3 p0 "P0 Second" &&
    ozInLibrary gNoRand3 p1 "P1 First" && ozInLibrary gNoRand3 p1 "P1 Second" &&
    !ozInLibrary gNoRand3 p1 "P0 First" && !ozInLibrary gNoRand3 p0 "P1 First" &&
    ozReplayOk gNoRand3
  -- (ii) RNG resolution (`Game.resolvePendingRandom`): drains both groups into their respective owners' libraries!
  let (_, gRng1) := gPrompt1.resolvePendingRandom (Rng.ofSeed 42) (Rng.ofSeed_ne_zero 42)
  let rngOk :=
    gRng1.pending == .none &&
    gRng1.battlefield.isEmpty &&
    ozInLibrary gRng1 p0 "P0 First" && ozInLibrary gRng1 p0 "P0 Second" &&
    ozInLibrary gRng1 p1 "P1 First" && ozInLibrary gRng1 p1 "P1 Second" &&
    !ozInLibrary gRng1 p1 "P0 First" && !ozInLibrary gRng1 p1 "P0 Second" &&
    !ozInLibrary gRng1 p0 "P1 First" && !ozInLibrary gRng1 p0 "P1 Second" &&
    ozReplayOk gRng1
  rngOk && noRandOk

-- 2d. Destroy, sacrifice, and `runMoveBatch` (`.toLibrary`, `.searchedToHand`, `.publicToHand`)
--     all confine objects to their owner's zones with owner-accurate logs.
#guard
  let p0 : PlayerId := ⟨0⟩
  let p1 : PlayerId := ⟨1⟩
  let (g0, dId) := ozAddStolenPerm ozMain (ozVanilla "Destroyed Bear") p0 p1
  let (g0, sId) := ozAddStolenPerm g0 (ozVanilla "Sacrificed Bear") p0 p1
  let (g0, libBatchId) := ozAddStolenPerm g0 (ozVanilla "Batch Lib Bear") p0 p1
  let (g0, searchBatchId) := ozAddStolenPerm g0 (ozVanilla "Batch Search Bear") p0 p1
  let (g0, pubBatchId) := ozAddStolenPerm g0 (ozVanilla "Batch Pub Bear") p0 p1
  let g1 := g0.destroyPermanent (g0.object! dId)
  let g2 := g1.sacrificeToGraveyard (g1.object! sId) "sacrificed"
  let g3 := g2.runMoveBatch #[libBatchId] (.toLibrary p1)
  let g4 := g3.runMoveBatch #[searchBatchId] (.searchedToHand p1)
  let g5 := g4.runMoveBatch #[pubBatchId] (.publicToHand p1 1 true false)
  let searchLogOk := g4.log.any fun s =>
    s == s!"{g4.playerName p1} reveals Batch Search Bear and puts it into {g4.playerName p0}'s hand"
  let pubLogOk := g5.log.any fun s =>
    s == s!"{g5.playerName p1} puts Batch Pub Bear into {g5.playerName p0}'s hand"
  ozInGraveyard g5 p0 "Destroyed Bear" && !ozInGraveyard g5 p1 "Destroyed Bear" &&
  ozInGraveyard g5 p0 "Sacrificed Bear" && !ozInGraveyard g5 p1 "Sacrificed Bear" &&
  ozInLibrary g5 p0 "Batch Lib Bear" && !ozInLibrary g5 p1 "Batch Lib Bear" &&
  ozInHand g5 p0 "Batch Search Bear" && !ozInHand g5 p1 "Batch Search Bear" &&
  ozInHand g5 p0 "Batch Pub Bear" && !ozInHand g5 p1 "Batch Pub Bear" &&
  searchLogOk && pubLogOk &&
  ozReplayOk g5

/-! ### 3. Stolen Stack Spells (CR 400.3 + CR 112.2 / CR 613.1b / CR 702.27a) -/

-- 3a. P0 casts a spell, P1 steals control on the stack via Layer-2 `.control ⟨1⟩`:
--     (i) Resolving spell → P0's graveyard;
--     (ii) Countered spell → P0's graveyard;
--     (iii) Bounced spell (`.hand .you` cast by P1) → P0's hand;
--     (iv) Tucked spell (`.library .you .top` cast by P1) → top of P0's library;
--     (v) Buyback-paid resolving stolen spell → P0's hand.
#guard
  let p0 : PlayerId := ⟨0⟩
  let p1 : PlayerId := ⟨1⟩
  let castAndStealShock (base : Game) : Game × ObjectId :=
    let g0 := ozEveryColor (addToHand base shock p0) p0
    let g1 := proposeTargeted g0 p0 (handCardNamed g0 p0 "Shock").id (.player p1)
    let g2 := mustApply g1 p0 .pay
    let spId := g2.stack.back!.objectId
    let g3 := g2.createEffect (.layered (.objects #[spId]) (.control p1) .indefinite)
    (g3, spId)
  -- (i) Resolving stolen spell goes to P0's graveyard
  let (gRes0, _) := castAndStealShock ozMain
  let gRes1 := ozPassAll gRes0
  let resOk := ozInGraveyard gRes1 p0 "Shock" && !ozInGraveyard gRes1 p1 "Shock" && ozReplayOk gRes1
  -- (ii) Countered stolen spell goes to P0's graveyard
  let (gCnt0, spCnt) := castAndStealShock ozMain
  let gCnt1 := gCnt0.counterStackSpell spCnt (controller := some p1)
  let cntOk := ozInGraveyard gCnt1 p0 "Shock" && !ozInGraveyard gCnt1 p1 "Shock" && ozReplayOk gCnt1
  -- (iii) Bounced stolen spell (`.hand .you` cast by P1) goes to P0's hand
  let (gBnc0, spBnc) := castAndStealShock ozMain
  let gBnc0 := mustApply gBnc0 p0 .pass -- give P1 priority while Shock is on stack
  let gBnc1 := ozCastTargetSpell gBnc0 p1 ozBounceStackToYouSpell (.card spBnc)
  let bncOk := ozInHand gBnc1 p0 "Shock" && !ozInHand gBnc1 p1 "Shock" && ozReplayOk gBnc1
  -- (iv) Tucked stolen spell (`.library .you .top` cast by P1) goes to top of P0's library
  let (gTck0, spTck) := castAndStealShock ozMain
  let gTck0 := mustApply gTck0 p0 .pass
  let gTck1 := ozCastTargetSpell gTck0 p1 ozTuckStackToYouSpell (.card spTck)
  let p0TopName := ((gTck1.player p0).library.back?.map fun id => (gTck1.object! id).printed.name)
  let tckOk := p0TopName == some "Shock" && !ozInLibrary gTck1 p1 "Shock" && ozReplayOk gTck1
  -- (v) Buyback-paid stolen spell resolves into P0's hand (CR 702.27a + CR 400.3)
  let gBb0 := ozEveryColor (addToHand ozMain ozBuybackPingSpell p0) p0
  let gBb1 := mustApply gBb0 p0 (.cast (handCardNamed gBb0 p0 ozBuybackPingSpell.name).id)
  let gBb2 := mustApply gBb1 p0 .accept
  let gBb3 := mustApply gBb2 p0 (.target (.player p1))
  let gBb4 := mustApply gBb3 p0 .pay
  let bbSpId := gBb4.stack.back!.objectId
  let gBb5 := gBb4.createEffect (.layered (.objects #[bbSpId]) (.control p1) .indefinite)
  let gBb6 := ozPassAll gBb5
  let bbOk := ozInHand gBb6 p0 ozBuybackPingSpell.name && !ozInHand gBb6 p1 ozBuybackPingSpell.name && ozReplayOk gBb6
  resOk && cntOk && bncOk && tckOk && bbOk

/-! ### 4. CR 614.6 / CR 616.1 Replacement Interactions (Pre- & Post-Clamping) -/

-- 4a. Opponent-graveyard exile replacement (`Void Watcher` / *Leyline of the Void*):
--     Moving P0's stolen permanent toward `.graveyard ⟨1⟩` clamps to `.graveyard ⟨0⟩`
--     BEFORE evaluating replacements, so:
--     (i) P1's Void Watcher DOES exile P0's stolen permanent (since `.graveyard ⟨0⟩` is P1's opponent's graveyard);
--     (ii) P0's Void Watcher does NOT exile P0's stolen permanent (since `.graveyard ⟨0⟩` is P0's own graveyard).
#guard
  let p0 : PlayerId := ⟨0⟩
  let p1 : PlayerId := ⟨1⟩
  -- (i) P1 controls Void Watcher + P0's stolen creature
  let (gA0, _) := ozAddStolenPerm ozMain ozOppGraveyardExileEnchantment p1 p1
  let (gA0, cA) := ozAddStolenPerm gA0 (ozVanilla "Exiled By P1 Void") p0 p1
  let (gA1, _) := gA0.move cA (.graveyard p1) none (verb := some .put)
  let caseAOk :=
    ozInExile gA1 "Exiled By P1 Void" &&
    !ozInGraveyard gA1 p0 "Exiled By P1 Void" &&
    !ozInGraveyard gA1 p1 "Exiled By P1 Void" &&
    ozReplayOk gA1
  -- (ii) P0 controls Void Watcher; P1 controls P0's stolen creature
  let (gB0, _) := ozAddStolenPerm ozMain ozOppGraveyardExileEnchantment p0 p0
  let (gB0, cB) := ozAddStolenPerm gB0 (ozVanilla "Kept From P0 Void") p0 p1
  let (gB1, _) := gB0.move cB (.graveyard p1) none (verb := some .put)
  let caseBOk :=
    !ozInExile gB1 "Kept From P0 Void" &&
    ozInGraveyard gB1 p0 "Kept From P0 Void" &&
    !ozInGraveyard gB1 p1 "Kept From P0 Void" &&
    ozReplayOk gB1
  caseAOk && caseBOk

-- 4b. Self shuffle-into-library replacement (*Blightsteel Colossus* style) on a
--     stolen permanent shuffles into P0's library; competing replacements
--     (*Rest in Peace* + self-shuffle) pause cleanly and both choices respect CR 400.3.
#guard
  let p0 : PlayerId := ⟨0⟩
  let p1 : PlayerId := ⟨1⟩
  -- (i) Alone: moving P0's stolen Shuffling Colossus toward `.graveyard p1` shuffles into P0's library
  let (gS0, colId) := ozAddStolenPerm ozMain ozShuffleColossus p0 p1
  let p1LibBefore := (gS0.player p1).library
  let (gS1, _) := gS0.move colId (.graveyard p1) none (verb := some .put)
  let aloneOk :=
    ozInLibrary gS1 p0 "Shuffling Colossus" &&
    !ozInGraveyard gS1 p0 "Shuffling Colossus" &&
    !ozInGraveyard gS1 p1 "Shuffling Colossus" &&
    (gS1.player p1).library == p1LibBefore &&
    ozReplayOk gS1
  -- (ii) Competing with Rest in Peace: opens `Pending.chooseReplacement` for P1 (controller of affected object)
  let (gC0, _) := ozAddStolenPerm ozMain ozRestInPeaceCard p0 p0
  let (gC0, colId2) := ozAddStolenPerm gC0 ozShuffleColossus p0 p1
  let (gC1, _) := gC0.move colId2 (.graveyard p1) none (verb := some .put)
  let (pausedOk, chooser) := match gC1.pending with
    | .chooseReplacement ch choices => (choices.size == 2, ch)
    | _ => (false, p0)
  let gChoice0 := mustApply gC1 chooser (.chooseMode 0)
  let gChoice1 := mustApply gC1 chooser (.chooseMode 1)
  let oneExiledOneInP0Lib :=
    ((ozInExile gChoice0 "Shuffling Colossus" && ozInLibrary gChoice1 p0 "Shuffling Colossus") ||
     (ozInLibrary gChoice0 p0 "Shuffling Colossus" && ozInExile gChoice1 "Shuffling Colossus")) &&
    !ozInLibrary gChoice0 p1 "Shuffling Colossus" &&
    !ozInLibrary gChoice1 p1 "Shuffling Colossus" &&
    !ozInGraveyard gChoice0 p1 "Shuffling Colossus" &&
    !ozInGraveyard gChoice1 p1 "Shuffling Colossus"
  let agentOk := (Agent.choose gC1 chooser).isSome
  aloneOk && pausedOk && oneExiledOneInP0Lib && agentOk &&
    ozReplayOk gChoice0 && ozReplayOk gChoice1

/-! ### 5. Special Objects (Tokens, Face-Down, Melded, Mutated, Linked Exile) -/

-- 5a. Stolen token moved to `.hand p1`, `.library p1`, or `.graveyard p1` emits
--     `ZoneEvent.moved` into P0's corresponding zone before CR 704.5d SBA ceases it.
#guard
  let p0 : PlayerId := ⟨0⟩
  let p1 : PlayerId := ⟨1⟩
  let tokDef : CardDef := { ozVanilla "Stolen Token" with isToken := true }
  let movedIntoZone (g : Game) (targetZ : Zone) : Bool :=
    g.events.any fun ev =>
      match ev.change with
      | .rules (.zone (.moved before _ _ toZ _ _ _ _ _)) =>
        before.name == "Stolen Token" && toZ == targetZ
      | _ => false
  let (gH0, tH) := ozAddStolenPerm ozMain tokDef p0 p1
  let (gH1, _) := gH0.move tH (.hand p1) none (verb := some .returnToHand)
  let gH2 := gH1.checkSBA
  let (gL0, tL) := ozAddStolenPerm ozMain tokDef p0 p1
  let (gL1, _) := gL0.move tL (.library p1) none (verb := some .put) (libraryPosition := some .top)
  let gL2 := gL1.checkSBA
  let (gG0, tG) := ozAddStolenPerm ozMain tokDef p0 p1
  let (gG1, _) := gG0.move tG (.graveyard p1) none (verb := some .put)
  let gG2 := gG1.checkSBA
  movedIntoZone gH2 (.hand p0) && !movedIntoZone gH2 (.hand p1) && (gH2.player p0).hand.isEmpty &&
  movedIntoZone gL2 (.library p0) && !movedIntoZone gL2 (.library p1) &&
  movedIntoZone gG2 (.graveyard p0) && !movedIntoZone gG2 (.graveyard p1) &&
  ozReplayOk gH2 && ozReplayOk gL2 && ozReplayOk gG2

-- 5b. Stolen face-down manifested permanent bounced to `.hand p1` is revealed (CR 708.9)
--     and placed face up into P0's hand, leaving P1's hand untouched.
#guard
  let p0 : PlayerId := ⟨0⟩
  let p1 : PlayerId := ⟨1⟩
  let (g0, fdId) := ozAddStolenPerm ozMain (ozVanilla "Secret Bear") p0 p1 (faceDown := true)
  let p1HandBefore := (g0.player p1).hand
  let (g1, newId) := g0.move fdId (.hand p1) none (verb := some .returnToHand)
  let revealedOk := g1.events.any fun ev =>
    match ev.change with
    | .rules (.player (.revealed revP ids)) => revP == p0 && ids.contains newId
    | _ => false
  (g1.object! newId).zone == .hand p0 &&
  !(g1.object! newId).status.faceDown &&
  ozInHand g1 p0 "Secret Bear" &&
  (g1.player p1).hand == p1HandBefore &&
  revealedOk &&
  ozReplayOk g1

-- 5c. Stolen melded permanent (CR 713.8) bounced to `.hand p1` / tucked to `.library p1`
--     places both front-face cards into P0's hand / P0's library;
--     stolen mutated/merged permanent (CR 731.3) places all components into P0's hand;
--     `flushQueuedLinkedExile` returns P0's exiled card to P0's hand/graveyard.
#guard
  let p0 : PlayerId := ⟨0⟩
  let p1 : PlayerId := ⟨1⟩
  -- (i) Stolen melded permanent (both halves owned by P0, controlled by P1)
  let meldA := ozVanilla "Meld Half A"
  let meldB := ozVanilla "Meld Half B"
  let meldBack := ozVanilla "Melded Titan"
  let (gM0, meldObj) := ozMain.allocObject meldBack p0 .battlefield (some p0)
  let gM0 := gM0.changeObject meldObj.id (.meldCards (some (meldA, meldB)))
  let gM0 := gM0.createEffect (.layered (.objects #[meldObj.id]) (.control p1) .indefinite)
  let (gMHand, _) := gM0.move meldObj.id (.hand p1) none (verb := some .returnToHand)
  let (gMLibAsk, _) := gM0.move meldObj.id (.library p1) none (verb := some .put) (libraryPosition := some .top)
  let gMLib := mustApply gMLibAsk p0 (.chooseMode 0)
  let meldOk :=
    ozInHand gMHand p0 "Meld Half A" && ozInHand gMHand p0 "Meld Half B" &&
    !ozInHand gMHand p1 "Meld Half A" && !ozInHand gMHand p1 "Meld Half B" &&
    ozInLibrary gMLib p0 "Meld Half A" && ozInLibrary gMLib p0 "Meld Half B" &&
    !ozInLibrary gMLib p1 "Meld Half A" && !ozInLibrary gMLib p1 "Meld Half B" &&
    ozReplayOk gMHand && ozReplayOk gMLib
  -- (ii) Stolen mutated/merged permanent (top + under component both owned by P0, controlled by P1)
  let mutTop := ozVanilla "Mutate Top"
  let mutUnder := ozVanilla "Mutate Under"
  let (gMu0, mutObj) := ozMain.allocObject mutTop p0 .battlefield (some p0)
  let gMu0 := gMu0.changeObject mutObj.id (.mergedUnder #[{ card := mutUnder, owner := p0 }])
  let gMu0 := gMu0.createEffect (.layered (.objects #[mutObj.id]) (.control p1) .indefinite)
  let (gMu1, _) := gMu0.move mutObj.id (.hand p1) none (verb := some .returnToHand)
  let mutateOk :=
    ozInHand gMu1 p0 "Mutate Top" && ozInHand gMu1 p0 "Mutate Under" &&
    !ozInHand gMu1 p1 "Mutate Top" && !ozInHand gMu1 p1 "Mutate Under" &&
    ozReplayOk gMu1
  -- (iii) `flushQueuedLinkedExile` returning P0's card with `returnToZone := some (.hand p1)` / `some (.graveyard p1)`
  let (gL0, exH) := ozMain.allocObject (ozVanilla "Linked Hand") p0 .exile none
  let (gL0, exG) := gL0.allocObject (ozVanilla "Linked Gy") p0 .exile none
  let gL0 := gL0.changeObject exH.id (.returnToZone (some (.hand p1)))
  let gL0 := gL0.changeObject exG.id (.returnToZone (some (.graveyard p1)))
  let gL1 := { gL0 with queuedLinkedExile := #[exH.id, exG.id] }.flushQueuedLinkedExile
  let linkedOk :=
    ozInHand gL1 p0 "Linked Hand" && !ozInHand gL1 p1 "Linked Hand" &&
    ozInGraveyard gL1 p0 "Linked Gy" && !ozInGraveyard gL1 p1 "Linked Gy"
  meldOk && mutateOk && linkedOk

/-! ### 6. Multiplayer (3-Player FFA & Two-Headed Giant CR 810.5) -/

-- 6a. 3-player FFA: P0 owns creature, P1 controls it, P2 bounces (`.hand .you`),
--     tucks (`.library .you .top`), and destroys it → all go to P0's zones,
--     leaving both P1 and P2 completely untouched.
#guard
  let p0 : PlayerId := ⟨0⟩
  let p1 : PlayerId := ⟨1⟩
  let p2 : PlayerId := ⟨2⟩
  let base3 := emptyHand (emptyHand (emptyHand miniThreePlayer p0) p1) p2
  let (g0, c1) := ozAddStolenPerm base3 (ozVanilla "FFA Bounced") p0 p1
  let (g0, c2) := ozAddStolenPerm g0 (ozVanilla "FFA Tucked") p0 p1
  let (g0, c3) := ozAddStolenPerm g0 (ozVanilla "FFA Destroyed") p0 p1
  let p1LibBefore := (g0.player p1).library
  let p2LibBefore := (g0.player p2).library
  -- Pass priority from P0 -> P1 -> P2
  let g0 := mustApply (mustApply g0 p0 .pass) p1 .pass
  let g1 := ozCastTargetSpell g0 p2 ozBounceToYouSpell (.permanent c1)
  let g1 := mustApply (mustApply g1 p0 .pass) p1 .pass
  let g2 := ozCastTargetSpell g1 p2 (ozTuckToYouSpell .top) (.permanent c2)
  let g3 := g2.destroyPermanent (g2.object! c3)
  ozInHand g3 p0 "FFA Bounced" && !ozInHand g3 p1 "FFA Bounced" && !ozInHand g3 p2 "FFA Bounced" &&
  ozInLibrary g3 p0 "FFA Tucked" && (g3.player p1).library == p1LibBefore && (g3.player p2).library == p2LibBefore &&
  ozInGraveyard g3 p0 "FFA Destroyed" && !ozInGraveyard g3 p1 "FFA Destroyed" && !ozInGraveyard g3 p2 "FFA Destroyed" &&
  ozReplayOk g3

-- 6b. Two-Headed Giant (CR 810.5): P0 owns creature, TEAMMATE P1 controls it →
--     bounced (`.hand .you`), tucked (`.library .you .top`), and destroyed
--     still go to P0's hand/library/graveyard, NEVER teammate P1's.
#guard
  let p0 : PlayerId := ⟨0⟩
  let p1 : PlayerId := ⟨1⟩
  let base2h := emptyHand (emptyHand miniTwoHeadedGiant p0) p1
  let (g0, c1) := ozAddStolenPerm base2h (ozVanilla "2HG Bounced") p0 p1
  let (g0, c2) := ozAddStolenPerm g0 (ozVanilla "2HG Tucked") p0 p1
  let (g0, c3) := ozAddStolenPerm g0 (ozVanilla "2HG Destroyed") p0 p1
  let p1LibBefore := (g0.player p1).library
  -- In 2HG, P0 and P1 share the active team; cast spells from P1's hand (passing from P0 if needed)
  let g0 := if g0.actor == some p0 then mustApply g0 p0 .pass else g0
  let g1 := ozCastTargetSpell g0 p1 ozBounceToYouSpell (.permanent c1)
  let g1 := if g1.actor == some p0 then mustApply g1 p0 .pass else g1
  let g2 := ozCastTargetSpell g1 p1 (ozTuckToYouSpell .top) (.permanent c2)
  let g3 := g2.destroyPermanent (g2.object! c3)
  ozInHand g3 p0 "2HG Bounced" && !ozInHand g3 p1 "2HG Bounced" &&
  ozInLibrary g3 p0 "2HG Tucked" && (g3.player p1).library == p1LibBefore &&
  ozInGraveyard g3 p0 "2HG Destroyed" && !ozInGraveyard g3 p1 "2HG Destroyed" &&
  ozReplayOk g3

-- 6c. Inspect helpers `stepTakeOnePerCardType` and `stepTakeOnePerExactColorPair`:
--     P0 (`Chandra`) takes P1-owned cards with `.hand (.player .you)` or `.library (.player .you) .top false`:
--     each card enters P1's (`Nissa`'s) corresponding zone AND the log names `Nissa`'s hand/library
--     (while taking P0's own cards still logs `"their hand"` / `"their library"`).
#guard
  let p0 : PlayerId := ⟨0⟩
  let p1 : PlayerId := ⟨1⟩
  let cause : EventCause := .gameRule .spellCast
  let wuCard (name : String) : CardDef :=
    { ozVanilla name with manaCost := ManaCost.ofColors [.white, .blue] }
  let oppHandCard := wuCard "Opp Revealed"
  let oppLibCard := wuCard "Opp Lib"
  let ownHandCard := wuCard "Own Revealed"
  let ownLibCard := wuCard "Own Lib"
  let (g0, o1) := ozMain.allocObject oppHandCard p1 (.library p1) none
  let (g0, o2) := g0.allocObject oppLibCard p1 (.library p1) none
  let (g0, o3) := g0.allocObject ownHandCard p0 (.library p0) none
  let (g0, o4) := g0.allocObject ownLibCard p0 (.library p0) none
  let p0Nm := g0.playerName p0
  let p1Nm := g0.playerName p1
  -- (i) `stepTakeOnePerCardType`
  let gCtHand := g0.stepTakeOnePerCardType p0 #[] #[o1.id, o3.id] #[o1.id, o3.id]
    (.hand (.player .you)) .leaveInPlace cause
  let gCtLib := g0.stepTakeOnePerCardType p0 #[] #[o2.id, o4.id] #[o2.id, o4.id]
    (.library (.player .you) .top false) .leaveInPlace cause
  let ctOk :=
    ozInHand gCtHand p1 "Opp Revealed" && !ozInHand gCtHand p0 "Opp Revealed" &&
    ozInHand gCtHand p0 "Own Revealed" && !ozInHand gCtHand p1 "Own Revealed" &&
    gCtHand.log.contains s!"{p0Nm} puts Opp Revealed into {p1Nm}'s hand" &&
    !gCtHand.log.contains s!"{p0Nm} puts Opp Revealed into their hand" &&
    gCtHand.log.contains s!"{p0Nm} puts Own Revealed into their hand" &&
    ozInLibrary gCtLib p1 "Opp Lib" && !ozInLibrary gCtLib p0 "Opp Lib" &&
    ozInLibrary gCtLib p0 "Own Lib" && !ozInLibrary gCtLib p1 "Own Lib" &&
    gCtLib.log.contains s!"{p0Nm} puts Opp Lib into {p1Nm}'s library" &&
    gCtLib.log.contains s!"{p0Nm} puts Own Lib into their library" &&
    ozReplayOk gCtHand && ozReplayOk gCtLib
  -- (ii) `stepTakeOnePerExactColorPair` (both auto-take on single pair and direct move phase)
  let gCpHand := g0.stepTakeOnePerExactColorPair p0 #[(.white, .blue)] #[o1.id] #[]
    (.hand (.player .you)) .leaveInPlace cause
  let gCpLib := g0.stepTakeOnePerExactColorPair p0 #[(.white, .blue)] #[o2.id] #[]
    (.library (.player .you) .top false) .leaveInPlace cause
  let gCpOwn := g0.stepTakeOnePerExactColorPair p0 #[(.white, .blue)] #[o3.id] #[]
    (.hand (.player .you)) .leaveInPlace cause
  let cpOk :=
    ozInHand gCpHand p1 "Opp Revealed" && !ozInHand gCpHand p0 "Opp Revealed" &&
    gCpHand.log.contains s!"{p0Nm} puts Opp Revealed into {p1Nm}'s hand" &&
    !gCpHand.log.contains s!"{p0Nm} puts Opp Revealed into their hand" &&
    ozInLibrary gCpLib p1 "Opp Lib" && !ozInLibrary gCpLib p0 "Opp Lib" &&
    gCpLib.log.contains s!"{p0Nm} puts Opp Lib into {p1Nm}'s library" &&
    ozInHand gCpOwn p0 "Own Revealed" &&
    gCpOwn.log.contains s!"{p0Nm} puts Own Revealed into their hand" &&
    ozReplayOk gCpHand && ozReplayOk gCpLib && ozReplayOk gCpOwn
  ctOk && cpOk

-- 6d. Pause-safe mixed-owner `moveIdsInOrder` / `moveIdsInOrderLoop` (CR 400.3 / 401.4 / 616.1):
--     (i) P0-owned `Mix A` & `Mix C` in exile, P0-owned `Mix B` on stack with two competing
--         `exileInsteadOfStackLeave` replacements; `moveIdsInOrder #[A, B, C] (.library p1)`
--         places A on bottom of P0's library, pauses on B carrying `extraPlaced = #[(p0, 1)]`,
--         and after choosing a replacement (exiling B) places C above A so P0's bottom is `[Mix A, Mix C]`,
--         matching the unpaused `#[A, C]` control.
--     (ii) Resuming `moveIdsInOrderLoop` when a paused P0-owned card DID arrive in `.library p0`
--          bumps P0's per-owner offset (not P1's `placedCount`), so subsequent P0-owned `Mix C`
--          sits above `[Mix A, Mix B]` while P1-owned `Mix D1` lands at index 0 (`.bottom`) of P1's library!
#guard
  let p0 : PlayerId := ⟨0⟩
  let p1 : PlayerId := ⟨1⟩
  let cause : EventCause := .gameRule .spellCast
  let (g0, oA) := ozMain.allocObject (ozVanilla "Mix A") p0 .exile none
  let (g0, oB) := g0.allocObject (ozVanilla "Mix B") p0 .stack (some p0)
  let (g0, oC) := g0.allocObject (ozVanilla "Mix C") p0 .exile none
  let (g0, oD1) := g0.allocObject (ozVanilla "Mix D1") p1 .exile none
  let p1LibBefore := (g0.player p1).library
  -- Unpaused control: `#[A, C]` into `.library p1` puts `[Mix A, Mix C]` at bottom of P0's library
  let gCtrl := g0.moveIdsInOrder #[oA.id, oC.id] (.library p1) (cause := some cause) (log := "ordered")
  let ctrlBottomOk :=
    ((gCtrl.player p0).library[0]?.map fun id => (gCtrl.object! id).printed.name) == some "Mix A" &&
    ((gCtrl.player p0).library[1]?.map fun id => (gCtrl.object! id).printed.name) == some "Mix C"
  -- Competing replacements on `oB`:
  let ridA : ReplacementId := { kind := .flashbackExile, object := some oB.id }
  let ridB : ReplacementId := { kind := .beamMeUpExile, object := some oB.id }
  let gRepl0 :=
    (g0.createEffect (.replacement {
        id := ridA, source := some oB.id, controller := some p0, affectedPlayer := p0,
        kind := .exileInsteadOfStackLeave (some oB.id) }) (cause := some cause)).createEffect
      (.replacement {
        id := ridB, source := some oB.id, controller := some p0, affectedPlayer := p0,
        kind := .exileInsteadOfStackLeave (some oB.id) }) (cause := some cause)
  let gPaused := gRepl0.moveIdsInOrder #[oA.id, oB.id, oC.id] (.library p1)
    (cause := some cause) (log := "ordered")
  let pausedOk := match gPaused.pending with
    | .chooseReplacement ch cs => ch == p0 && cs.contains ridA && cs.contains ridB
    | _ => false
  let gResumed := mustApply gPaused p0 (.chooseReplacement ridA)
  let pauseOrderOk :=
    pausedOk &&
    gResumed.pending == .none &&
    ozInExile gResumed "Mix B" &&
    ((gResumed.player p0).library[0]?.map fun id => (gResumed.object! id).printed.name) == some "Mix A" &&
    ((gResumed.player p0).library[1]?.map fun id => (gResumed.object! id).printed.name) == some "Mix C" &&
    (gResumed.player p1).library == p1LibBefore &&
    gResumed.log.contains "ordered" &&
    ozReplayOk gResumed
  -- (ii) Simulate resuming after paused P0-owned `oB` arrived in `.library p0` following `oA`:
  let (gPre, _) := g0.move oA.id (.library p0) none (libraryPosition := some .bottom) (cause := some cause)
  let libSzAfterA := (gPre.player p0).library.size
  let (gPre, _) := gPre.move oB.id (.library p0) none
    (libraryPosition := some (.fromTop (libSzAfterA - 1))) (cause := some cause)
  let gResumedArrived := gPre.moveIdsInOrderLoop #[oC.id, oD1.id] (.library p1) "ordered-arrived"
    (some cause) 0 (some (oB.id, .library p0)) #[(p0, 1)]
  let arrivedOrderOk :=
    ((gResumedArrived.player p0).library[0]?.map fun id => (gResumedArrived.object! id).printed.name) == some "Mix A" &&
    ((gResumedArrived.player p0).library[1]?.map fun id => (gResumedArrived.object! id).printed.name) == some "Mix B" &&
    ((gResumedArrived.player p0).library[2]?.map fun id => (gResumedArrived.object! id).printed.name) == some "Mix C" &&
    ((gResumedArrived.player p1).library[0]?.map fun id => (gResumedArrived.object! id).printed.name) == some "Mix D1" &&
    gResumedArrived.log.contains "ordered-arrived" &&
    ozReplayOk gResumedArrived
  ctrlBottomOk && pauseOrderOk && arrivedOrderOk

end Mtg.Engine.Tests.OwnerZone
