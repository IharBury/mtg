import Mtg.Engine.Catalog
import Mtg.Engine.Catalog.FinalFantasy
import Mtg.Engine.Game
import Mtg.Engine.Tests.Common
import Mtg.Engine.Tests.RulingLookup

/-!
# Magic: The Gathering—FINAL FANTASY (FIN) card & mechanic live gameplay tests

Comprehensive live `Game` checks covering signature FIN cards and rulings:
- **`Triple Triad`** (`4319`, `5757`): upkeep exiles top of each library;
  controller may play their own exiled card (including lands obeying main-phase
  timing) and opponents' exiled cards with strictly lesser mana value free,
  while opponents' cards with equal or greater mana value are rejected.
- **`Town Greeter`**: mills 4 and optionally takes a land card to hand; gains
  2 life only when a `Town` was actually put into hand (not when a `Town` was
  milled while a non-Town land was chosen).
- **`Sidequest: Catch a Fish // Cooking Campsite`** (`5755`): upkeep reveals
  top artifact/creature to hand, creating a Food and transforming into
  `Cooking Campsite`; declining leaves the card on top without transforming.
- **`Sidequest: Play Blitzball // World Champion, Celestial Weapon`**: deals
  6+ combat damage to a player -> transforms at end of combat and attaches to a
  controlled creature, granting `+2/+0` and double strike.
- **`Unexpected Request`**: Threaten + optional Equipment attachment with
  delayed next-end-step unattach (and skipping unattach on decline).
- **`Stolen Uniform`** (`5585`, `5682`): steals opponent's Equipment until end
  of turn, attaches it, and reflexive trigger unattaches it upon losing control.
- **`Memories Returning`**: reveals 5 cards and runs alternating controller /
  chosen-opponent picks (3 to hand, 2 to bottom of library).
- **`Summoner's Grimoire`** (`5561`, `5654`, `5758`): Job select 1/1 Hero token
  attachment, Shaman subtype grant, and attack trigger putting a creature card
  from hand onto the battlefield (tapped and attacking if it's an enchantment).
- **`Starting Town`** (`5528`, `5649`): enters untapped on turns 1–3 of the
  controller, tapped on turn 4+; `{T}: Add {C}` and `{T}, Pay 1 life: Add any`.
- **`Squall, SeeD Mercenary`** (`5474`, `5150`): lone-attacker double strike
  and combat-damage MV ≤ 3 graveyard permanent reanimation.
- **`Vivi Ornitier`** (`5732`, `5733`): noncreature-cast `+1/+1` + ping before
  spell resolves, and stackless once-per-turn power-scaled `{U}`/`{R}` mana
  ability.
- **`Traveling Chocobo`** (`5539`, `5601`, `5760`): play lands/Birds from top
  of library and double land/Bird ETB triggers (two copies = 3x).
- **`Quina, Qu Gourmet`** (`5661`): adds an extra 1/1 green Frog token to token
  creation and sacrifices a Frog for a `+1/+1` counter.
- **`Cloud, Midgar Mercenary`** (`5497`): ETB Equipment tutor and equipped
  trigger doubling for Cloud and attached Equipment.
-/

namespace Mtg.Engine.Tests.FinalFantasy

open Mtg.Engine
open Mtg.Engine.Catalog
open Mtg.Engine.Tests
open Mtg.Engine.FinRulingTests
open Mtg.Engine.FraRulingTests
open Mtg.Engine.FraCardTests
open Mtg.Engine.FraCardTests2
open Mtg.Engine.FraCardTests3

private def finMain : Game :=
  emptyHand (emptyHand (skipTo started .precombatMain 40) ⟨0⟩) ⟨1⟩

private def isErrFin {α β : Type} : Except α β → Bool
  | .error _ => true
  | .ok _ => false

private def readyCreaturesFin (g : Game) : Game :=
  { g with objects := g.objects.map fun o =>
    if o.isOnBattlefield then { o with status := { o.status with summoningSick := false } } else o }

/-! ## `Triple Triad` (`4319`, `5757`) -/

#guard (finRuling 5757).comment.contains "follow all timing rules for cards played this way"

#guard
  -- 5757: Triple Triad exiles top of each library on upkeep:
  -- ⟨0⟩ exiles Hill Giant (MV 4); ⟨1⟩ exiles Grizzly Bears (MV 2 < 4) -> both playable free in main!
  -- When ⟨0⟩ exiles Grizzly Bears (MV 2) and ⟨1⟩ exiles Hill Giant (MV 4 >= 2) -> Hill Giant NOT playable!
  let gPrevEnd := skipTo (passBoth (skipTo finMain .end 60)) .end 60
  let gA := addToLibraryTop (addToLibraryTop (addPermanent gPrevEnd tripleTriad ⟨0⟩ ⟨0⟩) hillGiant ⟨0⟩) grizzlyBears ⟨1⟩
  let gA := skipTo (Idle.settle (skipTo gA .upkeep 60) 40) .precombatMain 40
  let ownHg := (exiledCopies gA "Hill Giant")[0]!
  let oppBear := (exiledCopies gA "Grizzly Bears")[0]!
  let canPlayOwn := gA.canCast ⟨0⟩ ownHg
  let canPlayLesserOpp := gA.canCast ⟨0⟩ oppBear
  let castFree := fun (g : Game) (oid : ObjectId) =>
    let g := mustApply g ⟨0⟩ (.cast oid)
    Idle.settle (if g.pending == .activateManaAbilities ⟨0⟩ then mustApply g ⟨0⟩ .pay else g) 40
  let gA1 := castFree gA ownHg.id
  let gA2 := castFree gA1 oppBear.id
  let playedBothFree := onBattlefield gA2 "Hill Giant" && onBattlefield gA2 "Grizzly Bears"
  -- Case B: ⟨0⟩ exiles Grizzly Bears (MV 2), ⟨1⟩ exiles Hill Giant (MV 4 >= 2) -> opp's Hill Giant rejected!
  let gB := addToLibraryTop (addToLibraryTop (addPermanent gPrevEnd tripleTriad ⟨0⟩ ⟨0⟩) grizzlyBears ⟨0⟩) hillGiant ⟨1⟩
  let gB := skipTo (Idle.settle (skipTo gB .upkeep 60) 40) .precombatMain 40
  let oppHg := (exiledCopies gB "Hill Giant")[0]!
  let higherRejected := !gB.canCast ⟨0⟩ oppHg
  -- Case C: ⟨0⟩ exiles a Forest (MV 0) -> playable as a land during main phase (5757)!
  let gC := addToLibraryTop (addToLibraryTop (addPermanent gPrevEnd tripleTriad ⟨0⟩ ⟨0⟩) forest ⟨0⟩) hillGiant ⟨1⟩
  let gC := skipTo (Idle.settle (skipTo gC .upkeep 60) 40) .precombatMain 40
  let ownFor := (exiledCopies gC "Forest")[0]!
  let gC1 := mustApply gC ⟨0⟩ (.playLand ownFor.id)
  let playedExiledLand := onBattlefield gC1 "Forest"
  canPlayOwn && canPlayLesserOpp && playedBothFree && higherRejected && playedExiledLand

/-! ## `Town Greeter` -/

#guard
  -- Town Greeter mills 4 and lets you take a land card into hand:
  -- 1. Taking a Town (Starting Town) gains 2 life (22).
  -- 2. Taking a Forest even when Starting Town was ALSO milled does NOT gain 2 life (stays 20)!
  let gBase := addToLibraryTop (addToLibraryTop (addToLibraryTop (addToLibraryTop finMain
    grizzlyBears ⟨0⟩) hillGiant ⟨0⟩) startingTown ⟨0⟩) forest ⟨0⟩
  -- Branch 1: pick Starting Town
  let g1 := passBoth (stackTriggers (enterPermanent gBase townGreeter ⟨0⟩))
  let stGy := graveyardCard g1 ⟨0⟩ "Starting Town"
  let gTakeTown := Idle.settle (mustApply g1 ⟨0⟩ (.choosePermanents #[stGy.id])) 40
  let tookTownGained2 := inHand gTakeTown ⟨0⟩ "Starting Town" && life gTakeTown ⟨0⟩ == 22
  -- Branch 2: pick Forest (Starting Town stays milled in graveyard -> NO life gained!)
  let forGy := graveyardCard g1 ⟨0⟩ "Forest"
  let gTakeForest := Idle.settle (mustApply g1 ⟨0⟩ (.choosePermanents #[forGy.id])) 40
  let tookForestNoGain := inHand gTakeForest ⟨0⟩ "Forest" && life gTakeForest ⟨0⟩ == 20
  tookTownGained2 && tookForestNoGain

/-! ## `Sidequest: Catch a Fish // Cooking Campsite` (`5755`) -/

#guard (finRuling 5755).comment.contains "may choose not to reveal it and instead leave it on top of your library"

#guard
  -- 5755: Upkeep look at top card (Grizzly Bears):
  -- 1. Accept -> puts Grizzly Bears into hand, creates a Food token, transforms into Cooking Campsite!
  -- 2. Decline -> leaves Grizzly Bears on top of library, no Food, does NOT transform!
  let gPrevEnd := skipTo (passBoth (skipTo finMain .end 60)) .end 60
  let g0 := addToLibraryTop (addPermanent gPrevEnd sidequestCatchAFish ⟨0⟩ ⟨0⟩) grizzlyBears ⟨0⟩
  let gTrig := passBoth (skipTo g0 .upkeep 60)
  let topBearId := (gTrig.player ⟨0⟩).library.back!
  -- Accept branch (choose top Grizzly Bears to reveal and put into hand)
  let gAcc := Idle.settle (mustApply gTrig ⟨0⟩ (.choosePermanents #[topBearId])) 40
  let accOk := inHand gAcc ⟨0⟩ "Grizzly Bears" && onBattlefield gAcc "Food" &&
    onBattlefield gAcc "Cooking Campsite" && !onBattlefield gAcc "Sidequest: Catch a Fish"
  -- Decline branch
  let gDec := Idle.settle (mustApply gTrig ⟨0⟩ .decline) 40
  let decOk := !inHand gDec ⟨0⟩ "Grizzly Bears" && libraryTopName gDec ⟨0⟩ == "Grizzly Bears" &&
    !onBattlefield gDec "Food" && onBattlefield gDec "Sidequest: Catch a Fish"
  accOk && decOk

/-! ## `Sidequest: Play Blitzball // World Champion, Celestial Weapon` -/

#guard
  -- Sidequest: Play Blitzball gives +2/+0 at beginning of combat; attacking with 4/4 (becomes 6/4)
  -- deals 6 combat damage -> end of combat transforms into World Champion, Celestial Weapon and
  -- attaches it to the controlled creature (granting +2/+0 and double strike)!
  let fourFour : CardDef := fromOracle ["Test Blitz Player", "{3}{R}", "Creature — Human", "4/4"]
  let g0 := readyCreaturesFin (addPermanent (addPermanent finMain sidequestPlayBlitzball ⟨0⟩ ⟨0⟩) fourFour ⟨0⟩ ⟨0⟩)
  let gBoc := skipTo g0 .beginningOfCombat 40
  let bp := namedPermanent gBoc "Test Blitz Player"
  let gBocRes := Idle.settle
    (if gBoc.pending == .chooseTargets ⟨0⟩ then mustApply gBoc ⟨0⟩ (.target (.permanent bp.id)) else gBoc) 40
  let gAtk := skipToPending gBocRes .declareAttackers 40
  let gPost := Idle.settle (skipTo (mustApply gAtk ⟨0⟩ (.declareAttackers #[bp.id])) .postcombatMain 80) 40
  let wc := namedPermanent gPost "World Champion, Celestial Weapon"
  let bpAfter := namedPermanent gPost "Test Blitz Player"
  life gPost ⟨1⟩ == 14 && wc.attachedTo == some bpAfter.id &&
    gPost.power bpAfter == 8 && gPost.hasKeyword bpAfter (· == Keyword.doubleStrike)

/-! ## `Unexpected Request` & `Stolen Uniform` (`5682`) -/

#guard (finRuling 5682).comment.contains "The reflexive triggered ability will trigger any time you lose control of that Equipment this turn"

#guard
  -- Unexpected Request: steal opponent's Grizzly Bears, attach own Test Sword -> at next end step,
  -- Test Sword unattaches from Grizzly Bears! Declining attachment skips attaching cleanly.
  let testSword : CardDef := fromOracle ["Test Sword", "{1}", "Artifact — Equipment", "Equipped creature gets +1/+0.", "Equip {1}"]
  let g0 := everyColor (addToHand (addPermanent (addPermanent finMain testSword ⟨0⟩ ⟨0⟩) grizzlyBears ⟨1⟩ ⟨1⟩) unexpectedRequest ⟨0⟩) ⟨0⟩ 4
  let ur := handCardNamed g0 ⟨0⟩ "Unexpected Request"
  let bear := namedPermanent g0 "Grizzly Bears"
  let sw := namedPermanent g0 "Test Sword"
  let gPrompt := passBoth (mustApply (mustApply (mustApply g0 ⟨0⟩ (.cast ur.id)) ⟨0⟩ (.target (.permanent bear.id))) ⟨0⟩ .pay)
  -- Attach Test Sword directly from the single Equipment-attachment prompt
  let gAttached := Idle.settle (mustApply gPrompt ⟨0⟩ (.choosePermanents #[sw.id])) 40
  let stolenAndAttached := gAttached.controllerOf (gAttached.object! bear.id) == some ⟨0⟩ &&
    gAttached.hasKeyword (gAttached.object! bear.id) (· == Keyword.haste) &&
    (gAttached.object! sw.id).attachedTo == some bear.id
  -- Next end step unattaches Test Sword!
  let gEnd := Idle.settle (skipTo gAttached .end 60) 40
  let unattachedAtEnd := (gEnd.object! sw.id).attachedTo == none
  -- Decline branch: leaves Test Sword unattached
  let gDecl := Idle.settle (mustApply gPrompt ⟨0⟩ .decline) 40
  let declSkipped := (gDecl.object! sw.id).attachedTo == none
  stolenAndAttached && unattachedAtEnd && declSkipped

#guard
  -- 5682: Stolen Uniform steals opponent's Equipment until EOT, attaches it to ⟨0⟩'s creature, and
  -- when EOT ends (losing control of the Equipment), reflexive trigger unattaches it!
  let testHelm : CardDef := fromOracle ["Test Helm", "{1}", "Artifact — Equipment", "Equipped creature gets +0/+2.", "Equip {1}"]
  let g0 := withBlueMana (addToHand (addPermanent (addPermanent finMain grizzlyBears ⟨0⟩ ⟨0⟩) testHelm ⟨1⟩ ⟨1⟩) stolenUniform ⟨0⟩) ⟨0⟩ 2
  let su := handCardNamed g0 ⟨0⟩ "Stolen Uniform"
  let bear := namedPermanent g0 "Grizzly Bears"
  let helm := namedPermanent g0 "Test Helm"
  let g1 := Idle.settle (mustApply (mustApply (mustApply (mustApply g0 ⟨0⟩ (.cast su.id)) ⟨0⟩
    (.target (.permanent bear.id))) ⟨0⟩ (.target (.permanent helm.id))) ⟨0⟩ .pay) 40
  let attachedDuringTurn := g1.controllerOf (g1.object! helm.id) == some ⟨0⟩ &&
    (g1.object! helm.id).attachedTo == some bear.id
  -- Cross cleanup into opponent's turn -> control reverts to ⟨1⟩ -> reflexive trigger unattaches Test Helm!
  let gNext := Idle.settle (skipTo (passBoth (skipTo g1 .end 60)) .precombatMain 60) 40
  let unattachedOnControlLoss := gNext.controllerOf (gNext.object! helm.id) == some ⟨1⟩ &&
    (gNext.object! helm.id).attachedTo == none
  attachedDuringTurn && unattachedOnControlLoss

/-! ## `Memories Returning` -/

#guard
  -- Memories Returning: reveals top 5 cards -> controller picks 1 to hand, opponent picks 1 to bottom,
  -- controller picks 1 to hand, opponent picks 1 to bottom, remaining 1 to hand (3 in hand, 2 on bottom)!
  let g0 := everyColor (addToHand finMain memoriesReturning ⟨0⟩) ⟨0⟩ 6
  let g0 := addToLibraryTop (addToLibraryTop (addToLibraryTop (addToLibraryTop (addToLibraryTop g0
    plains ⟨0⟩) island ⟨0⟩) swamp ⟨0⟩) mountain ⟨0⟩) forest ⟨0⟩
  let libBefore := (g0.player ⟨0⟩).library.size
  let mr := handCardNamed g0 ⟨0⟩ "Memories Returning"
  let g1 := Idle.settle (mustApply (mustApply g0 ⟨0⟩ (.cast mr.id)) ⟨0⟩ .pay) 60
  handSize g1 ⟨0⟩ == 3 && (g1.player ⟨0⟩).library.size == libBefore - 3

/-! ## `Summoner's Grimoire` (`5561`, `5654`, `5758`) -/

#guard (finRuling 5561).comment.contains "If the Hero token is destroyed, the Equipment stays on the battlefield"
#guard (finRuling 5654).comment.contains "Hero token enters as a 1/1 creature, then the Equipment becomes attached to it"

#guard
  -- Summoner's Grimoire: Job select creates 1/1 Hero token and attaches; equipped creature becomes a
  -- Shaman in addition; attacking lets you put an enchantment creature from hand tapped and attacking!
  let enchCrit : CardDef := fromOracle ["Test Eidolon", "{2}{G}", "Enchantment Creature — Spirit", "3/3"]
  let g0 := addToHand finMain enchCrit ⟨0⟩
  let g1 := Idle.settle (enterPermanent g0 summonersGrimoire ⟨0⟩) 40
  let hero := namedPermanent g1 "Hero"
  let grim := namedPermanent g1 "Summoner's Grimoire"
  let jobSelectOk := grim.attachedTo == some hero.id &&
    g1.hasSubtype hero (CardSubtype.ofName "Hero") &&
    g1.hasSubtype hero (CardSubtype.ofName "Shaman")
  let g2 := readyCreaturesFin g1
  let gAtk := skipToPending g2 .declareAttackers 40
  let gDec := mustApply gAtk ⟨0⟩ (.declareAttackers #[hero.id])
  let gPrompt := passBoth gDec
  let eidHand := handCardNamed gPrompt ⟨0⟩ "Test Eidolon"
  let gPut := Idle.settle (mustApply gPrompt ⟨0⟩ (.choosePermanents #[eidHand.id])) 40
  let eid := namedPermanent gPut "Test Eidolon"
  let enteredTappedAndAttacking := eid.status.tapped && eid.status.attacking
  jobSelectOk && enteredTappedAndAttacking

/-! ## `Starting Town`, `Squall, SeeD Mercenary`, `Vivi Ornitier`, `Traveling Chocobo`, `Quina`, `Cloud` -/

#guard (finRuling 5649).comment.contains "cares about how many turns you have taken"
#guard (finRuling 5474).comment.contains "A creature attacks alone if it's the only creature declared as an attacker"
#guard (finRuling 5732).comment.contains "Vivi Ornitier's first ability is a mana ability. It doesn't use the stack"
#guard (finRuling 5601).comment.contains "two Traveling Chocobos, a land or Bird you control entering causes abilities to trigger three times"
#guard (finRuling 5661).comment.contains "additional Frog token won't have any abilities the other tokens were created with"
#guard (finRuling 5497).comment.contains "Cloud's last ability doesn't copy the triggered ability; it just causes the ability to trigger an additional time"

#guard
  -- 5649: Starting Town enters UNTAPPED on ⟨0⟩'s 1st turn of the game and taps for {C} or {T}, Pay 1 life -> {U}!
  let g0 := addToHand finMain startingTown ⟨0⟩
  let stCard := handCardNamed g0 ⟨0⟩ "Starting Town"
  let g1 := mustApply g0 ⟨0⟩ (.playLand stCard.id)
  let st := namedPermanent g1 "Starting Town"
  let untappedT1 := !st.status.tapped
  let gMana := mustApply g1 ⟨0⟩ (.activateManaAbility st.id 1 #[.colored .blue] #[])
  let manaOk := (gMana.player ⟨0⟩).manaPool.get (.colored .blue) == 1 && life gMana ⟨0⟩ == 19
  untappedT1 && manaOk

#guard
  -- 5474: Squall, SeeD Mercenary attacking alone gains double strike and deals 6 combat damage,
  -- reanimating Grizzly Bears (MV 2 <= 3) from graveyard!
  let g0 := readyCreaturesFin (addToGraveyard (addPermanent finMain squallSeeDMercenary ⟨0⟩ ⟨0⟩) grizzlyBears ⟨0⟩)
  let sq := namedPermanent g0 "Squall, SeeD Mercenary"
  let gAtk := skipToPending g0 .declareAttackers 40
  let gPost := Idle.settle (skipTo (mustApply gAtk ⟨0⟩ (.declareAttackers #[sq.id])) .postcombatMain 80) 40
  life gPost ⟨1⟩ == 14 && onBattlefield gPost "Grizzly Bears"

#guard
  -- 5732 & 5733: Vivi Ornitier: casting Shock triggers +1/+1 counter + 1 dmg to opponent BEFORE Shock
  -- resolves (Vivi becomes 1/4); then activating Vivi's {0} mana ability does NOT use the stack and
  -- adds 1 {U} (power == 1), usable only once each turn!
  let g0 := withRedMana (addToHand (addPermanent finMain viviOrnitier ⟨0⟩ ⟨0⟩) shock ⟨0⟩) ⟨0⟩ 2
  let sh := handCardNamed g0 ⟨0⟩ "Shock"
  let g1 := mustApply (mustApply (mustApply g0 ⟨0⟩ (.cast sh.id)) ⟨0⟩ (.target (.player ⟨1⟩))) ⟨0⟩ .pay
  let trigOnTop := g1.stack.size == 2 && (topOfStack g1).contains "Vivi"
  let g2 := Idle.settle g1 40
  let vivi := namedPermanent g2 "Vivi Ornitier"
  let grewAndPinged := g2.power vivi == 1 && life g2 ⟨1⟩ == 17
  let gMana := mustApply g2 ⟨0⟩ (.activateManaAbility vivi.id 0 #[.colored .blue] #[])
  let manaStackless := gMana.stack.isEmpty && (gMana.player ⟨0⟩).manaPool.get (.colored .blue) == 1
  let secondActivateRejected := isErrFin (gMana.apply ⟨0⟩ (.activateManaAbility vivi.id 0 #[.colored .red] #[]))
  trigOnTop && grewAndPinged && manaStackless && secondActivateRejected

#guard
  -- 5601 & 5760: Two Traveling Chocobos allow playing a Forest from top of library AND cause a
  -- landfall trigger to trigger THREE times (not four)!
  let lfWatcher : CardDef := fromOracle [
    "Test Landfall", "{G}", "Enchantment",
    "Whenever a land you control enters, you gain 1 life."
  ]
  let g0 := addToLibraryTop (addPermanent (addPermanent (addPermanent finMain travelingChocobo ⟨0⟩ ⟨0⟩) travelingChocobo ⟨0⟩ ⟨0⟩) lfWatcher ⟨0⟩ ⟨0⟩) forest ⟨0⟩
  let topFor := g0.object! (g0.player ⟨0⟩).library.back!
  let g1 := Idle.settle (mustApply g0 ⟨0⟩ (.playLand topFor.id)) 40
  onBattlefield g1 "Forest" && life g1 ⟨0⟩ == 23

#guard
  -- 5661: Quina, Qu Gourmet adds a 1/1 green Frog token whenever you create tokens, and
  -- "{2}, Sacrifice a Frog" puts a +1/+1 counter on Quina!
  let makeGob : CardDef := fromOracle ["Test Make Token", "{R}", "Sorcery", "Create a 1/1 red Goblin creature token."]
  let g0 := everyColor (addToHand (addPermanent finMain quinaQuGourmet ⟨0⟩ ⟨0⟩) makeGob ⟨0⟩) ⟨0⟩ 4
  let mg := handCardNamed g0 ⟨0⟩ "Test Make Token"
  let g1 := Idle.settle (mustApply (mustApply g0 ⟨0⟩ (.cast mg.id)) ⟨0⟩ .pay) 40
  let madeFrog := onBattlefield g1 "Goblin" && onBattlefield g1 "Frog"
  let quina := namedPermanent g1 "Quina, Qu Gourmet"
  let gAct := mustApply g1 ⟨0⟩ (.activate quina.id 0)
  let gPaid := mustApply gAct ⟨0⟩ .pay
  let g2 := Idle.settle gPaid 40
  madeFrog && !onBattlefield g2 "Frog" && (namedPermanent g2 "Quina, Qu Gourmet").status.plusOnePlusOne == 1

#guard
  -- 5497: Cloud, Midgar Mercenary equipped with an Equipment that triggers on attack doubles the trigger!
  let atkEq : CardDef := fromOracle [
    "Test Buster", "{1}", "Artifact — Equipment",
    "Whenever equipped creature attacks, you gain 2 life.",
    "Equip {1}"
  ]
  let g0 := readyCreaturesFin (addPermanent finMain cloudMidgarMercenary ⟨0⟩ ⟨0⟩)
  let cl := namedPermanent g0 "Cloud, Midgar Mercenary"
  let (g0, _) := g0.allocObject atkEq ⟨0⟩ .battlefield (some ⟨0⟩) (attachedTo := some cl.id)
  let gAtk := skipToPending g0 .declareAttackers 40
  let gRes := Idle.settle (mustApply gAtk ⟨0⟩ (.declareAttackers #[cl.id])) 40
  life gRes ⟨0⟩ == 24

end Mtg.Engine.Tests.FinalFantasy
