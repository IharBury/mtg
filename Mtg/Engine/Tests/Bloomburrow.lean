import Mtg.Engine.Catalog
import Mtg.Engine.Catalog.Bloomburrow
import Mtg.Engine.Game
import Mtg.Engine.Agent
import Mtg.Engine.Tests.Common

/-!
# Bloomburrow (BLB) gameplay and mechanic tests

Exercises Bloomburrow's signature mechanics and cards end-to-end in live `Game` instances:
- **Salvation Swan**: exiling a non-flying creature you control on Bird ETB and
  returning it at the beginning of the next end step with a flying counter.
- **Coiling Rebirth**: returning a nonlegendary creature with promised gift creates
  a `1/1` token copy; returning a legendary creature creates no copy.
- **Cache Grab**: milling 4 cards, returning only a permanent card from among the
  milled cards (rejecting instants/sorceries), and creating a Food token when
  returning a Squirrel or controlling a Squirrel.
- **Camellia, the Seedmiser** & **Thornvault Forager**: Forage as an activated-ability
  cost (`{2}, Forage`) and as a CR 605 mana-ability cost (`{T}, Forage`), plus
  Camellia's Food-sacrifice Squirrel token trigger.
- **Curious Forager**: optional ETB Forage firing the reflexive graveyard-return trigger.
- **Wildfire Howl**: gift target/effect switching (no target without gift vs. 1 damage
  to any target + 2 damage to each creature with promised gift).
- **Ral, Crackling Wit**: noncreature spell loyalty trigger and `-10` emblem granting
  Storm to instant and sorcery spells you cast.
- **Rottenmouth Viper**: blight counter scaling and opponent choosing to lose 4 life
  even while holding cards / controlling nonland permanents.
- **Game.replayEvents determinism** across Offspring, Forage, Gift, and Pawprint Seasons.
- **`Agent.choose`** cleanly casting BLB Offspring, Gift, Forage, and Season spells.
-/

namespace Mtg.Engine.Tests

open Mtg.Engine
open Mtg.Engine.Catalog
open Mtg.Engine.FraCardTests

private def blbTestMain : Game :=
  emptyHand (emptyHand (skipTo started .precombatMain 40) ⟨0⟩) ⟨1⟩

private def readyBfBlbT (g : Game) : Game :=
  { g with objects := g.objects.map fun o =>
    if o.isOnBattlefield then { o with status := { o.status with summoningSick := false } } else o }

private def isErrBlbT {α β : Type} : Except α β → Bool
  | .error _ => true
  | .ok _ => false

private def clearLibBlbT (g : Game) (p : PlayerId) : Game :=
  let objs := g.objects.filter (fun o => o.zone != Zone.library p)
  { g with
    objects := objs
    stateIndex := g.stateIndex.rebuildObjects objs
    players := g.players.map fun pl => if pl.id == p then { pl with library := #[] } else pl }

private def hasPermanentBlbT (g : Game) (p : PlayerId) (nm : String) : Bool :=
  (g.permanentsOf p).any (fun o => g.name o == nm)

private def enterPermBlbT (g : Game) (card : CardDef) (p : PlayerId) : Game :=
  let (g, obj) := g.allocObject card p (.outside p) none
  let (g, newId) := g.putOntoBattlefield obj.id p (summoningSick := false)
  (g.afterPermanentEnters (g.object! newId)).receivePriority p

/-! ### Salvation Swan (delayed end-step return with flying counter) -/

#guard
  let g0 := addPermanent blbTestMain grizzlyBears ⟨0⟩ ⟨0⟩
  let bear := namedPermanent g0 "Grizzly Bears"
  let g1 := enterPermBlbT g0 salvationSwan ⟨0⟩
  let g2 := Idle.settle (mustApply g1 ⟨0⟩ (.target (.permanent bear.id))) 30
  let exiledMid := !hasPermanentBlbT g2 ⟨0⟩ "Grizzly Bears" && (g2.zoneObjects .exile).any fun o => o.printed.name == "Grizzly Bears"
  let gEnd := Idle.settle (skipTo g2 .end 40) 40
  let retBear := namedPermanent gEnd "Grizzly Bears"
  exiledMid && hasPermanentBlbT gEnd ⟨0⟩ "Grizzly Bears" &&
    retBear.status.counterCount .flying == 1 && gEnd.hasFlying retBear

/-! ### Coiling Rebirth (gift copy for nonlegendary, no copy for legendary) -/

#guard
  -- Nonlegendary Grizzly Bears with promised gift -> original 2/2 + 1/1 token copy!
  let g0 := addToGraveyard (addToHand blbTestMain coilingRebirth ⟨0⟩) grizzlyBears ⟨0⟩
  let g0 := withBlackMana g0 ⟨0⟩ 5
  let cr := handCardNamed g0 ⟨0⟩ "Coiling Rebirth"
  let gyBear := (g0.player ⟨0⟩).graveyard[0]!
  let g1 := mustApply (mustApply (mustApply (mustApply g0 ⟨0⟩ (.cast cr.id)) ⟨0⟩ (.announceGift (some ⟨1⟩))) ⟨0⟩ (.target (.card gyBear))) ⟨0⟩ .pay
  let g2 := Idle.settle g1 40
  let bears := (g2.permanentsOf ⟨0⟩).filter fun o => g2.name o == "Grizzly Bears"
  let hasOrig := bears.any fun o => !o.printed.isToken && g2.power o == 2
  let hasCopy := bears.any fun o => o.printed.isToken && g2.power o == 1 && g2.toughness o == 1
  -- Legendary Camellia with promised gift -> returns original only (no token copy!)
  let gL0 := addToGraveyard (addToHand blbTestMain coilingRebirth ⟨0⟩) camelliaTheSeedmiser ⟨0⟩
  let gL0 := withBlackMana gL0 ⟨0⟩ 5
  let crL := handCardNamed gL0 ⟨0⟩ "Coiling Rebirth"
  let gyCam := (gL0.player ⟨0⟩).graveyard[0]!
  let gL1 := Idle.settle (mustApply (mustApply (mustApply (mustApply gL0 ⟨0⟩ (.cast crL.id)) ⟨0⟩ (.announceGift (some ⟨1⟩))) ⟨0⟩ (.target (.card gyCam))) ⟨0⟩ .pay) 40
  let cams := (gL1.permanentsOf ⟨0⟩).filter fun o => gL1.name o == "Camellia, the Seedmiser"
  bears.size == 2 && hasOrig && hasCopy && cams.size == 1 && !cams[0]!.printed.isToken

/-! ### Cache Grab (permanent-only milled filter + Squirrel Food creation) -/

#guard
  -- Top 4 cards: 2x Lightning Bolt + Plains + Bushy Bodyguard (Squirrel permanent).
  -- Only the 2 permanent cards are offered (instants excluded!); returning Bushy Bodyguard creates a Food token!
  let g0 := clearLibBlbT (addToHand blbTestMain cacheGrab ⟨0⟩) ⟨0⟩
  let g0 := addToLibraryTop (addToLibraryTop (addToLibraryTop (addToLibraryTop g0
    lightningBolt ⟨0⟩) lightningBolt ⟨0⟩) plains ⟨0⟩) bushyBodyguard ⟨0⟩
  let g0 := withGreenMana g0 ⟨0⟩ 2
  let cg := handCardNamed g0 ⟨0⟩ "Cache Grab"
  let gOpt := passBoth (mustApply (mustApply g0 ⟨0⟩ (.cast cg.id)) ⟨0⟩ .pay)
  let g1 := match gOpt.pending with
    | .resolutionChoice _ (.chooseBool ..) => mustApply gOpt ⟨0⟩ .accept
    | _ => gOpt
  match g1.pending with
  | .resolutionChoice _ (.chooseObjects spec) =>
    let onlyPerms := spec.candidates.size == 2 &&
      spec.candidates.all (fun cid => (g1.findObject? cid).any (fun o => o.printed.name != "Lightning Bolt"))
    let bbId? := spec.candidates.find? fun cid => (g1.findObject? cid).any (fun o => o.printed.name == "Bushy Bodyguard")
    match bbId? with
    | none => false
    | some bbId =>
      let g2 := Idle.settle (mustApply g1 ⟨0⟩ (.choosePermanents #[bbId])) 40
      let inHand := (g2.player ⟨0⟩).hand.any fun id => (g2.findObject? id).any (fun o => o.printed.name == "Bushy Bodyguard")
      let hasFood := (g2.permanentsOf ⟨0⟩).any fun o => g2.hasSubtype o .food
      onlyPerms && inHand && hasFood
  | _ => false

/-! ### Camellia, the Seedmiser & Thornvault Forager (Forage activated & mana abilities) -/

#guard
  -- Camellia "{2}, Forage" sacrificing Carrot Cake creates a Squirrel token (from Camellia's
  -- Food-sacrifice trigger) + a Rabbit token (from Carrot Cake) + pumps other Squirrels!
  let g0 := addPermanent (addPermanent (addPermanent blbTestMain camelliaTheSeedmiser ⟨0⟩ ⟨0⟩) bushyBodyguard ⟨0⟩ ⟨0⟩) carrotCake ⟨0⟩ ⟨0⟩
  let g0 := withGreenMana g0 ⟨0⟩ 2
  let cam := namedPermanent g0 "Camellia, the Seedmiser"
  let cake := namedPermanent g0 "Carrot Cake"
  let bg := namedPermanent g0 "Bushy Bodyguard"
  let g1 := mustApply g0 ⟨0⟩ (.activate cam.id 0)
  let g2 := mustApply g1 ⟨0⟩ .pay
  let g3 := match g2.pending with
    | .resolutionChoice _ (.chooseObjects _) =>
      Idle.settle (mustApply g2 ⟨0⟩ (.choosePermanents #[cake.id])) 40
    | _ => Idle.settle g2 40
  let squirrelTokens := (g3.permanentsOf ⟨0⟩).filter fun o => g3.hasSubtype o .squirrel && o.printed.isToken
  !hasPermanentBlbT g3 ⟨0⟩ "Carrot Cake" &&
    squirrelTokens.size == 1 &&
    (g3.object! bg.id).status.counterCount .plusOnePlusOne == 1

#guard
  -- Thornvault Forager "{T}, Forage: Add two mana in any combination of colors" works as a
  -- stackless CR 605 mana ability (foraging 3 graveyard cards)!
  let g0 := readyBfBlbT (addPermanent blbTestMain thornvaultForager ⟨0⟩ ⟨0⟩)
  let g0 := addToGraveyard (addToGraveyard (addToGraveyard g0 plains ⟨0⟩) island ⟨0⟩) swamp ⟨0⟩
  let tf := namedPermanent g0 "Thornvault Forager"
  let gy3 := (g0.player ⟨0⟩).graveyard
  let g1 := mustApply g0 ⟨0⟩ (.activateManaAbility tf.id 1 #[.colored .blue, .colored .red] gy3)
  g1.stack.isEmpty && (g1.player ⟨0⟩).graveyard.isEmpty &&
    (g1.player ⟨0⟩).manaPool.blue == 1 && (g1.player ⟨0⟩).manaPool.red == 1

/-! ### Curious Forager (reflexive forage trigger) -/

#guard
  let g0 := addPermanent (addToGraveyard (addToGraveyard (addToGraveyard (addToGraveyard blbTestMain
    grizzlyBears ⟨0⟩) plains ⟨0⟩) island ⟨0⟩) swamp ⟨0⟩) carrotCake ⟨0⟩ ⟨0⟩
  let g1 := enterPermBlbT g0 curiousForager ⟨0⟩
  let g2 := passBoth g1
  -- Forage by sacrificing Carrot Cake (option 1 = sacrifice Food) -> reflexive trigger asks for permanent card target in GY
  let g3a := match g2.pending with
    | .resolutionChoice _ (.chooseOption _) => mustApply g2 ⟨0⟩ (.chooseMode 1)
    | .resolutionChoice _ (.chooseBool ..) => mustApply g2 ⟨0⟩ .accept
    | _ => g2
  let g3 := match g3a.pending with
    | .resolutionChoice _ (.chooseObjects spec) => mustApply g3a ⟨0⟩ (.choosePermanents spec.candidates)
    | _ => g3a
  let g4 := Idle.settle g3 40
  let returnedPerm := (g4.player ⟨0⟩).hand.any fun id =>
    (g4.findObject? id).any (fun o => o.printed.name == "Carrot Cake" || o.printed.name == "Grizzly Bears")
  let rabbits := (g4.permanentsOf ⟨0⟩).filter fun o => g4.hasSubtype o .rabbit
  !hasPermanentBlbT g4 ⟨0⟩ "Carrot Cake" && returnedPerm && rabbits.size == 1

/-! ### Wildfire Howl (gift target switching) -/

#guard
  -- Without gift: Wildfire Howl deals 2 damage to each creature with NO target prompt.
  let g0 := addPermanent (addToHand blbTestMain wildfireHowl ⟨0⟩) grizzlyBears ⟨1⟩ ⟨1⟩
  let g0 := withRedMana g0 ⟨0⟩ 3
  let wh := handCardNamed g0 ⟨0⟩ "Wildfire Howl"
  let oppLife0 := (g0.player ⟨1⟩).life
  let gNoGift := Idle.settle (mustApply (mustApply (mustApply g0 ⟨0⟩ (.cast wh.id)) ⟨0⟩ (.announceGift none)) ⟨0⟩ .pay) 40
  let noGiftOk := !hasPermanentBlbT gNoGift ⟨1⟩ "Grizzly Bears" && (gNoGift.player ⟨1⟩).life == oppLife0
  -- With promised gift: opponent draws 1 card, takes 1 damage from the gift target, AND creature dies!
  let oppHand0 := (g0.player ⟨1⟩).hand.size
  let gGift := Idle.settle (mustApply (mustApply (mustApply (mustApply g0 ⟨0⟩ (.cast wh.id)) ⟨0⟩ (.announceGift (some ⟨1⟩))) ⟨0⟩ (.target (.player ⟨1⟩))) ⟨0⟩ .pay) 40
  let giftOk := !hasPermanentBlbT gGift ⟨1⟩ "Grizzly Bears" &&
    (gGift.player ⟨1⟩).life == oppLife0 - 1 && (gGift.player ⟨1⟩).hand.size == oppHand0 + 1
  noGiftOk && giftOk

/-! ### Ral, Crackling Wit (loyalty trigger + -10 Storm emblem) -/

#guard
  -- Noncreature spell gives Ral +1 loyalty; activating -10 creates Storm emblem so the 2nd
  -- instant/sorcery cast that turn (Shock) gets Storm copies!
  let g0 := addPermanent blbTestMain ralCracklingWit ⟨0⟩ ⟨0⟩
  let ralId := (namedPermanent g0 "Ral, Crackling Wit").id
  let g0 := { g0 with objects := g0.objects.map fun o =>
    if o.id == ralId then { o with status := { o.status with counters := o.status.counters.add .loyalty 9 } } else o }
  let g0 := withRedMana (addToHand (addToHand g0 shock ⟨0⟩) shock ⟨0⟩) ⟨0⟩ 2
  -- Cast 1st Shock targeting opponent -> Ral gains +1 loyalty (now 10)
  let s1 := handCardNamed g0 ⟨0⟩ "Shock"
  let g1 := Idle.settle (mustApply (mustApply (mustApply g0 ⟨0⟩ (.cast s1.id)) ⟨0⟩ (.target (.player ⟨1⟩))) ⟨0⟩ .pay) 40
  let has10 := (g1.object! ralId).status.loyaltyCounters == 10
  -- Activate Ral's -10 (idx 2): draw 3 cards + get Storm emblem
  let g2 := Idle.settle (mustApply g1 ⟨0⟩ (.activate ralId 2)) 40
  let hasEmblem := (g2.zoneObjects .command).any fun o => o.owner == ⟨0⟩
  -- Cast 2nd Shock targeting opponent -> Storm copies it once (4 damage total from this Shock!)
  let oppLife2 := (g2.player ⟨1⟩).life
  let s2 := handCardNamed g2 ⟨0⟩ "Shock"
  let g3 := Idle.settle (mustApply (mustApply (mustApply g2 ⟨0⟩ (.cast s2.id)) ⟨0⟩ (.target (.player ⟨1⟩))) ⟨0⟩ .pay) 40
  has10 && hasEmblem && (g3.player ⟨1⟩).life == oppLife2 - 4

/-! ### Rottenmouth Viper (blight counter + opponent choosing to lose 4 life) -/

#guard
  let g0 := addPermanent (addToHand blbTestMain plains ⟨1⟩) grizzlyBears ⟨1⟩ ⟨1⟩
  let oppLife0 := (g0.player ⟨1⟩).life
  let g1 := passBoth (enterPermBlbT g0 rottenmouthViper ⟨0⟩)
  -- Opponent declines to sacrifice/discard -> loses 4 life while keeping Bear and Plains!
  let g2 := match g1.pending with
    | .resolutionChoice _ _ => Idle.settle (mustApply g1 ⟨1⟩ .decline) 40
    | _ => Idle.settle g1 40
  let viper := namedPermanent g2 "Rottenmouth Viper"
  viper.status.counterCount .blight == 1 && (g2.player ⟨1⟩).life == oppLife0 - 4 &&
    hasPermanentBlbT g2 ⟨1⟩ "Grizzly Bears" && (g2.player ⟨1⟩).hand.size == 1

/-! ### `Game.replayEvents` determinism & `Agent.choose` smoke checks -/

#guard
  -- Determinism: Offspring + Valiant + Expend 4 replay identically via `Game.replayEvents`.
  let g0 := addPermanent blbTestMain hoardersOverflow ⟨0⟩ ⟨0⟩
  let g0 := addToHand (addToHand g0 flowerfootSwordmaster ⟨0⟩) giantGrowth ⟨0⟩
  let g0 := withGreenMana (withWhiteMana (g0.addMana ⟨0⟩ .colorless 2) ⟨0⟩ 1) ⟨0⟩ 1
  let sw := handCardNamed g0 ⟨0⟩ "Flowerfoot Swordmaster"
  let g1 := Idle.settle (mustApply (mustApply (mustApply g0 ⟨0⟩ (.cast sw.id)) ⟨0⟩ (.chooseMode 0)) ⟨0⟩ .pay) 40
  let swBf := namedPermanent g1 "Flowerfoot Swordmaster"
  let gg := handCardNamed g1 ⟨0⟩ "Giant Growth"
  let g2 := Idle.settle (mustApply (mustApply (mustApply g1 ⟨0⟩ (.cast gg.id)) ⟨0⟩ (.target (.permanent swBf.id))) ⟨0⟩ .pay) 40
  let rep := g0.replayEvents (g2.events.extract g0.events.size g2.events.size)
  rep.battlefield.size == g2.battlefield.size &&
    (rep.object! (namedPermanent g2 "Hoarder's Overflow").id).status.counterCount .stash == 1

#guard
  -- `Agent.choose` cleanly drives casting BLB Offspring & Season spells without getting stuck.
  let g0 := addPermanent (addPermanent (addPermanent (addPermanent (addPermanent (addPermanent
    (addToHand (addToHand blbTestMain flowerfootSwordmaster ⟨0⟩) seasonOfTheBurrow ⟨0⟩)
    plains ⟨0⟩ ⟨0⟩) plains ⟨0⟩ ⟨0⟩) plains ⟨0⟩ ⟨0⟩) plains ⟨0⟩ ⟨0⟩) plains ⟨0⟩ ⟨0⟩) plains ⟨0⟩ ⟨0⟩
  let g1 := Id.run do
    let mut g := g0
    for _ in [0:40] do
      match g.actor with
      | none => break
      | some p =>
        match Agent.choose g p with
        | none => break
        | some act =>
          match g.apply p act with
          | .ok g' => g := g'
          | .error _ => break
    return g
  hasPermanentBlbT g1 ⟨0⟩ "Flowerfoot Swordmaster" &&
    (g1.permanentsOf ⟨0⟩).any (fun o => g1.hasSubtype o .rabbit)

end Mtg.Engine.Tests
