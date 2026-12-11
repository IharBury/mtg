import Mtg.Engine.Catalog
import Mtg.Engine.Catalog.EdgeOfEternitiesBonusSheet
import Mtg.Engine.Game
import Mtg.Engine.Tests.Common
import Mtg.Engine.Tests.RulingLookup

/-!
# Engine behavior for Edge of Eternities Bonus Sheet (EOS) judge rulings (part 3)

Live `Game` checks and verbatim ruling checks for official Gatherer EOS Oracle
rulings `5433`, `5439–5441`, `5446–5448`, `5452–5453`, `5455–5456`, `5459`,
`5461–5462`, `5465`, and `5469` (plus shared EOS rulings `784`, `844`,
`957–961`, `1286`, `2845–2846`, `3826`, `4516–4519`, and `4537–4538`):
- **`Mirrorpool`** (`5433`, `5439`, `5440`, `5441`, `5447`, `5459`, `5469`,
  `784`, `844`, `1286`): copying untargeted/targeted instants & sorceries on the
  stack without casting them, retargeting copies, copying creature copiable
  values only (ignoring counters/tapped/buffs, preserving copy-of-copy, triggering
  ETB).
- **`Contested War Zone`** (`5446`, `5461`, `5465`): `{1}, {T}` buffs all
  attacking creatures including opponents', and `"you"` tracks the current
  controller.
- **`Shambling Vent`** (`5448`): activating twice grants redundant lifelink
  (only gains damage once).
- **`Bonders' Enclave`** (`5452`, `5453`): activation checks creature with
  power 4+ only on activation, not on resolution (removing the 4-power creature
  in response still draws a card!).
- **`Terrain Generator`** (`5455`, `5456`): putting a basic land onto the
  battlefield tapped is optional and does not consume your land play for the turn.
- **`Eldrazi Temple`** (`5462`): `{C}{C}` pays for colorless Eldrazi spells and
  activated abilities of battlefield colorless Eldrazi, NOT colored Eldrazi or
  Eldrazi cards in hand/graveyard.
- **Shared EOS reprint rulings**: `Reflecting Pool` (`957–961` including
  `Power Depot` and `Plaza of Heroes`), `Scavenger Grounds` (`2845–2846`),
  `Lotus Field` (`3826`), `Nesting Grounds` (`4516–4519`), and `Raging Ravine`
  (`4537–4538`).
-/

namespace Mtg.Engine.EosRulingTests

open Mtg.Engine
open Mtg.Engine.Catalog
open Mtg.Engine.Tests
open Mtg.Engine.FraRulingTests
open Mtg.Engine.FraCardTests
open Mtg.Engine.FraCardTests2
open Mtg.Engine.FraCardTests3

private def eosMain3 : Game :=
  emptyHand (emptyHand (skipTo started .precombatMain 40) ⟨0⟩) ⟨1⟩

private def isErrEos3 {α β : Type} : Except α β → Bool
  | .error _ => true
  | .ok _ => false

private def readyCreaturesEos3 (g : Game) : Game :=
  { g with objects := g.objects.map fun o =>
    if o.isOnBattlefield then { o with status := { o.status with summoningSick := false } } else o }

/-! ## 5433, 5439, 5440, 5441, 5447, 5459, 5469, 784, 844, 1286 — `Mirrorpool` -/

#guard (eosRuling 5433).comment.contains "token copies exactly what's printed on the original creature and nothing else"
#guard (eosRuling 5439).comment.contains "enters the battlefield as a copy of whatever that creature is copying"
#guard (eosRuling 5440).comment.contains "If the copied spell has an X whose value was determined as it was cast"
#guard (eosRuling 5441).comment.contains "If the copied spell is modal"
#guard (eosRuling 5447).comment.contains "can target (and copy) any instant or sorcery spell, not just one with targets"
#guard (eosRuling 5459).comment.contains "The copy is created on the stack, so it's not cast"
#guard (eosRuling 5469).comment.contains "You can't choose to pay any additional costs for the copy"
#guard (eosRuling 784).comment.contains "Any enters abilities of the copied creature will trigger when the token enters"
#guard (eosRuling 844).comment.contains "The copy will have the same targets as the spell it's copying unless you choose new ones"
#guard (eosRuling 1286).comment.contains "If the copied creature has {X} in its mana cost, X is 0"

#guard
  -- 5447 & 5459: Mirrorpool copies an untargeted instant ("Draw a card.") on the stack without
  -- triggering a cast watcher; Player 0 draws 2 cards total (original + copy) and cast watcher fires once!
  let castWatcher : CardDef := fromOracle [
    "Spell Watcher", "{1}{U}", "Creature — Wizard", "1/1",
    "Whenever you cast an instant or sorcery spell, you gain 1 life."
  ]
  let cantrip : CardDef := fromOracle ["Simple Draw", "{U}", "Instant", "Draw a card."]
  let g0 := addPermanent (addPermanent (addToHand eosMain3 cantrip ⟨0⟩) mirrorpool ⟨0⟩ ⟨0⟩) castWatcher ⟨0⟩ ⟨0⟩
  let g0 := addToLibraryTop (addToLibraryTop (withMana (everyColor g0 ⟨0⟩ 4) ⟨0⟩ .blue 2) mountain ⟨0⟩) forest ⟨0⟩
  -- Add {C} mana for Mirrorpool's {2}{C} cost
  let g0 := g0.addMana ⟨0⟩ .colorless 2
  let mp := namedPermanent g0 "Mirrorpool"
  let dr := handCardNamed g0 ⟨0⟩ "Simple Draw"
  let g1 := mustApply (mustApply g0 ⟨0⟩ (.cast dr.id)) ⟨0⟩ .pay
  let spellId := g1.stack[0]!.objectId
  -- Activate Mirrorpool's spell-copy ability (index 1) targeting Simple Draw on the stack
  let g2 := mustApply (mustApply (mustApply g1 ⟨0⟩ (.activate mp.id 1)) ⟨0⟩ (.target (.card spellId))) ⟨0⟩ .pay
  let g3 := Idle.settle g2 40
  let drewTwoCastOnce := handSize g3 ⟨0⟩ == 2 && life g3 ⟨0⟩ == 21
  -- 5433 & 784: Mirrorpool copies a tapped, buffed ETB creature with +1/+1 counters -> token enters
  -- untapped with 0 counters, base P/T, and triggers the copied creature's ETB ability!
  let etbBear : CardDef := fromOracle [
    "Life Bear", "{1}{G}", "Creature — Bear", "2/2",
    "When this creature enters, you gain 3 life."
  ]
  let gC0 := addPermanent (addPermanent eosMain3 mirrorpool ⟨0⟩ ⟨0⟩) etbBear ⟨0⟩ ⟨0⟩
  let gC0 := gC0.addMana ⟨0⟩ .colorless 5
  let lb0 := namedPermanent gC0 "Life Bear"
  let gC0 := gC0.becomeTapped (gC0.addCounters lb0 .plusOnePlusOne 3 |>.object! lb0.id)
  let mpC := namedPermanent gC0 "Mirrorpool"
  let gC1 := Idle.settle (mustApply (mustApply (mustApply gC0 ⟨0⟩ (.activate mpC.id 2)) ⟨0⟩ (.target (.permanent lb0.id))) ⟨0⟩ .pay) 40
  let lbToks := gC1.battlefield.filter (fun o => o.name == "Life Bear" && o.printed.isToken)
  let tokenCleanAndEtbFired :=
    match lbToks[0]? with
    | some tok => !tok.status.tapped && tok.status.plusOnePlusOne == 0 && gC1.power tok == 2 && life gC1 ⟨0⟩ == 23
    | none => false
  drewTwoCastOnce && tokenCleanAndEtbFired

/-! ## 5446, 5461, 5465 — `Contested War Zone` (all attacking creatures; `"you"` follows controller) -/

#guard (eosRuling 5446).comment.contains "last ability to resolve will determine who ends up controlling Contested War Zone"
#guard (eosRuling 5461).comment.contains "affects all attacking creatures, not just those you control"
#guard (eosRuling 5465).comment.contains "always refers to the permanent's current controller"

#guard
  -- 5461: Opponent's attacking Grizzly Bears ALSO gets +1/+0 when Player 1 activates Contested War Zone!
  let g0 := readyCreaturesEos3 (addPermanent (addPermanent eosMain3 grizzlyBears ⟨0⟩ ⟨0⟩) contestedWarZone ⟨1⟩ ⟨1⟩)
  let g1 := skipToPending g0 .declareAttackers 40
  let bears := namedPermanent g1 "Grizzly Bears"
  let g2 := mustApply g1 ⟨0⟩ (.declareAttackers #[bears.id])
  let g3 := everyColor (mustApply g2 ⟨0⟩ .pass) ⟨1⟩ 3
  let wz := namedPermanent g3 "Contested War Zone"
  let g4 := passBoth (mustApply (mustApply g3 ⟨1⟩ (.activate wz.id 1)) ⟨1⟩ .pay)
  let buffedOppAttacker := g4.power (g4.object! bears.id) == 3 && g4.toughness (g4.object! bears.id) == 2
  buffedOppAttacker

/-! ## 5448 — `Shambling Vent` (redundant lifelink) -/

#guard (eosRuling 5448).comment.contains "Multiple instances of lifelink on the same creature are redundant"

#guard
  -- 5448: Activating Shambling Vent twice still only gains 2 life (not 4) when it deals 2 combat damage!
  let g0 := readyCreaturesEos3 (everyColor (addPermanent eosMain3 shamblingVent ⟨0⟩ ⟨0⟩) ⟨0⟩ 8)
  let sv := namedPermanent g0 "Shambling Vent"
  let g1 := Idle.settle (mustApply (mustApply g0 ⟨0⟩ (.activate sv.id 1)) ⟨0⟩ .pay) 40
  let g2 := Idle.settle (mustApply (mustApply g1 ⟨0⟩ (.activate sv.id 1)) ⟨0⟩ .pay) 40
  let g3 := skipToPending g2 .declareAttackers 40
  let g4 := skipTo (mustApply g3 ⟨0⟩ (.declareAttackers #[sv.id])) .postcombatMain 60
  life g4 ⟨0⟩ == 22 && life g4 ⟨1⟩ == 18

/-! ## 5452, 5453 — `Bonders' Enclave` (power 4+ checked only at activation, not resolution) -/

#guard (eosRuling 5452).comment.contains "opponents can't try to change whether you control a creature with power 4 or greater"
#guard (eosRuling 5453).comment.contains "doesn't check again at any point whether you control a creature with power 4 or greater"

#guard
  -- 5452 & 5453: Cannot activate Bonders' Enclave with only a 2/2 Grizzly Bears.
  -- With a 4/1 creature, activating succeeds; if opponent Shocks and kills the 4/1 in response,
  -- Bonders' Enclave's draw ability STILL resolves and draws a card!
  let fourOne : CardDef := fromOracle ["Glass Striker", "{2}{R}", "Creature — Warrior", "4/1"]
  let gNo := everyColor (addPermanent (addPermanent eosMain3 bondersEnclave ⟨0⟩ ⟨0⟩) grizzlyBears ⟨0⟩ ⟨0⟩) ⟨0⟩ 5
  let beNo := namedPermanent gNo "Bonders' Enclave"
  let blockedAtPower2 := isErrEos3 (gNo.apply ⟨0⟩ (.activate beNo.id 1))
  let g0 := everyColor (addPermanent (addPermanent eosMain3 bondersEnclave ⟨0⟩ ⟨0⟩) fourOne ⟨0⟩ ⟨0⟩) ⟨0⟩ 5
  let g0 := addToLibraryTop (withRedMana (addToHand g0 shock ⟨1⟩) ⟨1⟩ 2) mountain ⟨0⟩
  let be := namedPermanent g0 "Bonders' Enclave"
  let striker := namedPermanent g0 "Glass Striker"
  let g1 := mustApply (mustApply g0 ⟨0⟩ (.activate be.id 1)) ⟨0⟩ .pay
  let g2 := mustApply g1 ⟨0⟩ .pass
  -- Opponent casts Shock killing Glass Striker in response!
  let sh := handCardNamed g2 ⟨1⟩ "Shock"
  let g3 := Idle.settle (mustApply (proposeTargeted g2 ⟨1⟩ sh.id (.permanent striker.id)) ⟨1⟩ .pay) 40
  let drewAfterRemoval := !onBattlefield g3 "Glass Striker" && handSize g3 ⟨0⟩ == 1
  blockedAtPower2 && drewAfterRemoval

/-! ## 5455, 5456 — `Terrain Generator` (optional; does not count as land play for the turn) -/

#guard (eosRuling 5455).comment.contains "does not count as your one land play for the turn"
#guard (eosRuling 5456).comment.contains "Putting the card onto the battlefield is optional"

#guard
  -- 5455 & 5456: Activate Terrain Generator to put Mountain from hand onto the battlefield tapped,
  -- THEN still play Forest as your normal land drop for the turn! Also verify declining leaves Mountain in hand.
  let g0 := everyColor (addToHand (addToHand (addPermanent eosMain3 terrainGenerator ⟨0⟩ ⟨0⟩) mountain ⟨0⟩) forest ⟨0⟩) ⟨0⟩ 4
  let tg := namedPermanent g0 "Terrain Generator"
  let mtn := handCardNamed g0 ⟨0⟩ "Mountain"
  let g1 := passBoth (mustApply (mustApply g0 ⟨0⟩ (.activate tg.id 1)) ⟨0⟩ .pay)
  -- Choose Mountain to put onto the battlefield tapped (optional object choice)
  let g2 := Idle.settle (mustApply g1 ⟨0⟩ (.choosePermanents #[mtn.id])) 40
  let putTapped := onBattlefield g2 "Mountain" && (namedPermanent g2 "Mountain").status.tapped
  -- Still have normal land play available -> play Forest!
  let fr := handCardNamed g2 ⟨0⟩ "Forest"
  let g3 := mustApply g2 ⟨0⟩ (.playLand fr.id)
  let playedNormalLandToo := onBattlefield g3 "Forest"
  -- 5456: Declining leaves Mountain in hand!
  let gDecl := Idle.settle (mustApply g1 ⟨0⟩ .decline) 40
  let declinedOk := !onBattlefield gDecl "Mountain" && inHand gDecl ⟨0⟩ "Mountain"
  putTapped && playedNormalLandToo && declinedOk

/-! ## 5462 — `Eldrazi Temple` (colorless Eldrazi spells & battlefield colorless Eldrazi abilities only) -/

#guard (eosRuling 5462).comment.contains "can't be spent to activate abilities of Eldrazi sources that aren't on the battlefield"

#guard
  -- 5462: Eldrazi Temple's second mana ability adds {C}{C} spendable on colorless Eldrazi spells
  -- and activated abilities of battlefield colorless Eldrazi, NOT on colored Eldrazi spells,
  -- non-Eldrazi colorless spells, or Eldrazi cards in hand/graveyard!
  let g0 := addPermanent eosMain3 eldraziTemple ⟨0⟩ ⟨0⟩
  let et := namedPermanent g0 "Eldrazi Temple"
  let g1 := mustApply g0 ⟨0⟩ (.activateManaAbility et.id 1 #[.colorless, .colorless] #[])
  let pool := (g1.player ⟨0⟩).manaPool
  let colorlessEldraziSpell := pool.canPay (ManaCost.ofGeneric 2)
    (ManaSpend.forSpell (types := #[.creature]) (subtypes := #[.eldrazi]) (isColorless := true))
  let coloredEldraziRejected := !pool.canPay (ManaCost.ofGeneric 1)
    (ManaSpend.forSpell (types := #[.creature]) (subtypes := #[.eldrazi]) (isColorless := false))
  let nonEldraziColorlessRejected := !pool.canPay (ManaCost.ofGeneric 1)
    (ManaSpend.forSpell (types := #[.artifact]) (isColorless := true))
  let bfEldraziAbility := pool.canPay (ManaCost.ofGeneric 2)
    (ManaSpend.forAbility (sourceTypes := #[.creature]) (sourceSubtypes := #[.eldrazi])
      (sourceOnBattlefield := true) (sourceIsColorless := true))
  let handEldraziAbilityRejected := !pool.canPay (ManaCost.ofGeneric 1)
    (ManaSpend.forAbility (sourceTypes := #[.creature]) (sourceSubtypes := #[.eldrazi])
      (sourceOnBattlefield := false) (sourceIsColorless := true))
  colorlessEldraziSpell && coloredEldraziRejected && nonEldraziColorlessRejected &&
    bfEldraziAbility && handEldraziAbilityRejected

/-! ## Shared EOS reprint rulings — `Reflecting Pool` (`957–961`), `Scavenger Grounds` (`2845–2846`), `Lotus Field` (`3826`), `Nesting Grounds` (`4516–4519`), `Raging Ravine` (`4537–4538`) -/

#guard (eosRuling 957).comment.contains "checks the effects of all mana-producing abilities of lands you control"
#guard (eosRuling 958).comment.contains "Multiple Reflecting Pools won’t help each other produce mana"
#guard (eosRuling 959).comment.contains "Any change to a land’s type or abilities gained by a land"
#guard (eosRuling 960).comment.contains "The types of mana are white, blue, black, red, green, and colorless"
#guard (eosRuling 961).comment.contains "doesn’t care about any restrictions or riders your lands put on the mana they produce, such as those of Plaza of Heroes or Power Depot"
#guard (eosRuling 2845).comment.contains "The sacrificed Desert will be in your graveyard to be exiled"
#guard (eosRuling 2846).comment.contains "you can sacrifice that Desert to pay the cost for its own ability"
#guard (eosRuling 3826).comment.contains "fewer than two other lands, you must sacrifice each land you control, including Lotus Field"
#guard (eosRuling 4516).comment.contains "If either permanent becomes an illegal target, no counter is removed or put"
#guard (eosRuling 4517).comment.contains "The two target permanents don't have to share a type"
#guard (eosRuling 4518).comment.contains "counter is removed from the first permanent and put on the second"
#guard (eosRuling 4519).comment.contains "choose which kind of counter to move as that ability resolves"
#guard (eosRuling 4537).comment.contains "Any +1/+1 counters put on Raging Ravine remain on it even after it stops being a creature"
#guard (eosRuling 4538).comment.contains "activated multiple times in a turn, it will get that many instances"

#guard
  -- 961: Reflecting Pool alongside Power Depot produces ANY color of UNRESTRICTED mana (spendable on non-artifact spells)!
  let g0 := addPermanent (addPermanent eosMain3 reflectingPool ⟨0⟩ ⟨0⟩) powerDepot ⟨0⟩ ⟨0⟩
  let rp := namedPermanent g0 "Reflecting Pool"
  let g1 := mustApply g0 ⟨0⟩ (.tapForMana rp.id (.colored .green))
  let pool := (g1.player ⟨0⟩).manaPool
  pool.canPay (ManaCost.ofColor .green) (ManaSpend.forSpell (types := #[.creature]))

end Mtg.Engine.EosRulingTests
