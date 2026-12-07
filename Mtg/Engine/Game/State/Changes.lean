import Mtg.Engine.Game.Event.Specs
import Mtg.Engine.Game.Player

/-!
# Fine-Grained Entity Change Appliers (`Game.State.Changes`)

Isolated pure state-change appliers (`Status.applyCounterDelta`,
`GameObject.applyChange`, `Player.applyChange`, `ProposedSpell.applyChange`),
compiling in parallel with `State.Index`, `State.Core`, `Event.Constructors`,
and `Event.Queries`.
-/

namespace Mtg.Engine

namespace Status

/-- Apply one `CounterDelta` of `kind` directly to `s` (CR 122.1). -/
def applyCounterDelta (s : Status) (kind : CounterKind) (delta : CounterDelta) : Status :=
  match delta with
  | .put n =>
    { s with counters := s.counters.add kind n }
  | .removed n =>
    { s with counters := s.counters.sub kind n }

end Status

namespace GameObject

/-- Apply one `ObjectChange` in isolation (CR 109 / 607). -/
def applyChange (o : GameObject) (c : ObjectChange) : GameObject :=
  match c with
  | .abilityEffect v => { o with abilityEffect := v }
  | .linkedExile v => { o with linkedExile := v }
  | .pushLinkedExile id => { o with linkedExile := o.linkedExile.push id }
  | .returnToZone v => { o with returnToZone := v }
  | .leaveTriggerExile v => { o with leaveTriggerExile := v }
  | .pushLeaveTriggerExile id => { o with leaveTriggerExile := o.leaveTriggerExile.push id }
  | .linkedObjects v => { o with linkedObjects := v }
  | .pushLinkedObject id =>
    if o.linkedObjects.contains id then o
    else { o with linkedObjects := o.linkedObjects.push id }
  | .exiledBy v => { o with exiledBy := v }
  | .chosenX v => { o with chosenX := v }

end GameObject

namespace Player

/-- Apply one `PlayerChange` in isolation (CR 102 / 103). -/
def applyChange (pl : Player) (c : PlayerChange) : Player :=
  match c with
  | .mulligansTaken v => { pl with mulligansTaken := v }
  | .keptOpeningHand v => { pl with keptOpeningHand := v }
  | .sideboard v => { pl with sideboard := v }

end Player

namespace ProposedSpell

@[noinline] private def applyChangeCostAndAlt (p : ProposedSpell) (c : ProposalChange) : ProposedSpell :=
  match c with
  | .cost v => { p with cost := v }
  | .reduceCostBy mc => { p with cost := p.cost.reduceByCost mc }
  | .tapped v => { p with tapped := v }
  | .pushTapped id => { p with tapped := p.tapped.push id }
  | .needsSacrificeOther v => { p with needsSacrificeOther := v }
  | .needsDiscardCard v => { p with needsDiscardCard := v }
  | .chosenAltCast v => { p with chosenAltCast := v }
  | .morphAnnounced v => { p with morphAnnounced := v }
  | .impendingAnnounced v => { p with impendingAnnounced := v }
  | .altCostAnnounced v => { p with altCostAnnounced := v }
  | .altCostSpec v => { p with altCostSpec? := v }
  | .gyCastAnnounced v =>
    { p with gyCastAnnounced := v, gyCastOptions := if v then #[] else p.gyCastOptions }
  | .flashbackCostAnnounced v => { p with flashbackCostAnnounced := v }
  | .flashbackCostSpec v => { p with flashbackCostSpec? := v }
  | _ => p

@[noinline] private def applyChangeModesAndExtra (p : ProposedSpell) (c : ProposalChange) : ProposedSpell :=
  match c with
  | .additionalSacrificeAnnounced v => { p with additionalSacrificeAnnounced := v }
  | .additionalSacrificeIds ids => { p with additionalSacrificeIds := ids }
  | .kicked v => { p with kicked := v }
  | .kickerAnnounced v => { p with kickerAnnounced := v }
  | .timesKicked n => { p with timesKicked := n, kicked := n > 0 }
  | .timesSquad n => { p with timesSquad := n }
  | .squadAnnounced v => { p with squadAnnounced := v }
  | .timesReplicate n => { p with timesReplicate := n }
  | .replicateAnnounced v => { p with replicateAnnounced := v }
  | .giftTo v => { p with giftTo := v }
  | .giftAnnounced v => { p with giftAnnounced := v }
  | .additionalGeneric v => { p with additionalGeneric := v }
  | .needsBehold v => { p with needsBehold := v }
  | .payLife v => { p with payLife := v }
  | _ => p

@[noinline] private def applyChangeTeamworkAndAssist (p : ProposedSpell) (c : ProposalChange) : ProposedSpell :=
  match c with
  | .teamworkPaid v => { p with teamworkPaid := v }
  | .teamworkAnnounced v => { p with teamworkAnnounced := v }
  | .teamworkCreatures v => { p with teamworkCreatures := v }
  | .teamworkNeed v => { p with teamworkNeed := v }
  | .alternativeCost v => { p with alternativeCost := v }
  | .origPerm v => { p with origPerm := v }
  | .loyaltyPaid v => { p with loyaltyPaid := v }
  | .choiceCostPaid v => { p with choiceCostPaid := v }
  | .assistAnnounced v => { p with assistAnnounced := v }
  | .assistPaymentDone v => { p with assistPaymentDone := v }
  | .assistPaidGeneric n => { p with assistPaidGeneric := n }
  | .assistedBy v => { p with assistedBy? := v }
  | _ => p

/-- Apply one `ProposalChange` in isolation (CR 601.2f–h). -/
def applyChange (p : ProposedSpell) (c : ProposalChange) : ProposedSpell :=
  match c with
  | .cost _ | .reduceCostBy _ | .tapped _ | .pushTapped _
  | .needsSacrificeOther _ | .needsDiscardCard _ | .chosenAltCast _
  | .morphAnnounced _ | .impendingAnnounced _ | .altCostAnnounced _
  | .altCostSpec _ | .gyCastAnnounced _ | .flashbackCostAnnounced _
  | .flashbackCostSpec _ =>
    applyChangeCostAndAlt p c
  | .additionalSacrificeAnnounced _ | .additionalSacrificeIds _
  | .kicked _ | .kickerAnnounced _ | .timesKicked _ | .timesSquad _
  | .squadAnnounced _ | .timesReplicate _ | .replicateAnnounced _
  | .giftTo _ | .giftAnnounced _ | .additionalGeneric _ | .needsBehold _
  | .payLife _ =>
    applyChangeModesAndExtra p c
  | .teamworkPaid _ | .teamworkAnnounced _ | .teamworkCreatures _
  | .teamworkNeed _ | .alternativeCost _ | .origPerm _ | .loyaltyPaid _
  | .choiceCostPaid _ | .assistAnnounced _ | .assistPaymentDone _
  | .assistPaidGeneric _ | .assistedBy _ =>
    applyChangeTeamworkAndAssist p c

end ProposedSpell

end Mtg.Engine
