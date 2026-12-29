import Mtg.Engine.Game.Choices
import Mtg.Engine.Game.ManaSolver.Reachability
import Mtg.Engine.Game.ManaSolver.Uniqueness

/-!
# Unified Mana Solver, Payment Planner & Uniqueness Prober (CR 106 / 601.2g / 605)

Single authoritative mana solver consolidating:
- Compact 6-mana-type (`W, U, B, R, G, C`) min-cost max-flow feasibility and concrete
  payment planning (`PreparedManaSource`, `ManaPlan`, `canPayFromSources`, `planManaPayment`,
  `preferredManaTapChoice`, `hasCostPreservingPaymentSubset`);
- Binary-searched `maxAffordableX` (CR 107.3a);
- Convoke / Improvise affordability (`canPaySpellCostWithConvokeImprovise`, CR 702.51 / 702.126);
- Non-plain CR 605 mana-ability reachability (`hasUsableNonPlainManaAbility`);
- Precompiled `CardDef.manaSpentInterest`-backed `spellManaSpentInterest` and
  $O(|P|)$ forced-source probing `uniquePayingSourceSet` / `hasUniqueManaPayment`.
-/

namespace Mtg.Engine
namespace Game

/-- True when colorless mana `{C}` from a non-snow, non-legendary source (such as
Channel's life-for-`{C}` mana ability) can legally pay at least one symbol of
`cost` under `spend` (CR 106.1b / 107.4b–f / 609.4b). -/
private def costAcceptsChannelColorless (cost : ManaCost) (spend : ManaSpend) : Bool :=
  spend.allowsManaType .colorless &&
    cost.symbols.any fun
      | .generic n => n > 0
      | .colorless | .colorlessHybrid _ | .twobrid _ | .phyrexianColorless => true
      | .colored _ | .hybrid _ _ | .phyrexian _ | .hybridPhyrexian _ _ =>
        spend.spendAsAnyColor || spend.spendAsAnyType
      | .snow | .landDrop | .legendary | .x => false

/-- True when the locked-in mana cost has exactly one legal payment. -/
def hasUniqueManaPayment (g : Game) : Bool :=
  match g.pending, g.proposedSpell with
  | .activateManaAbilities p, some prop =>
    if prop.assistedBy?.isSome && !prop.assistPaymentDone then false
    else if !g.canPayLife p prop.payLife then false
    else if !g.sourceStillPayable prop then false
    else if !g.tapPreservesPostManaCosts p prop #[] then false
    else
      let spend := g.proposedManaSpend prop
      if costAcceptsChannelColorless prop.cost spend &&
          g.playerCanPayLifeForColorlessAsManaAbility p &&
          g.canPayLife p (prop.payLife + 1) then false
      else
      let canWaterbend : Bool :=
        prop.waterbendActive && prop.waterbendGenericCap > 0 && prop.cost.genericCount > 0 &&
          (g.permanentsOf p).any (fun o =>
            !o.status.tapped && !prop.teamworkCreatures.contains o.id &&
              !(prop.tapSource && prop.sourceId == some o.id) &&
              (g.isArtifact o || g.isCreature o))
      let canConvokeOrImprovise : Bool :=
        prop.cost.includesManaPayment &&
          if prop.kind == .activatedAbility && prop.activation.any (·.convokeCreatures) then
            (g.permanentsOf p).any (fun o =>
              !o.status.tapped && g.isCreature o &&
                (prop.cost.convokePayOne (ColorSet.ofList Color.all)).isSome)
          else
            prop.kind == .spell &&
              match g.findObject? prop.spellId with
              | none => false
              | some spell =>
                let hasConvoke := KeywordAbility.hasConvoke (g.currentKeywords spell)
                let hasImprovise := g.spellHasImprovise (g.baseCard spell) p (spellObj? := some spell)
                (hasConvoke || hasImprovise) &&
                  (g.permanentsOf p).any (fun o =>
                    !o.status.tapped && !prop.teamworkCreatures.contains o.id &&
                      ((hasConvoke && g.isCreature o &&
                          (prop.cost.convokePayOne (g.colors o)).isSome) ||
                        (hasImprovise && g.isArtifact o && prop.cost.genericCount > 0)))
      if canConvokeOrImprovise || canWaterbend then false
      else
        let pool := ((g.findPlayer? p).map (·.manaPool)).getD {}
        let sources := g.manaSourcesForProposed p prop
        let interest := spellManaSpentInterest g spend (some prop)
        let anyOutcomeMatters :=
          cantBeCounteredRiderMatters g spend (some prop) ||
            creatureSpellRiderMatters g spend (some prop) ||
            ancestryManaMatters g spend (some prop) ||
            !interest.isEmpty
        let includePoolSpend := anyOutcomeMatters
        match pool.payUnits? prop.cost spend with
        | some (_, spent0) =>
          let handManaObjs :=
            (((g.findPlayer? p).map (·.hand)).getD #[]).filterMap fun id =>
              (g.findObject? id).bind fun o =>
                if !(g.activatedAbilitiesOf o).isEmpty then some o else none
          let gyManaObjs :=
            (((g.findPlayer? p).map (·.graveyard)).getD #[]).filterMap fun id =>
              (g.findObject? id).bind fun o =>
                if !(g.activatedAbilitiesOf o).isEmpty then some o else none
          let manaObjs := g.permanentsOf p ++ handManaObjs ++ gyManaObjs
          let tapReady (o : GameObject) (d : ManaAbilityDef) : Bool :=
            g.manaAbilityTapUntapReady p o d
          if !anyOutcomeMatters then
            !(g.hasUsableNonPlainManaAbility p (some prop) (includePoolSpending := false) &&
              manaObjs.any (fun o =>
                (g.manaAbilityDefs o).any (fun d =>
                  !g.isPlainTapManaAbilityDef p o d &&
                    g.manaAbilityDefUsable p o d &&
                    tapReady o d &&
                    (d.extraEffect?.isSome || d.modeChoices.any (·.output?.isNone)))))
          else
            let outcome0 := spellManaOutcome g spend (some prop) spent0
            let plainFlips :=
              canExtraPlainSourcesChangeOutcome g pool #[] prop.cost sources #[]
                spend (some (p, prop)) outcome0
            let nonPlainFlips :=
              g.hasUsableNonPlainManaAbility p (some prop) (includePoolSpending := includePoolSpend) &&
                manaObjs.any (fun o =>
                  (g.manaAbilityDefs o).any (fun d =>
                    !g.isPlainTapManaAbilityDef p o d &&
                      g.manaAbilityDefUsable p o d &&
                      tapReady o d &&
                      manaAbilityDefCanChangeOutcome g spend prop o d outcome0))
            !plainFlips && !nonPlainFlips
        | none =>
          !g.hasUsableNonPlainManaAbility p (some prop) (includePoolSpending := includePoolSpend) &&
            (uniquePayingSourceSet g pool prop.cost sources spend (some (p, prop))).isSome
  | _, _ => false

end Game
end Mtg.Engine
