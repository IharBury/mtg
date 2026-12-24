import Mtg.Engine.Card.CostManaPrint
import Mtg.Engine.Deck
import Mtg.Engine.Game.Attachments
import Mtg.Engine.Game.StateBasedActions
import Mtg.Engine.Game.Interpreter.Permanent
import Mtg.Engine.Proofs.RulesFortifyLayer6

/-!
# CR 301.6 / CR 702.67 / CR 704.5n–p Fortify & Fortification Runtime Proofs (`Mtg.Engine.Proofs.RulesFortify`)

Re-exports `Mtg.Engine.Proofs.RulesFortifyLayer6` (Fortification subtype predicates, `AstFold` /
`AstTransform` / Layer-3 `HasTextChange` functoriality, `ActivatedAbility.fortifyAbility`
structure & non-Equip/non-mana distinctness, `KeywordAbility.expand` / `expandAll` CR 702.67c
multi-instance expansion, CR 122.1b counter absence, CR 301.5f `scopeFortifiedLand` evaluation,
and CR 113.6 / 613.1f Layer-6 removal & agreement) and proves scoped runtime contracts for
**CR 301.6 (Fortifications)**, **CR 702.67 (Fortify)**, and **CR 704.5n / CR 704.5p**:

- **Canonical empty-cost `ToOracle` rendering, display order, & CR 903.4 Commander color identity**
  (`Card/CostManaPrint.lean`, `Deck.lean`): wildcard empty-cost rendering (`"fortify"` / `"Fortify"`),
  `displayOrder_fortify`, and `keywordColors (.fortify c) = costSpecColors c`.
- **CR 301.6 / CR 301.5c / CR 310.10 / CR 701.3a–c / CR 613.7e / CR 702.16d / CR 702.26b /
  CR 115.10a attachment legality & state transition** (`Game/Attachments.lean`):
  - Exact characterizations of `Game.canAttachFortificationTo` and `Game.canAttachSourceTo` for
    Fortifications, including CR 301.6's explicit creature-vs-land clarification (a Fortification
    that is also a creature cannot fortify a land even with Reconfigure, whereas a Fortification
    that is also a land—and not a creature/battle/Aura/Equipment—can fortify another land while
    still unable to fortify itself)
  - Non-land host rejection, Battle non-attachment (CR 310.10), Protection rejection (CR 702.16d),
    off-battlefield / phased-out rejection (CR 400.7 / 702.26b), dual Equipment+Fortification
    land-creature requirement (CR 101.2 / 301.5 / 301.6), and Hexproof/Shroud non-targeted bypass
    (CR 115.10a / 702.11b / 702.18a)
  - `Game.attachSourceTo` no-op on already-attached (CR 701.3b / 613.7e timestamp preservation)
    and illegal attachment, and `GameEvent.attached` emission on legal attachment to a new land.
- **CR 702.67a / CR 301.5b–c / CR 301.6 interpreter resolution** (`Game/Interpreter/Permanent.lean`):
  - Single-target Fortify resolution (`execPermanent g ctx (.attach .this (.target 0) false)`):
    no-op when host left the battlefield and immediate `attachSourceToWithExpiry` when live
  - Multi-host pool attachment (CR 301.5c via 301.6): Fortification's controller chooses which
    land it fortifies (`"choose a land to attach ... to"`).
- **CR 704.5n & CR 704.5p SBA candidate collection, `Game.runSingleSbaPassWith` sweep-callback
  congruence, & unattachment reducers** (`Game/StateBasedActions.lean`,
  `Game/State/PermanentReducers.lean`):
  - `SbaFortificationSpec` characterizes membership in the `illegalEquips`, `illegalCreatureAtts`,
    and `illegalPlayerAtts` candidate arrays collected for CR 704.5n and CR 704.5p (including
    player attachments and legal-host/Aura exclusions).
  - `runSingleSbaPassWith_congr_of_fortificationSbaSpec` proves callback congruence on
    `Game.runSingleSbaPassWith` for any two `runSweep` callbacks agreeing on arrays satisfying
    `SbaFortificationSpec`.
  - `applyPermanentAttachEvent_{attached,unattached,unattachedFromPlayer}` verify the permanent
    state transitions on `attachedTo`, `attachedToPlayer`, `timestamp`, and `zone`.
-/

namespace Mtg.Engine

private local instance instLawfulBEqObjectIdFort : LawfulBEq ObjectId where
  eq_of_beq {a b} h := by
    cases a; cases b
    exact congrArg ObjectId.mk (beq_iff_eq.mp h)
  rfl {a} := by
    cases a with
    | mk idx => exact beq_self_eq_true idx

/-! ### 1. Canonical `ToOracle` Rendering & CR 903.4 Commander Color Identity -/

/-- CR 903.4: Mana symbols inside `Fortify [cost]` contribute to Commander color identity via
`keywordColors`. -/
theorem keywordColors_fortify (c : CostSpec) :
    keywordColors (.fortify c) = costSpecColors c := rfl

/-- Wildcard empty-cost `.fortify {}` renders as bare `"fortify"` when uncapitalized and
`"Fortify"` when capitalized (used by `"loses fortify"` and bare keyword references). -/
theorem toOracleStr_fortify_empty :
    KeywordAbility.toOracleStr { capitalize := false } (.fortify {}) = "fortify" ∧
    KeywordAbility.toOracleStr { capitalize := true } (.fortify {}) = "Fortify" :=
  ⟨rfl, rfl⟩

/-- Canonical `KeywordAbility.displayOrder` places `Fortify` after `Equip` in keyword sorting. -/
theorem displayOrder_fortify (c : CostSpec) :
    KeywordAbility.displayOrder (.fortify c) = 182 := rfl

/-! ### 2. CR 301.6 / CR 301.5c / CR 310.10 / CR 701.3a–c / CR 702.16d Attachment Legality -/

namespace Game

/-- CR 301.6 / CR 301.5c / CR 310.10 / CR 701.3a–b / CR 702.16d / CR 702.26b: Exact
characterization of `Game.canAttachFortificationTo`. -/
theorem canAttachFortificationTo_iff (g : Game) (fort host : GameObject) :
    g.canAttachFortificationTo fort host = true ↔
      fort.isOnBattlefield = true ∧
      host.isOnBattlefield = true ∧
      fort.id ≠ host.id ∧
      g.isFortification fort = true ∧
      g.isLand host = true ∧
      g.isCreature fort = false ∧
      g.isBattle fort = false ∧
      g.protectedFrom host fort = false := by
  unfold canAttachFortificationTo
  simp only [Bool.and_eq_true, bne_iff_ne, Bool.not_eq_true', and_assoc]

/-- CR 301.6 / CR 701.3a–b / CR 702.16d: Exact characterization of `Game.canAttachSourceTo` for
a non-battle, non-creature, non-Aura, non-Equipment Fortification: it can attach to `host` iff
both are phased in on the battlefield, `src.id ≠ host.id`, `host` is a land, and `host` does not
have protection from `src`. -/
theorem canAttachSourceTo_fortification_iff (g : Game) (src host : GameObject)
    (hnotBattle : g.isBattle src = false)
    (hnotCreature : g.isCreature src = false)
    (hnotAura : g.isAura src = false)
    (hnotEquip : g.isEquipment src = false)
    (hfort : g.isFortification src = true) :
    g.canAttachSourceTo src host = true ↔
      src.isOnBattlefield = true ∧
      host.isOnBattlefield = true ∧
      src.id ≠ host.id ∧
      g.isLand host = true ∧
      g.protectedFrom host src = false := by
  unfold canAttachSourceTo
  simp only [hnotBattle, hnotCreature, hnotAura, hnotEquip, hfort, Bool.false_eq_true, ↓reduceIte,
    Bool.false_or, Bool.not_false, Bool.true_or, Bool.true_and, Bool.not_true,
    Bool.and_eq_true, bne_iff_ne, Bool.not_eq_true', and_assoc]

/-- CR 301.6 clarification (analog of CR 301.5c): A Fortification that is also a creature cannot
fortify a land (even if it has Reconfigure). -/
theorem canAttachSourceTo_fortification_creature_false (g : Game) (src host : GameObject)
    (hfort : g.isFortification src = true)
    (hcr : g.isCreature src = true) :
    g.canAttachSourceTo src host = false := by
  unfold canAttachSourceTo
  cases g.isBattle src <;> simp [hfort, hcr]

/-- CR 301.6 clarification: A Fortification that is also a land (and not a creature, battle, Aura,
or Equipment) CAN fortify another phased-in land without protection from it. -/
theorem canAttachSourceTo_fortification_land_allowed (g : Game) (src host : GameObject)
    (hsrcBf : src.isOnBattlefield = true)
    (hhostBf : host.isOnBattlefield = true)
    (hne : src.id ≠ host.id)
    (hnotBattle : g.isBattle src = false)
    (hnotCreature : g.isCreature src = false)
    (hnotAura : g.isAura src = false)
    (hnotEquip : g.isEquipment src = false)
    (hfort : g.isFortification src = true)
    (_hsrcLand : g.isLand src = true)
    (hhostLand : g.isLand host = true)
    (hnoProt : g.protectedFrom host src = false) :
    g.canAttachSourceTo src host = true := by
  rw [canAttachSourceTo_fortification_iff g src host hnotBattle hnotCreature hnotAura hnotEquip hfort]
  exact ⟨hsrcBf, hhostBf, hne, hhostLand, hnoProt⟩

/-- CR 301.5c / CR 301.6: A Fortification—even one that is also a land—cannot fortify itself. -/
theorem canAttachSourceTo_fortification_self_false (g : Game) (src : GameObject) :
    g.canAttachSourceTo src src = false := by
  unfold canAttachSourceTo
  simp

/-- CR 310.10: A Battle cannot be attached to any permanent even if it is also a Fortification. -/
theorem canAttachSourceTo_fortification_battle_false (g : Game) (src host : GameObject)
    (hbat : g.isBattle src = true) :
    g.canAttachSourceTo src host = false := by
  unfold canAttachSourceTo
  simp [hbat]

/-- CR 301.6 / CR 701.3a–b: A non-Aura Fortification cannot legally attach to a permanent that
isn't a land. -/
theorem canAttachSourceTo_fortification_nonLand_host_false (g : Game) (src host : GameObject)
    (hnotAura : g.isAura src = false)
    (hfort : g.isFortification src = true)
    (hnotLand : g.isLand host = false) :
    g.canAttachSourceTo src host = false := by
  unfold canAttachSourceTo
  cases g.isBattle src <;> cases g.isCreature src <;> cases g.isEquipment src <;>
    simp [hnotAura, hfort, hnotLand]

/-- CR 702.16d / CR 701.3a–b: A non-Aura Fortification cannot attach to a land with protection
from it. -/
theorem canAttachSourceTo_fortification_protected_false (g : Game) (src host : GameObject)
    (hnotAura : g.isAura src = false)
    (hprot : g.protectedFrom host src = true) :
    g.canAttachSourceTo src host = false := by
  unfold canAttachSourceTo
  cases g.isBattle src <;> cases g.isCreature src <;> cases g.isEquipment src <;>
    cases g.isFortification src <;> simp [hnotAura, hprot]

/-- CR 101.2 / CR 301.5 / CR 301.6: A non-battle, non-creature, non-Aura permanent that is BOTH an
Equipment and a Fortification can only legally attach to a permanent that is BOTH a creature and a
land (e.g. a land creature) without protection from it. -/
theorem canAttachSourceTo_equipment_and_fortification_iff (g : Game) (src host : GameObject)
    (hnotBattle : g.isBattle src = false)
    (hnotCreature : g.isCreature src = false)
    (hnotAura : g.isAura src = false)
    (hequip : g.isEquipment src = true)
    (hfort : g.isFortification src = true) :
    g.canAttachSourceTo src host = true ↔
      src.isOnBattlefield = true ∧
      host.isOnBattlefield = true ∧
      src.id ≠ host.id ∧
      g.isCreature host = true ∧
      g.isLand host = true ∧
      g.protectedFrom host src = false := by
  unfold canAttachSourceTo
  simp only [hnotBattle, hnotCreature, hnotAura, hequip, hfort, Bool.false_eq_true, ↓reduceIte,
    Bool.or_self, Bool.not_true, Bool.false_or, Bool.and_eq_true, bne_iff_ne, Bool.not_eq_true',
    and_assoc]

/-- CR 115.10a / CR 301.6 / CR 702.11b: Non-targeted Fortification attachment legality does not
check Hexproof (unlike Protection, CR 702.16d). -/
theorem canAttachFortificationTo_of_hexproof (g : Game) (fort host : GameObject)
    (hfortBf : fort.isOnBattlefield = true)
    (hhostBf : host.isOnBattlefield = true)
    (hne : fort.id ≠ host.id)
    (hfort : g.isFortification fort = true)
    (hland : g.isLand host = true)
    (hnotCr : g.isCreature fort = false)
    (hnotBat : g.isBattle fort = false)
    (hnoProt : g.protectedFrom host fort = false)
    (_hhx : g.hasHexproofFrom host (some fort) = true) :
    g.canAttachFortificationTo fort host = true := by
  rw [canAttachFortificationTo_iff]
  exact ⟨hfortBf, hhostBf, hne, hfort, hland, hnotCr, hnotBat, hnoProt⟩

/-- CR 115.10a / CR 301.6 / CR 702.18a: Non-targeted Fortification attachment legality does not
check Shroud (unlike Protection, CR 702.16d). -/
theorem canAttachFortificationTo_of_shroud (g : Game) (fort host : GameObject)
    (hfortBf : fort.isOnBattlefield = true)
    (hhostBf : host.isOnBattlefield = true)
    (hne : fort.id ≠ host.id)
    (hfort : g.isFortification fort = true)
    (hland : g.isLand host = true)
    (hnotCr : g.isCreature fort = false)
    (hnotBat : g.isBattle fort = false)
    (hnoProt : g.protectedFrom host fort = false)
    (_hsh : g.hasShroud host = true) :
    g.canAttachFortificationTo fort host = true := by
  rw [canAttachFortificationTo_iff]
  exact ⟨hfortBf, hhostBf, hne, hfort, hland, hnotCr, hnotBat, hnoProt⟩

/-- CR 701.3b / CR 613.7e: If `src` is already attached to `host.id`, `attachSourceTo` does
nothing (preserving its existing attachment timestamp and emitting no event). -/
theorem attachSourceTo_already_attached_noop_fort (g : Game) (src host liveSrc liveHost : GameObject)
    (cause : Option EventCause)
    (hsrc : g.findObject? src.id = some liveSrc)
    (hhost : g.findObject? host.id = some liveHost)
    (hatt : liveSrc.attachedTo = some liveHost.id) :
    g.attachSourceTo src host cause = g := by
  unfold attachSourceTo
  simp [hsrc, hhost, hatt]

/-- CR 701.3b / CR 301.5b / CR 301.6: If `g.canAttachSourceTo liveSrc liveHost = false`,
`attachSourceTo` does nothing and the Fortification does not move. -/
theorem attachSourceTo_illegal_noop_fort (g : Game) (src host liveSrc liveHost : GameObject)
    (cause : Option EventCause)
    (hsrc : g.findObject? src.id = some liveSrc)
    (hhost : g.findObject? host.id = some liveHost)
    (hill : g.canAttachSourceTo liveSrc liveHost = false) :
    g.attachSourceTo src host cause = g := by
  unfold attachSourceTo
  simp [hsrc, hhost, hill]

/-- CR 701.3a,c / CR 613.7e / CR 301.6: When `liveSrc` is not already attached to `liveHost.id`
and `g.canAttachSourceTo liveSrc liveHost = true`, `attachSourceTo` records `GameEvent.attached`
(advancing timestamp per CR 613.7e) and logs the attachment. -/
theorem attachSourceTo_legal_records_attached_fort (g : Game) (src host liveSrc liveHost : GameObject)
    (cause : Option EventCause)
    (hsrc : g.findObject? src.id = some liveSrc)
    (hhost : g.findObject? host.id = some liveHost)
    (hne : liveSrc.attachedTo ≠ some liveHost.id)
    (hlegal : g.canAttachSourceTo liveSrc liveHost = true)
    (hnoCraft : (((g.record (GameEvent.attached g.turnNumber (g.snapshot liveSrc) liveHost.id
      (previous := liveSrc.attachedTo)
      (cause := g.resolveOptionalCause cause (fallbackSrc := some liveSrc.id)
        (fallbackCtrl := g.controllerOf liveSrc)))).findObject? liveSrc.id).getD liveSrc).status.craftedWith = #[])
    (hnotCrea :
      let effCause := g.resolveOptionalCause cause (fallbackSrc := some liveSrc.id)
        (fallbackCtrl := g.controllerOf liveSrc)
      let g1 := g.record (GameEvent.attached g.turnNumber (g.snapshot liveSrc) liveHost.id
        (previous := liveSrc.attachedTo) (cause := effCause))
      let srcObj := (g1.findObject? liveSrc.id).getD liveSrc
      let hostObj := (g1.findObject? liveHost.id).getD liveHost
      (g1.logMsg s!"{g1.name srcObj} attaches to {g1.name hostObj}").isCreature hostObj = false) :
    let effCause := g.resolveOptionalCause cause (fallbackSrc := some liveSrc.id)
      (fallbackCtrl := g.controllerOf liveSrc)
    let g1 := g.record (GameEvent.attached g.turnNumber (g.snapshot liveSrc) liveHost.id
      (previous := liveSrc.attachedTo) (cause := effCause))
    let srcObj := (g1.findObject? liveSrc.id).getD liveSrc
    let hostObj := (g1.findObject? liveHost.id).getD liveHost
    g.attachSourceTo src host cause =
      g1.logMsg s!"{g1.name srcObj} attaches to {g1.name hostObj}" := by
  unfold attachSourceTo
  have hbeq : (liveSrc.attachedTo == some liveHost.id) = false := beq_false_of_ne hne
  dsimp only at hnotCrea
  simp [hsrc, hhost, hbeq, hlegal, hnoCraft, hnotCrea]

/-! ### 3. CR 702.67a / CR 301.5b–c / CR 301.6 Interpreter Resolution -/

/-- CR 702.67a / CR 301.5b / CR 301.6: If Fortify's targeted land is no longer phased in on the
battlefield when `.attach .this (.target 0) false` executes, it is a safe no-op. -/
theorem execPermanent_fortify_noHost_noop (g : Game) (ctx : InterpCtx)
    (hNone : ((resolveLiveObjects g (interpEnv g ctx) (.target 0)).filter (·.isOnBattlefield))[0]? = none) :
    execPermanent g ctx (.attach .this (.target 0) false) = (g, none, #[]) := by
  rw [execPermanent_attach_this_target0]
  simp [hNone]

/-- CR 702.67a / CR 301.5b / CR 301.6: When the Fortification `fort` and target land `host` are
both phased in on the battlefield (`resolveLiveObjects` yields `#[fort]` and `host`), executing
Fortify's `.attach .this (.target 0) false` invokes `g.attachSourceToWithExpiry fort host`. -/
theorem execPermanent_fortify_attach_single (g : Game) (ctx : InterpCtx)
    (fort host : GameObject)
    (hHost : ((resolveLiveObjects g (interpEnv g ctx) (.target 0)).filter (·.isOnBattlefield))[0]? = some host)
    (hAtt : (resolveLiveObjects g (interpEnv g ctx) .this).filter (·.isOnBattlefield) = #[fort])
    (hFindFort : g.findObject? fort.id = some fort)
    (hFindHost : g.findObject? host.id = some host)
    (hFortBf : fort.isOnBattlefield = true)
    (hHostBf : host.isOnBattlefield = true) :
    execPermanent g ctx (.attach .this (.target 0) false) =
      (g.attachSourceToWithExpiry fort host, none, #[]) := by
  rw [execPermanent_attach_this_target0]
  simp [hHost, hAtt, hFindFort, hFindHost, hFortBf, hHostBf]

/-- CR 301.5c / CR 301.6: When a spell or ability would attach a Fortification `att` (not also an
Equipment) to multiple legal lands from a pool and the Fortification's controller is still in the
game, `execPermanent` prompts that controller to choose which land it fortifies. -/
theorem execPermanent_fortify_multiLegalHosts_prompts (g : Game) (ctx : InterpCtx) (v : VarId)
    (h0 att firstLegal : GameObject)
    (hHost : ((resolveLiveObjects g (interpEnv g ctx) (.stepObjects v)).filter (·.isOnBattlefield))[0]? = some h0)
    (hAtt : ((resolveLiveObjects g (interpEnv g ctx) .this).filter (·.isOnBattlefield))[0]? = some att)
    (hFirst : (((resolveLiveObjects g (interpEnv g ctx) (.stepObjects v)).filter (·.isOnBattlefield)).filter (g.canAttachSourceTo att ·))[0]? = some firstLegal)
    (hGt1 : (((resolveLiveObjects g (interpEnv g ctx) (.stepObjects v)).filter (·.isOnBattlefield)).filter (g.canAttachSourceTo att ·)).size > 1)
    (hNotEq : g.isEquipment att = false)
    (hFort : g.isFortification att = true)
    (hLiveChooser : g.stillInGame ((g.controllerOf att).getD ctx.controller) = true) :
    let hosts := (resolveLiveObjects g (interpEnv g ctx) (.stepObjects v)).filter (·.isOnBattlefield)
    let legalHosts := hosts.filter (g.canAttachSourceTo att ·)
    let chooser := (g.controllerOf att).getD ctx.controller
    execPermanent g ctx (.attach .this (.stepObjects v) true) =
      (g.beginResolutionChoice chooser
        (.chooseObjects {
          candidates := legalHosts.map (·.id)
          prompt := s!"choose a land to attach {g.name att} to"
          policy := .range 1 1 false
          defaultPick := .first 1
          action := .resumeInterp
          liveZone? := some .battlefield
        })
        s!"{g.playerName chooser} chooses a land to attach {g.name att} to",
       none,
       #[.onObjectsChoice (.attachObjectToChosen att.id)]) := by
  dsimp only
  rw [execPermanent_attach_this_stepObjects_pool]
  dsimp only
  rw [hHost]
  dsimp only
  rw [hAtt]
  dsimp only
  rw [hFirst]
  dsimp only
  have hne1 : ((((resolveLiveObjects g (interpEnv g ctx) (.stepObjects v)).filter (·.isOnBattlefield)).filter (g.canAttachSourceTo att ·)).size == 1) = false :=
    beq_false_of_ne (Nat.ne_of_gt hGt1)
  rw [hne1, hNotEq, hFort]
  simp only [Bool.false_or, Bool.not_false, Bool.and_true, Bool.false_eq_true, ↓reduceIte,
    hLiveChooser, Bool.not_true]
  have hp1 :
      toString "choose a " ++ toString "land" ++ toString " to attach " ++ toString (g.name att) ++
          toString " to" =
        toString "choose a land to attach " ++ toString (g.name att) ++ toString " to" := rfl
  have hp2 :
      toString (g.playerName ((g.controllerOf att).getD ctx.controller)) ++ toString " chooses a " ++
          toString "land" ++ toString " to attach " ++ toString (g.name att) ++ toString " to" =
        toString (g.playerName ((g.controllerOf att).getD ctx.controller)) ++
          toString " chooses a land to attach " ++ toString (g.name att) ++ toString " to" := by
    simp only [String.append_assoc]
    rfl
  rw [hp1, hp2]

/-! ### 4. CR 704.5n & CR 704.5p State-Based Action Verification on `Game.runSingleSbaPassWith` -/

/-- Exact Layer-4 `(o, types, subtypes)` tuple computed for each `o ∈ g.battlefield` inside
`Game.runSingleSbaPassWith`: uses printed types and noncreature-filtered subtypes when no
global/per-object Layer-4 effect applies (`simpleL4Global` fast path), and `g.evalLayer4Full o
(some g.layerSummary)` otherwise. -/
def sbaObjectL4Tuple (g : Game) (o : GameObject) :
    GameObject × Array CardType × Array CardSubtype :=
  let preBf := g.battlefield
  let ls := g.layerSummary
  let hasTypesEff := ls.hasType && g.activeEffects.any (fun (_, s) =>
    match s with
    | .layered _ (.types ..) d => g.durationActive d
    | _ => false)
  let staticMayChangeL4 (ab : StaticAbility) : Bool :=
    match ab with
    | .continuous _ _ mod =>
      modAnyLeaf (fun
        | .modifyTypes _ | .addAllCreatureTypes | .addChosenCreatureType
        | .setChosenBasicLandType | .loseAllLandTypes
        | .addAllBasicLandTypes | .addAllLandTypes => true
        | .grantStatic sas => !sas.isEmpty
        | _ => false) mod
    | _ => false
  let boardHasL4Static :=
    ls.hasGrantedStaticAbilities ||
    preBf.any (fun src =>
      !src.status.faceDown && !src.printed.staticAbilities.isEmpty &&
        src.printed.staticAbilities.any staticMayChangeL4) ||
    (g.zoneObjects .command).any (fun emb =>
      !emb.printed.staticAbilities.isEmpty && emb.printed.types.isEmpty &&
        emb.printed.staticAbilities.any staticMayChangeL4)
  let simpleL4Global := !hasTypesEff && !boardHasL4Static && !ls.hasCopy && !ls.hasText
  if simpleL4Global && o.isOnBattlefield && !o.isLkiSnapshot &&
      !o.status.faceDown && !isBestowAura o && o.status.chosenCardType.isNone &&
      !o.printed.hasSimpleKeyword .changeling &&
      !o.printed.hasSimpleKeyword (.mechanic .livingMetal) &&
      !(o.attachedTo.isSome && o.printed.hasReconfigure) &&
      !o.printed.staticAbilities.any (fun | .characteristicDefining _ => true | _ => false) then
    let ts := o.printed.types
    let subs :=
      if ts.contains .creature || ts.contains .kindred then o.printed.subtypes
      else o.printed.subtypes.filter CardSubtype.isNoncreature
    (o, ts, subs)
  else
    let l4 := g.evalLayer4Full o (some ls)
    (o, l4.types, l4.subtypes)

private theorem sbaObjectL4Tuple_fst (g : Game) (o : GameObject) :
    (sbaObjectL4Tuple g o).1 = o := by
  unfold sbaObjectL4Tuple
  dsimp only
  split <;> rfl

/-- Exact Layer-4 `(types, subtypes)` pair computed for each `o ∈ g.battlefield` inside
`Game.runSingleSbaPassWith`. -/
def sbaObjectL4 (g : Game) (o : GameObject) : Array CardType × Array CardSubtype :=
  (sbaObjectL4Tuple g o).2

/-- CR 704.5n / CR 301.6: Helper predicates evaluated on the `(ts, subs)` pair computed by
`sbaObjectL4`. -/
def sbaIsAura (g : Game) (o : GameObject) : Bool :=
  let (ts, subs) := sbaObjectL4 g o
  ts.contains .enchantment && subs.contains .aura

def sbaIsEquipment (g : Game) (o : GameObject) : Bool :=
  let (ts, subs) := sbaObjectL4 g o
  ts.contains .artifact && subs.contains .equipment

def sbaIsFortification (g : Game) (o : GameObject) : Bool :=
  let (ts, subs) := sbaObjectL4 g o
  ts.contains .artifact && subs.contains .fortification

def sbaIsCreature (g : Game) (o : GameObject) : Bool :=
  (sbaObjectL4 g o).1.contains .creature

def sbaIsBattle (g : Game) (o : GameObject) : Bool :=
  (sbaObjectL4 g o).1.contains .battle

/-- Exact CR 704.5n (`illegalEquips`, `.illegalEquipmentOrFortification` player attachments) and
CR 704.5p (`illegalCreatureAtts`, `.illegalCreatureAttachment` player attachments) soundness and
completeness specification for the candidate arrays passed to `runSweep` inside
`Game.runSingleSbaPassWith`. -/
structure SbaFortificationSpec (g0 : Game)
    (illegalEquips : Array (ObjectId × ObjectId))
    (illegalCreatureAtts : Array (ObjectId × ObjectId))
    (illegalPlayerAtts : Array (ObjectId × PlayerId × StateBasedAction)) : Prop where
  /-- CR 704.5n soundness: every `(oId, hostId) ∈ illegalEquips` witnesses a battlefield Equipment
  or Fortification attached to an illegal/missing/self/protected/wrong-type host. -/
  illegalEquips_sound :
    ∀ p ∈ illegalEquips,
      ∃ o ∈ g0.battlefield,
        o.id = p.1 ∧
        o.attachedTo = some p.2 ∧
        (sbaIsEquipment g0 o = true ∨ sbaIsFortification g0 o = true) ∧
        (match g0.findObject? p.2 with
         | some host =>
           !(host.isOnBattlefield && host.id != o.id && !g0.protectedFrom host o &&
             (!sbaIsEquipment g0 o || g0.isCreature host) &&
             (!sbaIsFortification g0 o || g0.isLand host))
         | none => true) = true
  /-- CR 704.5n / CR 301.6 / CR 702.16d completeness: every battlefield Fortification attached to
  an object that is missing, off-battlefield/phased-out, itself, a non-land, or has protection
  from it (or non-creature when also an Equipment per CR 101.2) is collected in `illegalEquips`. -/
  fortification_illegal_host_included :
    ∀ o ∈ g0.battlefield, ∀ hostId,
      o.attachedTo = some hostId →
      sbaIsFortification g0 o = true →
      (match g0.findObject? hostId with
       | some host =>
         !(host.isOnBattlefield && host.id != o.id && !g0.protectedFrom host o &&
           (!sbaIsEquipment g0 o || g0.isCreature host) && g0.isLand host)
       | none => true) = true →
      (o.id, hostId) ∈ illegalEquips
  /-- CR 704.5p soundness: every `(oId, hostId) ∈ illegalCreatureAtts` witnesses a battlefield
  permanent attached to `hostId` that is a creature, a battle (CR 310.10), or neither an Aura, an
  Equipment, nor a Fortification. -/
  illegalCreatureAtts_sound :
    ∀ p ∈ illegalCreatureAtts,
      ∃ o ∈ g0.battlefield,
        o.id = p.1 ∧
        o.attachedTo = some p.2 ∧
        (sbaIsCreature g0 o = true ∨ sbaIsBattle g0 o = true ∨
          (sbaIsAura g0 o = false ∧ sbaIsEquipment g0 o = false ∧ sbaIsFortification g0 o = false))
  /-- CR 704.5p / CR 301.6 / CR 310.10 completeness: every battlefield permanent attached to an
  object that is a creature, is a battle, or is neither an Aura, an Equipment, nor a Fortification
  is collected in `illegalCreatureAtts`. -/
  creature_battle_or_nonAttachment_included :
    ∀ o ∈ g0.battlefield, ∀ hostId,
      o.attachedTo = some hostId →
      (sbaIsCreature g0 o = true ∨ sbaIsBattle g0 o = true ∨
        (sbaIsAura g0 o = false ∧ sbaIsEquipment g0 o = false ∧ sbaIsFortification g0 o = false)) →
      (o.id, hostId) ∈ illegalCreatureAtts
  /-- CR 704.5n / CR 704.5p player-attachment soundness: every `(oId, p, sba) ∈ illegalPlayerAtts`
  witnesses a battlefield permanent attached to player `p` that is NOT a non-creature, non-battle
  Aura, with `.illegalEquipmentOrFortification` for non-creature, non-battle, non-Aura Equipment
  or Fortifications and `.illegalCreatureAttachment` otherwise. -/
  illegalPlayerAtts_sound :
    ∀ e ∈ illegalPlayerAtts,
      ∃ o ∈ g0.battlefield,
        o.id = e.1 ∧
        o.attachedToPlayer = some e.2.1 ∧
        ((e.2.2 = .illegalCreatureAttachment ∧
          (sbaIsCreature g0 o = true ∨ sbaIsBattle g0 o = true ∨
            (sbaIsAura g0 o = false ∧ sbaIsEquipment g0 o = false ∧ sbaIsFortification g0 o = false))) ∨
         (e.2.2 = .illegalEquipmentOrFortification ∧
          sbaIsCreature g0 o = false ∧ sbaIsBattle g0 o = false ∧ sbaIsAura g0 o = false ∧
          (sbaIsEquipment g0 o = true ∨ sbaIsFortification g0 o = true)))
  /-- CR 704.5n player-attachment completeness: any non-creature, non-battle, non-Aura Equipment
  or Fortification attached to a player is collected in `illegalPlayerAtts` with
  `StateBasedAction.illegalEquipmentOrFortification`. -/
  equipment_or_fortification_attachedToPlayer_included :
    ∀ o ∈ g0.battlefield, ∀ attachedP,
      o.attachedToPlayer = some attachedP →
      sbaIsCreature g0 o = false →
      sbaIsBattle g0 o = false →
      sbaIsAura g0 o = false →
      (sbaIsEquipment g0 o = true ∨ sbaIsFortification g0 o = true) →
      (o.id, attachedP, StateBasedAction.illegalEquipmentOrFortification) ∈ illegalPlayerAtts
  /-- CR 704.5p player-attachment completeness: any creature, battle, or
  non-Aura/non-Equipment/non-Fortification attached to a player is collected in `illegalPlayerAtts`
  with `StateBasedAction.illegalCreatureAttachment`. -/
  creature_battle_or_nonAttachment_attachedToPlayer_included :
    ∀ o ∈ g0.battlefield, ∀ attachedP,
      o.attachedToPlayer = some attachedP →
      (sbaIsCreature g0 o = true ∨ sbaIsBattle g0 o = true ∨
        (sbaIsAura g0 o = false ∧ sbaIsEquipment g0 o = false ∧ sbaIsFortification g0 o = false)) →
      (o.id, attachedP, StateBasedAction.illegalCreatureAttachment) ∈ illegalPlayerAtts

/-- CR 704.5n / CR 301.6 (under `DistinctObjectIds`): A non-Equipment Fortification legally
attached to another phased-in land without protection from it is NOT unattached by CR 704.5n. -/
theorem SbaFortificationSpec.fortification_legal_land_not_in_illegalEquips
    {g0 : Game} {illegalEquips illegalCreatureAtts : Array (ObjectId × ObjectId)}
    {illegalPlayerAtts : Array (ObjectId × PlayerId × StateBasedAction)}
    (hspec : SbaFortificationSpec g0 illegalEquips illegalCreatureAtts illegalPlayerAtts)
    (huniq : ∀ a ∈ g0.battlefield, ∀ b ∈ g0.battlefield, a.id = b.id → a = b)
    (o : GameObject) (hbf : o ∈ g0.battlefield) (hostId : ObjectId) (host : GameObject)
    (hfort : sbaIsFortification g0 o = true)
    (hnotEq : sbaIsEquipment g0 o = false)
    (hfind : g0.findObject? hostId = some host)
    (hhostBf : host.isOnBattlefield = true)
    (hne : host.id ≠ o.id)
    (hland : g0.isLand host = true)
    (hnoProt : g0.protectedFrom host o = false) :
    (o.id, hostId) ∉ illegalEquips := by
  intro hmem
  rcases hspec.illegalEquips_sound (o.id, hostId) hmem with ⟨o', hbf', hidEq, _, _, hill⟩
  have hoEq : o' = o := huniq o' hbf' o hbf hidEq
  subst hoEq
  have hneB : (host.id != o'.id) = true := bne_iff_ne.mpr hne
  simp [hfind, hhostBf, hneB, hnoProt, hnotEq, hfort, hland] at hill

/-- CR 704.5p / CR 301.6 clarification (under `DistinctObjectIds`): A non-creature, non-battle
Fortification (including one that is also a land) attached to an object is NOT unattached by
CR 704.5p. -/
theorem SbaFortificationSpec.nonCreature_nonBattle_fortification_not_in_illegalCreatureAtts
    {g0 : Game} {illegalEquips illegalCreatureAtts : Array (ObjectId × ObjectId)}
    {illegalPlayerAtts : Array (ObjectId × PlayerId × StateBasedAction)}
    (hspec : SbaFortificationSpec g0 illegalEquips illegalCreatureAtts illegalPlayerAtts)
    (huniq : ∀ a ∈ g0.battlefield, ∀ b ∈ g0.battlefield, a.id = b.id → a = b)
    (o : GameObject) (hbf : o ∈ g0.battlefield) (hostId : ObjectId)
    (hfort : sbaIsFortification g0 o = true)
    (hnotCr : sbaIsCreature g0 o = false)
    (hnotBat : sbaIsBattle g0 o = false) :
    (o.id, hostId) ∉ illegalCreatureAtts := by
  intro hmem
  rcases hspec.illegalCreatureAtts_sound (o.id, hostId) hmem with ⟨o', hbf', hidEq, _, hcond⟩
  have hoEq : o' = o := huniq o' hbf' o hbf hidEq
  subst hoEq
  rcases hcond with hcr | hbat | ⟨_, _, hnf⟩
  · exact Bool.noConfusion (hnotCr.symm.trans hcr)
  · exact Bool.noConfusion (hnotBat.symm.trans hbat)
  · exact Bool.noConfusion (hfort.symm.trans hnf)

/-- CR 704.5n / CR 704.5p (under `DistinctObjectIds`): A non-creature, non-battle Aura attached to
a player is never collected in `illegalPlayerAtts` (it is governed solely by CR 704.5m). -/
theorem SbaFortificationSpec.nonCreature_nonBattle_aura_not_in_illegalPlayerAtts
    {g0 : Game} {illegalEquips illegalCreatureAtts : Array (ObjectId × ObjectId)}
    {illegalPlayerAtts : Array (ObjectId × PlayerId × StateBasedAction)}
    (hspec : SbaFortificationSpec g0 illegalEquips illegalCreatureAtts illegalPlayerAtts)
    (huniq : ∀ a ∈ g0.battlefield, ∀ b ∈ g0.battlefield, a.id = b.id → a = b)
    (o : GameObject) (hbf : o ∈ g0.battlefield) (p : PlayerId) (sba : StateBasedAction)
    (haura : sbaIsAura g0 o = true)
    (hnotCr : sbaIsCreature g0 o = false)
    (hnotBat : sbaIsBattle g0 o = false) :
    (o.id, p, sba) ∉ illegalPlayerAtts := by
  intro hmem
  rcases hspec.illegalPlayerAtts_sound (o.id, p, sba) hmem with ⟨o', hbf', hidEq, _, hcase⟩
  have hoEq : o' = o := huniq o' hbf' o hbf hidEq
  subst hoEq
  rcases hcase with ⟨_, hcr | hbat | ⟨hna, _, _⟩⟩ | ⟨_, _, _, hna, _⟩
  · exact Bool.noConfusion (hnotCr.symm.trans hcr)
  · exact Bool.noConfusion (hnotBat.symm.trans hbat)
  · exact Bool.noConfusion (haura.symm.trans hna)
  · exact Bool.noConfusion (haura.symm.trans hna)

private theorem array_mem_filterMap_of_some_fort {α β : Type} (xs : Array α) (f : α → Option β)
    {a : α} {b : β} (ha : a ∈ xs) (hf : f a = some b) :
    b ∈ xs.filterMap f := by
  rw [← Array.mem_toList_iff, Array.toList_filterMap]
  rw [← Array.mem_toList_iff] at ha
  exact List.mem_filterMap.mpr ⟨a, ha, hf⟩

private theorem array_mem_map_of_mem_fort {α β : Type} (xs : Array α) (f : α → β)
    {a : α} (ha : a ∈ xs) : f a ∈ xs.map f := by
  rw [← Array.mem_toList_iff, Array.toList_map]
  exact List.mem_map.mpr ⟨a, Array.mem_toList_iff.mpr ha, rfl⟩

private theorem ite_else_congr_fort {c : Prop} [Decidable c] {α : Type}
    {a b₁ b₂ : α} (h : b₁ = b₂) :
    (if c then a else b₁) = (if c then a else b₂) := by
  subst h; rfl

private theorem sbaFortificationSpec_filterMap (g0 : Game) :
    let preBfL4 : Array (GameObject × Array CardType × Array CardSubtype) :=
      g0.battlefield.map fun o =>
        let r := sbaObjectL4 g0 o
        (o, r.1, r.2)
    SbaFortificationSpec g0
      (preBfL4.filterMap fun (o, ts, subs) =>
        let isEquip := ts.contains .artifact && subs.contains .equipment
        let isFort := ts.contains .artifact && subs.contains .fortification
        if !isEquip && !isFort then none
        else
          match o.attachedTo with
          | none => none
          | some hostId =>
            let legal :=
              match g0.findObject? hostId with
              | some host =>
                host.isOnBattlefield && host.id != o.id && !g0.protectedFrom host o &&
                  (!isEquip || g0.isCreature host) && (!isFort || g0.isLand host)
              | none => false
            if !legal then some (o.id, hostId) else none)
      (preBfL4.filterMap fun (o, ts, subs) =>
        match o.attachedTo with
        | none => none
        | some hostId =>
          let isAura := ts.contains .enchantment && subs.contains .aura
          let isEquip := ts.contains .artifact && subs.contains .equipment
          let isFort := ts.contains .artifact && subs.contains .fortification
          if ts.contains .creature || ts.contains .battle || (!isAura && !isEquip && !isFort) then
            some (o.id, hostId)
          else none)
      (preBfL4.filterMap fun (o, ts, subs) =>
        match o.attachedToPlayer with
        | none => none
        | some attachedP =>
          let isAura := ts.contains .enchantment && subs.contains .aura
          let isEquip := ts.contains .artifact && subs.contains .equipment
          let isFort := ts.contains .artifact && subs.contains .fortification
          if ts.contains .creature || ts.contains .battle then
            some (o.id, attachedP, .illegalCreatureAttachment)
          else if isAura then
            none
          else if isEquip || isFort then
            some (o.id, attachedP, .illegalEquipmentOrFortification)
          else
            some (o.id, attachedP, .illegalCreatureAttachment)) := by
  intro preBfL4
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · -- illegalEquips_sound
    intro p hp
    rw [← Array.mem_toList_iff, Array.toList_filterMap, List.mem_filterMap] at hp
    rcases hp with ⟨⟨o, ts, subs⟩, hmem, hsome⟩
    have hmemA : (o, ts, subs) ∈ preBfL4 := Array.mem_toList_iff.mp hmem
    rw [← Array.mem_toList_iff, Array.toList_map, List.mem_map] at hmemA
    rcases hmemA with ⟨o0, ho0, htuple⟩
    have hoBf : o ∈ g0.battlefield := by
      have : o0 = o := congrArg Prod.fst htuple
      subst this; exact Array.mem_toList_iff.mp ho0
    have hts : ts = (sbaObjectL4 g0 o).1 := by
      have h1 : o0 = o := congrArg Prod.fst htuple
      subst h1; exact (congrArg (fun x => x.2.1) htuple).symm
    have hsubs : subs = (sbaObjectL4 g0 o).2 := by
      have h1 : o0 = o := congrArg Prod.fst htuple
      subst h1; exact (congrArg (fun x => x.2.2) htuple).symm
    subst hts; subst hsubs
    dsimp only at hsome
    have heqDef : ((sbaObjectL4 g0 o).1.contains .artifact && (sbaObjectL4 g0 o).2.contains .equipment) = sbaIsEquipment g0 o := rfl
    have hfortDef : ((sbaObjectL4 g0 o).1.contains .artifact && (sbaObjectL4 g0 o).2.contains .fortification) = sbaIsFortification g0 o := rfl
    rw [heqDef, hfortDef] at hsome
    by_cases hneither : (!sbaIsEquipment g0 o && !sbaIsFortification g0 o) = true
    · simp [hneither] at hsome
    · have hneF : (!sbaIsEquipment g0 o && !sbaIsFortification g0 o) = false := by
        cases h1 : sbaIsEquipment g0 o <;> cases h2 : sbaIsFortification g0 o <;>
          simp [h1, h2] at hneither ⊢
      simp only [hneF, Bool.false_eq_true, ↓reduceIte] at hsome
      have heqOrFort : sbaIsEquipment g0 o = true ∨ sbaIsFortification g0 o = true := by
        cases h1 : sbaIsEquipment g0 o <;> cases h2 : sbaIsFortification g0 o <;> simp [h1, h2] at hneither ⊢
      cases hatt : o.attachedTo with
      | none => simp [hatt] at hsome
      | some hid =>
        simp only [hatt] at hsome
        cases hfind : g0.findObject? hid with
        | none =>
          simp only [hfind, Bool.not_false, ↓reduceIte] at hsome
          injection hsome with hpEq
          subst hpEq
          exact ⟨o, hoBf, rfl, hatt, heqOrFort, by simp [hfind]⟩
        | some host =>
          simp only [hfind] at hsome
          by_cases hill :
              (!(host.isOnBattlefield && host.id != o.id && !g0.protectedFrom host o &&
                  (!sbaIsEquipment g0 o || g0.isCreature host) &&
                  (!sbaIsFortification g0 o || g0.isLand host))) = true
          · simp only [hill, ↓reduceIte] at hsome
            injection hsome with hpEq
            subst hpEq
            exact ⟨o, hoBf, rfl, hatt, heqOrFort, by simp [hfind, hill]⟩
          · simp [hill] at hsome
  · -- fortification_illegal_host_included
    intro o hbf hostId hatt hfort hill
    have hmem : (o, (sbaObjectL4 g0 o).1, (sbaObjectL4 g0 o).2) ∈ preBfL4 :=
      array_mem_map_of_mem_fort g0.battlefield (fun x => let r := sbaObjectL4 g0 x; (x, r.1, r.2)) hbf
    apply array_mem_filterMap_of_some_fort preBfL4 _ hmem
    dsimp only
    have heqDef : ((sbaObjectL4 g0 o).1.contains .artifact && (sbaObjectL4 g0 o).2.contains .equipment) = sbaIsEquipment g0 o := rfl
    have hfortDef : ((sbaObjectL4 g0 o).1.contains .artifact && (sbaObjectL4 g0 o).2.contains .fortification) = sbaIsFortification g0 o := rfl
    rw [heqDef, hfortDef, hfort, hatt]
    simp only [Bool.not_true, Bool.and_false, Bool.false_eq_true, ↓reduceIte]
    cases hfind : g0.findObject? hostId with
    | none => simp
    | some host =>
      simp only [hfind] at hill ⊢
      simp only [Bool.false_or, hill, ↓reduceIte]
  · -- illegalCreatureAtts_sound
    intro p hp
    rw [← Array.mem_toList_iff, Array.toList_filterMap, List.mem_filterMap] at hp
    rcases hp with ⟨⟨o, ts, subs⟩, hmem, hsome⟩
    have hmemA : (o, ts, subs) ∈ preBfL4 := Array.mem_toList_iff.mp hmem
    rw [← Array.mem_toList_iff, Array.toList_map, List.mem_map] at hmemA
    rcases hmemA with ⟨o0, ho0, htuple⟩
    have hoBf : o ∈ g0.battlefield := by
      have : o0 = o := congrArg Prod.fst htuple
      subst this; exact Array.mem_toList_iff.mp ho0
    have hts : ts = (sbaObjectL4 g0 o).1 := by
      have h1 : o0 = o := congrArg Prod.fst htuple
      subst h1; exact (congrArg (fun x => x.2.1) htuple).symm
    have hsubs : subs = (sbaObjectL4 g0 o).2 := by
      have h1 : o0 = o := congrArg Prod.fst htuple
      subst h1; exact (congrArg (fun x => x.2.2) htuple).symm
    subst hts; subst hsubs
    dsimp only at hsome
    cases hatt : o.attachedTo with
    | none => simp [hatt] at hsome
    | some hid =>
      simp only [hatt] at hsome
      have hauraDef : ((sbaObjectL4 g0 o).1.contains .enchantment && (sbaObjectL4 g0 o).2.contains .aura) = sbaIsAura g0 o := rfl
      have heqDef : ((sbaObjectL4 g0 o).1.contains .artifact && (sbaObjectL4 g0 o).2.contains .equipment) = sbaIsEquipment g0 o := rfl
      have hfortDef : ((sbaObjectL4 g0 o).1.contains .artifact && (sbaObjectL4 g0 o).2.contains .fortification) = sbaIsFortification g0 o := rfl
      have hcrDef : (sbaObjectL4 g0 o).1.contains .creature = sbaIsCreature g0 o := rfl
      have hbatDef : (sbaObjectL4 g0 o).1.contains .battle = sbaIsBattle g0 o := rfl
      rw [hauraDef, heqDef, hfortDef, hcrDef, hbatDef] at hsome
      split at hsome
      · rename_i hcond
        injection hsome with hpEq
        subst hpEq
        refine ⟨o, hoBf, rfl, hatt, ?_⟩
        cases h1 : sbaIsCreature g0 o <;> cases h2 : sbaIsBattle g0 o <;>
          cases h3 : sbaIsAura g0 o <;> cases h4 : sbaIsEquipment g0 o <;>
          cases h5 : sbaIsFortification g0 o <;> simp [h1, h2, h3, h4, h5] at hcond ⊢
      · cases hsome
  · -- creature_battle_or_nonAttachment_included
    intro o hbf hostId hatt hcond
    have hmem : (o, (sbaObjectL4 g0 o).1, (sbaObjectL4 g0 o).2) ∈ preBfL4 :=
      array_mem_map_of_mem_fort g0.battlefield (fun x => let r := sbaObjectL4 g0 x; (x, r.1, r.2)) hbf
    apply array_mem_filterMap_of_some_fort preBfL4 _ hmem
    dsimp only
    rw [hatt]
    have hauraDef : ((sbaObjectL4 g0 o).1.contains .enchantment && (sbaObjectL4 g0 o).2.contains .aura) = sbaIsAura g0 o := rfl
    have heqDef : ((sbaObjectL4 g0 o).1.contains .artifact && (sbaObjectL4 g0 o).2.contains .equipment) = sbaIsEquipment g0 o := rfl
    have hfortDef : ((sbaObjectL4 g0 o).1.contains .artifact && (sbaObjectL4 g0 o).2.contains .fortification) = sbaIsFortification g0 o := rfl
    have hcrDef : (sbaObjectL4 g0 o).1.contains .creature = sbaIsCreature g0 o := rfl
    have hbatDef : (sbaObjectL4 g0 o).1.contains .battle = sbaIsBattle g0 o := rfl
    rw [hauraDef, heqDef, hfortDef, hcrDef, hbatDef]
    rcases hcond with hcr | hbat | ⟨hna, hne, hnf⟩
    · simp [hcr]
    · simp [hbat]
    · simp [hna, hne, hnf]
  · -- illegalPlayerAtts_sound
    intro e he
    rw [← Array.mem_toList_iff, Array.toList_filterMap, List.mem_filterMap] at he
    rcases he with ⟨⟨o, ts, subs⟩, hmem, hsome⟩
    have hmemA : (o, ts, subs) ∈ preBfL4 := Array.mem_toList_iff.mp hmem
    rw [← Array.mem_toList_iff, Array.toList_map, List.mem_map] at hmemA
    rcases hmemA with ⟨o0, ho0, htuple⟩
    have hoBf : o ∈ g0.battlefield := by
      have : o0 = o := congrArg Prod.fst htuple
      subst this; exact Array.mem_toList_iff.mp ho0
    have hts : ts = (sbaObjectL4 g0 o).1 := by
      have h1 : o0 = o := congrArg Prod.fst htuple
      subst h1; exact (congrArg (fun x => x.2.1) htuple).symm
    have hsubs : subs = (sbaObjectL4 g0 o).2 := by
      have h1 : o0 = o := congrArg Prod.fst htuple
      subst h1; exact (congrArg (fun x => x.2.2) htuple).symm
    subst hts; subst hsubs
    dsimp only at hsome
    cases hattP : o.attachedToPlayer with
    | none => simp [hattP] at hsome
    | some ap =>
      simp only [hattP] at hsome
      have hauraDef : ((sbaObjectL4 g0 o).1.contains .enchantment && (sbaObjectL4 g0 o).2.contains .aura) = sbaIsAura g0 o := rfl
      have heqDef : ((sbaObjectL4 g0 o).1.contains .artifact && (sbaObjectL4 g0 o).2.contains .equipment) = sbaIsEquipment g0 o := rfl
      have hfortDef : ((sbaObjectL4 g0 o).1.contains .artifact && (sbaObjectL4 g0 o).2.contains .fortification) = sbaIsFortification g0 o := rfl
      have hcrDef : (sbaObjectL4 g0 o).1.contains .creature = sbaIsCreature g0 o := rfl
      have hbatDef : (sbaObjectL4 g0 o).1.contains .battle = sbaIsBattle g0 o := rfl
      rw [hauraDef, heqDef, hfortDef, hcrDef, hbatDef] at hsome
      cases hcr : sbaIsCreature g0 o <;> cases hbat : sbaIsBattle g0 o <;>
        cases haura : sbaIsAura g0 o <;> cases heq : sbaIsEquipment g0 o <;>
        cases hfort : sbaIsFortification g0 o <;>
        simp [hcr, hbat, haura, heq, hfort] at hsome <;>
        (subst hsome; exact ⟨o, hoBf, rfl, hattP, by simp [hcr, hbat, haura, heq, hfort]⟩)
  · -- equipment_or_fortification_attachedToPlayer_included
    intro o hbf attachedP hattP hnotCr hnotBat hnotAura hEqOrFort
    have hmem : (o, (sbaObjectL4 g0 o).1, (sbaObjectL4 g0 o).2) ∈ preBfL4 :=
      array_mem_map_of_mem_fort g0.battlefield (fun x => let r := sbaObjectL4 g0 x; (x, r.1, r.2)) hbf
    apply array_mem_filterMap_of_some_fort preBfL4 _ hmem
    dsimp only
    rw [hattP]
    have hauraDef : ((sbaObjectL4 g0 o).1.contains .enchantment && (sbaObjectL4 g0 o).2.contains .aura) = sbaIsAura g0 o := rfl
    have heqDef : ((sbaObjectL4 g0 o).1.contains .artifact && (sbaObjectL4 g0 o).2.contains .equipment) = sbaIsEquipment g0 o := rfl
    have hfortDef : ((sbaObjectL4 g0 o).1.contains .artifact && (sbaObjectL4 g0 o).2.contains .fortification) = sbaIsFortification g0 o := rfl
    have hcrDef : (sbaObjectL4 g0 o).1.contains .creature = sbaIsCreature g0 o := rfl
    have hbatDef : (sbaObjectL4 g0 o).1.contains .battle = sbaIsBattle g0 o := rfl
    rw [hauraDef, heqDef, hfortDef, hcrDef, hbatDef]
    rcases hEqOrFort with heq | hfort
    · simp [hnotCr, hnotBat, hnotAura, heq]
    · simp [hnotCr, hnotBat, hnotAura, hfort]
  · -- creature_battle_or_nonAttachment_attachedToPlayer_included
    intro o hbf attachedP hattP hcond
    have hmem : (o, (sbaObjectL4 g0 o).1, (sbaObjectL4 g0 o).2) ∈ preBfL4 :=
      array_mem_map_of_mem_fort g0.battlefield (fun x => let r := sbaObjectL4 g0 x; (x, r.1, r.2)) hbf
    apply array_mem_filterMap_of_some_fort preBfL4 _ hmem
    dsimp only
    rw [hattP]
    have hauraDef : ((sbaObjectL4 g0 o).1.contains .enchantment && (sbaObjectL4 g0 o).2.contains .aura) = sbaIsAura g0 o := rfl
    have heqDef : ((sbaObjectL4 g0 o).1.contains .artifact && (sbaObjectL4 g0 o).2.contains .equipment) = sbaIsEquipment g0 o := rfl
    have hfortDef : ((sbaObjectL4 g0 o).1.contains .artifact && (sbaObjectL4 g0 o).2.contains .fortification) = sbaIsFortification g0 o := rfl
    have hcrDef : (sbaObjectL4 g0 o).1.contains .creature = sbaIsCreature g0 o := rfl
    have hbatDef : (sbaObjectL4 g0 o).1.contains .battle = sbaIsBattle g0 o := rfl
    rw [hauraDef, heqDef, hfortDef, hcrDef, hbatDef]
    rcases hcond with hcr | hbat | ⟨hna, hne, hnf⟩
    · simp [hcr]
    · simp [hbat]
    · simp [hna, hne, hnf]

private theorem sbaPreBfL4_eq_map_sbaObjectL4 (g0 : Game) :
    (g0.battlefield.map fun o => sbaObjectL4Tuple g0 o) =
      (g0.battlefield.map fun o => let r := sbaObjectL4 g0 o; (o, r.1, r.2)) := by
  congr 1
  funext o
  unfold sbaObjectL4
  exact Prod.ext (sbaObjectL4Tuple_fst g0 o) rfl

private theorem sbaFortificationSpec_filterMap_tuple (g0 : Game) :
    let preBfL4 : Array (GameObject × Array CardType × Array CardSubtype) :=
      g0.battlefield.map fun o => sbaObjectL4Tuple g0 o
    SbaFortificationSpec g0
      (preBfL4.filterMap fun (o, ts, subs) =>
        let isEquip := ts.contains .artifact && subs.contains .equipment
        let isFort := ts.contains .artifact && subs.contains .fortification
        if !isEquip && !isFort then none
        else
          match o.attachedTo with
          | none => none
          | some hostId =>
            let legal :=
              match g0.findObject? hostId with
              | some host =>
                host.isOnBattlefield && host.id != o.id && !g0.protectedFrom host o &&
                  (!isEquip || g0.isCreature host) && (!isFort || g0.isLand host)
              | none => false
            if !legal then some (o.id, hostId) else none)
      (preBfL4.filterMap fun (o, ts, subs) =>
        match o.attachedTo with
        | none => none
        | some hostId =>
          let isAura := ts.contains .enchantment && subs.contains .aura
          let isEquip := ts.contains .artifact && subs.contains .equipment
          let isFort := ts.contains .artifact && subs.contains .fortification
          if ts.contains .creature || ts.contains .battle || (!isAura && !isEquip && !isFort) then
            some (o.id, hostId)
          else none)
      (preBfL4.filterMap fun (o, ts, subs) =>
        match o.attachedToPlayer with
        | none => none
        | some attachedP =>
          let isAura := ts.contains .enchantment && subs.contains .aura
          let isEquip := ts.contains .artifact && subs.contains .equipment
          let isFort := ts.contains .artifact && subs.contains .fortification
          if ts.contains .creature || ts.contains .battle then
            some (o.id, attachedP, .illegalCreatureAttachment)
          else if isAura then
            none
          else if isEquip || isFort then
            some (o.id, attachedP, .illegalEquipmentOrFortification)
          else
            some (o.id, attachedP, .illegalCreatureAttachment)) := by
  dsimp only
  rw [sbaPreBfL4_eq_map_sbaObjectL4 g0]
  exact sbaFortificationSpec_filterMap g0

/-- CR 704.5n / CR 704.5p / CR 301.6: Direct unconditional assumption-guarantee theorem on
`Game.runSingleSbaPassWith`: whenever `runSweep` and `runSweep'` agree on every
`(illegalEquips, illegalCreatureAtts, illegalPlayerAtts)` satisfying `SbaFortificationSpec g0`,
`Game.runSingleSbaPassWith` produces the exact same result under both callbacks. -/
theorem runSingleSbaPassWith_congr_of_fortificationSbaSpec (g : Game)
    (flushLinkedExile : Game → Game)
    (runSweep runSweep' : Game → Array SbaGraveyardMove → Array GameObject →
      Array SbaGraveyardMove → Array SbaGraveyardMove → Array ObjectId →
      Array ObjectId → Array ObjectId → Array (ObjectId × ObjectId) →
      Array (ObjectId × ObjectId) → Array (ObjectId × PlayerId × StateBasedAction) →
      Array (PlayerId × String × Array ObjectId) →
      Array SbaGraveyardMove →
      Bool → Game × (Bool × Bool))
    (hcongr : ∀ (g0 st : Game) victims pwMoves sagaMoves tokensOutsideBf copiesOutside
        illegalAuras illegalEquips illegalCreatureAtts illegalPlayerAtts legendGroups worldMoves changed,
      SbaFortificationSpec g0 illegalEquips illegalCreatureAtts illegalPlayerAtts →
      runSweep st victims g0.battlefield pwMoves sagaMoves tokensOutsideBf copiesOutside
        illegalAuras illegalEquips illegalCreatureAtts illegalPlayerAtts legendGroups worldMoves changed =
      runSweep' st victims g0.battlefield pwMoves sagaMoves tokensOutsideBf copiesOutside
        illegalAuras illegalEquips illegalCreatureAtts illegalPlayerAtts legendGroups worldMoves changed) :
    g.runSingleSbaPassWith flushLinkedExile runSweep =
      g.runSingleSbaPassWith flushLinkedExile runSweep' := by
  unfold runSingleSbaPassWith
  apply ite_else_congr_fort
  dsimp only
  have hinner : ∀ (f1 f2 : Game → Game × (Bool × Bool)),
      f1 = f2 →
      (let r := g.withBatchCoreReturn none f1
       let g1 := flushLinkedExile r.1
       (g1, r.2.1 || g1.sbaPaused)) =
      (let r := g.withBatchCoreReturn none f2
       let g1 := flushLinkedExile r.1
       (g1, r.2.1 || g1.sbaPaused)) := by
    intro f1 f2 hf; subst hf; rfl
  apply hinner
  funext g0
  cases g0.pending with
  | chooseReplacement _ _ => rfl
  | _ =>
    dsimp only
    generalize
      (sbaApplyPlayerLosses
        (sbaApplyStartYourEngines g0.battlefield
          (sbaApplySiegeProtectors g0.battlefield
            (sbaApplySoulbondUnpair g0.battlefield g0 false).1
            (sbaApplySoulbondUnpair g0.battlefield g0 false).2).1
          (sbaApplySiegeProtectors g0.battlefield
            (sbaApplySoulbondUnpair g0.battlefield g0 false).1
            (sbaApplySoulbondUnpair g0.battlefield g0 false).2).2).1
        (sbaApplyStartYourEngines g0.battlefield
          (sbaApplySiegeProtectors g0.battlefield
            (sbaApplySoulbondUnpair g0.battlefield g0 false).1
            (sbaApplySoulbondUnpair g0.battlefield g0 false).2).1
          (sbaApplySiegeProtectors g0.battlefield
            (sbaApplySoulbondUnpair g0.battlefield g0 false).1
            (sbaApplySoulbondUnpair g0.battlefield g0 false).2).2).2) = s4
    cases s4.1.decideGameIfFinished with
    | some _ => rfl
    | none =>
      dsimp only
      cases (s4.1.pending != Pending.none) with
      | true => rfl
      | false =>
        exact hcongr g0 _ _ _ _ _ _ _ _ _ _ _ _ _ (sbaFortificationSpec_filterMap_tuple g0)

/-! ### 5. CR 613.7e / CR 701.3d / CR 704.5n–p Attachment & Unattachment Reducer Transitions -/

private theorem applyPermanentAttachEvent_attached_eq (g : Game) (att : EventObject)
    (host : ObjectId) (prev : Option ObjectId) (evIdx? : Option Nat) (i : Nat)
    (hidx : findEventObjectIdx? g att.id = some i) :
    let hi : i < g.objects.size := g.option_bind_findObjectIdx?_lt att.id i hidx
    let o := g.objects[i]
    let ts := g.timestamp + 1
    applyPermanentAttachEvent g (.attached att host prev) evIdx? =
      { g.setObjectAt i { o with
          attachedTo := some host
          attachedToPlayer := none
          timestamp := ts
          attachedEventIdx := evIdx?.map (host, ·) } hi rfl rfl with
        timestamp := ts } := by
  dsimp only [applyPermanentAttachEvent]
  split
  · rename_i j hj
    rw [hidx] at hj
    cases hj
    rfl
  · rename_i hnone
    rw [hidx] at hnone
    cases hnone

private theorem applyPermanentAttachEvent_unattached_eq (g : Game) (att : EventObject)
    (host : ObjectId) (evIdx? : Option Nat) (i : Nat)
    (hidx : findEventObjectIdx? g att.id = some i) :
    let hi : i < g.objects.size := g.option_bind_findObjectIdx?_lt att.id i hidx
    let o := g.objects[i]
    let st := if o.status.bestowed then { o.status with bestowed := false } else o.status
    applyPermanentAttachEvent g (.unattached att host) evIdx? =
      g.setObjectAt i { o with status := st, attachedTo := none, attachedEventIdx := none }
        hi rfl rfl := by
  dsimp only [applyPermanentAttachEvent]
  split
  · rename_i j hj
    rw [hidx] at hj
    cases hj
    rfl
  · rename_i hnone
    rw [hidx] at hnone
    cases hnone

private theorem applyPermanentAttachEvent_unattachedFromPlayer_eq (g : Game) (att : EventObject)
    (pl : PlayerId) (evIdx? : Option Nat) (i : Nat)
    (hidx : findEventObjectIdx? g att.id = some i) :
    let hi : i < g.objects.size := g.option_bind_findObjectIdx?_lt att.id i hidx
    let o := g.objects[i]
    applyPermanentAttachEvent g (.unattachedFromPlayer att pl) evIdx? =
      g.setObjectAt i { o with attachedToPlayer := none } hi rfl rfl := by
  dsimp only [applyPermanentAttachEvent]
  split
  · rename_i j hj
    rw [hidx] at hj
    cases hj
    rfl
  · rename_i hnone
    rw [hidx] at hnone
    cases hnone

/-- CR 613.7e / CR 701.3a,c: Applying `PermanentEvent.attached` sets `attachedTo := some host`,
clears `attachedToPlayer := none`, advances `timestamp := g.timestamp + 1`, and preserves
`o.zone`. -/
theorem applyPermanentAttachEvent_attached (g : Game) (att : EventObject) (host : ObjectId)
    (prev : Option ObjectId) (evIdx? : Option Nat) (i : Nat)
    (hidx : findEventObjectIdx? g att.id = some i) :
    let hi : i < g.objects.size := g.option_bind_findObjectIdx?_lt att.id i hidx
    let o := g.objects[i]
    let ts := g.timestamp + 1
    let g' := applyPermanentAttachEvent g (.attached att host prev) evIdx?
    g'.timestamp = ts ∧
    (g'.objects[i]'(by
      have hsz : g'.objects.size = g.objects.size := by
        simp [g', applyPermanentAttachEvent_attached_eq g att host prev evIdx? i hidx, Game.setObjectAt]
      omega)).attachedTo = some host ∧
    (g'.objects[i]'(by
      have hsz : g'.objects.size = g.objects.size := by
        simp [g', applyPermanentAttachEvent_attached_eq g att host prev evIdx? i hidx, Game.setObjectAt]
      omega)).attachedToPlayer = none ∧
    (g'.objects[i]'(by
      have hsz : g'.objects.size = g.objects.size := by
        simp [g', applyPermanentAttachEvent_attached_eq g att host prev evIdx? i hidx, Game.setObjectAt]
      omega)).timestamp = ts ∧
    (g'.objects[i]'(by
      have hsz : g'.objects.size = g.objects.size := by
        simp [g', applyPermanentAttachEvent_attached_eq g att host prev evIdx? i hidx, Game.setObjectAt]
      omega)).zone = o.zone := by
  simp [applyPermanentAttachEvent_attached_eq g att host prev evIdx? i hidx, Game.setObjectAt]

/-- CR 701.3d / CR 704.5n / CR 704.5p: Applying `PermanentEvent.unattached` clears
`attachedTo := none` while keeping the Fortification on its current zone (the battlefield). -/
theorem applyPermanentAttachEvent_unattached (g : Game) (att : EventObject) (host : ObjectId)
    (evIdx? : Option Nat) (i : Nat)
    (hidx : findEventObjectIdx? g att.id = some i) :
    let hi : i < g.objects.size := g.option_bind_findObjectIdx?_lt att.id i hidx
    let o := g.objects[i]
    let g' := applyPermanentAttachEvent g (.unattached att host) evIdx?
    (g'.objects[i]'(by
      have hsz : g'.objects.size = g.objects.size := by
        simp [g', applyPermanentAttachEvent_unattached_eq g att host evIdx? i hidx, Game.setObjectAt]
      omega)).attachedTo = none ∧
    (g'.objects[i]'(by
      have hsz : g'.objects.size = g.objects.size := by
        simp [g', applyPermanentAttachEvent_unattached_eq g att host evIdx? i hidx, Game.setObjectAt]
      omega)).zone = o.zone := by
  simp [applyPermanentAttachEvent_unattached_eq g att host evIdx? i hidx, Game.setObjectAt]

/-- CR 704.5n / CR 704.5p: Applying `PermanentEvent.unattachedFromPlayer` clears
`attachedToPlayer := none` while keeping the Equipment, Fortification, creature, battle, or
non-Aura permanent on its current zone (the battlefield). -/
theorem applyPermanentAttachEvent_unattachedFromPlayer (g : Game) (att : EventObject)
    (pl : PlayerId) (evIdx? : Option Nat) (i : Nat)
    (hidx : findEventObjectIdx? g att.id = some i) :
    let hi : i < g.objects.size := g.option_bind_findObjectIdx?_lt att.id i hidx
    let o := g.objects[i]
    let g' := applyPermanentAttachEvent g (.unattachedFromPlayer att pl) evIdx?
    (g'.objects[i]'(by
      have hsz : g'.objects.size = g.objects.size := by
        simp [g', applyPermanentAttachEvent_unattachedFromPlayer_eq g att pl evIdx? i hidx, Game.setObjectAt]
      omega)).attachedToPlayer = none ∧
    (g'.objects[i]'(by
      have hsz : g'.objects.size = g.objects.size := by
        simp [g', applyPermanentAttachEvent_unattachedFromPlayer_eq g att pl evIdx? i hidx, Game.setObjectAt]
      omega)).zone = o.zone := by
  simp [applyPermanentAttachEvent_unattachedFromPlayer_eq g att pl evIdx? i hidx, Game.setObjectAt]

end Game
end Mtg.Engine
