import Mtg.Engine.Card.CostManaPrint
import Mtg.Engine.Deck
import Mtg.Engine.Game.Continuations
import Mtg.Engine.Game.Interpreter.Permanent
import Mtg.Engine.Game.Interpreter.ContStep
import Mtg.Engine.Game.TriggerMatch.Tasks
import Mtg.Engine.Proofs.RulesAuraSwapLayer6

/-!
# CR 702.65 Aura Swap Runtime Proofs (`Mtg.Engine.Proofs.RulesAuraSwap`)

Re-exports `Mtg.Engine.Proofs.RulesAuraSwapLayer6` (AST, `AstFold`, `AstTransform`, Layer-3
`HasTextChange` functoriality, `ActivatedAbility.auraSwapAbility` structure & non-Equip/non-Fortify/
non-mana distinctness, `KeywordAbility.expand` / `expandAll` multi-instance expansion, CR 122.1b
counter absence, battlefield-only `keywordFunctionsInZone`, and CR 613.1f Layer-6 removal &
agreement) and proves runtime contracts covering **CR 702.65a** and **CR 702.65b** (along with
their CR 111.7, CR 303.4d/f/g/i, CR 304.4, CR 307.4, CR 310.10, CR 400.3, CR 701.12a/d/e,
CR 702.16c, CR 702.26b, CR 712.8a, CR 800.4a, and CR 903.4 interactions):

- **CR 903.4 Commander color identity & canonical empty-cost `ToOracle` rendering**
  (`Deck.lean`, `Card/CostManaPrint.lean`): `keywordColors (.auraSwap c) = costSpecColors c`
  and wildcard empty-cost rendering (`"aura swap"` / `"Aura swap"`).
- **CR 702.65a–b source eligibility (`Game.auraSwapCanExchangeSource`)**:
  - Exact characterization: living controller (CR 800.4a), phased-in battlefield permanent
    (CR 702.26b), and owner equality `src.owner = ctrl` (CR 702.65b Example 2 / CR 400.3 / CR 701.12d)
  - Token permanents owned by `ctrl` satisfy source eligibility (CR 111.7 / 702.65a).
- **CR 702.65a–b prospective Aura entry & attachment legality (`Game.auraSwapProbe`,
  `Game.auraSwapProbeLegalAttachment`, `Game.auraSwapHandCardLegal`, `Game.auraSwapCandidates`)**:
  - Exact prospective battlefield fields (`zone = .battlefield`, `controller = some ctrl`,
    `defaultController = some ctrl`, `faceDown = false`, `phasedOut = false`, fresh `ObjectId`)
  - Complete negative exclusions: ineligible source, card not in `ctrl`'s hand, non-discardable
    token/non-card, non-Aura front face (CR 712.8a / 702.103a), creature Aura (CR 303.4d),
    Battle Aura (CR 310.10), instant/sorcery (CR 304.4 / 307.4), illegal object host
    (CR 702.65b Example 1 / CR 303.4i / CR 702.16c), illegal player host, and self-attachment
    exclusion in `auraSwapUnattachedObjHosts`
  - Exact biconditionals for object-attached (CR 701.12e), player-attached (CR 701.12e), and
    unattached (CR 303.4f–g) sources, plus exact `auraSwapCandidates` membership characterization.
- **CR 702.65b no-effect atomicity, pause-safe completion, & resolution dispatch
  (`Game.auraSwapIncomingRedirected`, `Game.executeAuraSwap`, `Game.finishAuraSwap`,
  `Game.finishAuraSwapOutgoing`, `Game.beginAuraSwapAttachStep`, `Game.stepWorkStepWith`,
  `Game.deliverObjectsChoice`, `Game.deliverModeChoice`)**:
  - Missing source, missing hand card, illegal hand card, mismatched attachment vs. attached `src`
    (CR 701.12e), illegal host attachment, and incoming zone-change redirection (e.g.
    `StaticReplacementSpec.exileIfNotCast`) all return `(g, some false)` leaving `g` completely
    unchanged
  - `finishAuraSwap` checks `followMovedToZone? handCardId (· == .battlefield)` after interactive
    ETB pauses, skipping the outgoing return and delivering `{ succeeded := false }` whenever the
    incoming Aura did not enter the battlefield (or `srcId` is no longer on the battlefield), and
    returning `srcId` to `ctrl`'s hand (chaining `WorkStep.finishAuraSwapOutgoing` on outgoing
    replacement pause) when both halves can complete
  - Trampoline dispatch theorems for `WorkStep.finishAuraSwap` and `WorkStep.finishAuraSwapOutgoing`
  - `beginAuraSwapAttachStep` delegates attached object/player sources directly to `executeAuraSwap`
    and leaves `g` unchanged on illegal picks
  - Exact continuation delivery for `.auraSwapPick`, `.auraSwapAttachObj`, and `.auraSwapAttachAny`.
-/

namespace Mtg.Engine

private local instance instLawfulBEqPlayerIdAuraSwap : LawfulBEq PlayerId where
  eq_of_beq {a b} h := by
    cases a; cases b
    exact congrArg PlayerId.mk (beq_iff_eq.mp h)
  rfl {a} := by
    cases a with
    | mk idx => exact beq_self_eq_true idx

private local instance instLawfulBEqObjectIdAuraSwap : LawfulBEq ObjectId where
  eq_of_beq {a b} h := by
    cases a; cases b
    exact congrArg ObjectId.mk (beq_iff_eq.mp h)
  rfl {a} := by
    cases a with
    | mk idx => exact beq_self_eq_true idx

private local instance instLawfulBEqZoneAuraSwap : LawfulBEq Zone where
  eq_of_beq {a b} h := by
    cases a <;> cases b <;> first | rfl | (simp only [BEq.beq, instBEqZone.beq] at h; try contradiction)
    all_goals exact congrArg _ (beq_iff_eq.mp h)
  rfl {a} := by
    cases a with
    | library p | hand p | graveyard p | outside p => exact beq_self_eq_true p
    | battlefield | stack | exile | command | ante => rfl

/-! ### 1. CR 903.4 Commander Color Identity & Canonical `ToOracle` Rendering -/

/-- CR 903.4: Mana symbols inside `Aura swap [cost]` contribute to Commander color identity via
`keywordColors`. -/
theorem keywordColors_auraSwap (c : CostSpec) :
    keywordColors (.auraSwap c) = costSpecColors c := rfl

/-- Wildcard empty-cost `.auraSwap {}` renders as bare `"aura swap"` when uncapitalized and
`"Aura swap"` when capitalized (used by `"loses aura swap"` and bare keyword references). -/
theorem toOracleStr_auraSwap_empty :
    KeywordAbility.toOracleStr { capitalize := false } (.auraSwap {}) = "aura swap" ∧
    KeywordAbility.toOracleStr { capitalize := true } (.auraSwap {}) = "Aura swap" :=
  ⟨rfl, rfl⟩

/-! ### 2. CR 702.65a–b Source Eligibility (`Game.auraSwapCanExchangeSource`) -/

namespace Game

/-- CR 702.65a–b / CR 400.3 / CR 701.12d / CR 702.26b / CR 800.4a: Exact characterization of
`Game.auraSwapCanExchangeSource`. -/
theorem auraSwapCanExchangeSource_iff (g : Game) (ctrl : PlayerId) (src : GameObject) :
    g.auraSwapCanExchangeSource ctrl src = true ↔
      g.stillInGame ctrl = true ∧ src.isOnBattlefield = true ∧ src.owner = ctrl := by
  unfold auraSwapCanExchangeSource
  simp only [Bool.and_eq_true, beq_iff_eq, and_assoc]

/-- CR 800.4a / CR 702.65b: A player who has left the game cannot complete Aura swap. -/
theorem auraSwapCanExchangeSource_false_of_departed (g : Game) (ctrl : PlayerId) (src : GameObject)
    (hdep : g.stillInGame ctrl = false) :
    g.auraSwapCanExchangeSource ctrl src = false := by
  simp [auraSwapCanExchangeSource, hdep]

/-- CR 702.65b / CR 702.26b: A permanent that is no longer on the battlefield (or is phased out)
cannot complete Aura swap. -/
theorem auraSwapCanExchangeSource_false_of_not_on_battlefield (g : Game) (ctrl : PlayerId)
    (src : GameObject) (hoff : src.isOnBattlefield = false) :
    g.auraSwapCanExchangeSource ctrl src = false := by
  simp [auraSwapCanExchangeSource, hoff]

/-- CR 702.65b Example 2 / CR 400.3 / CR 701.12d: If you control an Aura with Aura swap that you
do not own (`src.owner ≠ ctrl`), it cannot enter your hand, so the exchange cannot be completed. -/
theorem auraSwapCanExchangeSource_false_of_not_owner (g : Game) (ctrl : PlayerId)
    (src : GameObject) (hne : src.owner ≠ ctrl) :
    g.auraSwapCanExchangeSource ctrl src = false := by
  have hbeq : (src.owner == ctrl) = false := by
    cases h : (src.owner == ctrl) with
    | false => rfl
    | true => exact absurd (beq_iff_eq.mp h) hne
  simp [auraSwapCanExchangeSource, hbeq]

/-- CR 111.7 / CR 702.65a: Ownership, battlefield presence, and living controller are unaffected
by whether `src` is a token permanent (`isToken = true`); a token Aura owned by `ctrl` passes
source eligibility (moving to hand and then ceasing to exist as a CR 704.5d SBA). -/
theorem auraSwapCanExchangeSource_token_allowed (g : Game) (ctrl : PlayerId) (src : GameObject)
    (hlive : g.stillInGame ctrl = true) (hbf : src.isOnBattlefield = true)
    (hown : src.owner = ctrl) :
    g.auraSwapCanExchangeSource ctrl { src with printed := { src.printed with isToken := true } } = true := by
  simpa [auraSwapCanExchangeSource, GameObject.isOnBattlefield, hlive, hown] using hbf

/-! ### 3. CR 702.65a–b Prospective Entry & Hand-Card Legality -/

/-- Exact structural fields of `Game.auraSwapProbe`. -/
theorem auraSwapProbe_fields (g : Game) (ctrl : PlayerId) (src handCard : GameObject) :
    let p := g.auraSwapProbe ctrl src handCard
    p.id = ⟨g.nextObjectId⟩ ∧
    p.zone = .battlefield ∧
    p.controller = some ctrl ∧
    p.defaultController = some ctrl ∧
    p.attachedTo = src.attachedTo ∧
    p.attachedToPlayer = src.attachedToPlayer ∧
    p.status.faceDown = false ∧
    p.status.phasedOut = false ∧
    p.printed = handCard.printed ∧
    p.owner = handCard.owner :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- CR 701.12a / CR 303.4d: `auraSwapUnattachedObjHosts` never includes `srcId` itself because
`srcId` leaves the battlefield simultaneously with the incoming Aura entering. -/
theorem auraSwapUnattachedObjHosts_excludes_self (g : Game) (srcId : ObjectId)
    (probeAura : GameObject) (h : GameObject)
    (hmem : h ∈ g.auraSwapUnattachedObjHosts srcId probeAura) :
    h.id ≠ srcId := by
  unfold auraSwapUnattachedObjHosts at hmem
  have hpred := (Array.mem_filter.mp hmem).2
  simp only [Bool.and_eq_true, bne_iff_ne] at hpred
  exact hpred.1

/-- CR 702.65b: An ineligible source permanent immediately rejects every hand card. -/
theorem auraSwapHandCardLegal_false_of_source_ineligible (g : Game) (ctrl : PlayerId)
    (src handCard : GameObject) (hsrc : g.auraSwapCanExchangeSource ctrl src = false) :
    g.auraSwapHandCardLegal ctrl src handCard = false := by
  simp [auraSwapHandCardLegal, hsrc]

/-- CR 702.65a: A card not currently in `ctrl`'s hand cannot be swapped in. -/
theorem auraSwapHandCardLegal_false_of_not_in_hand (g : Game) (ctrl : PlayerId)
    (src handCard : GameObject) (hzone : handCard.zone ≠ Zone.hand ctrl) :
    g.auraSwapHandCardLegal ctrl src handCard = false := by
  have hbne : (handCard.zone != Zone.hand ctrl) = true := bne_iff_ne.mpr hzone
  unfold auraSwapHandCardLegal
  cases h : g.auraSwapCanExchangeSource ctrl src <;> simp [hbne]

/-- CR 702.65a: A non-discardable object (e.g. token) in hand cannot be swapped in as an Aura card. -/
theorem auraSwapHandCardLegal_false_of_not_discardable (g : Game) (ctrl : PlayerId)
    (src handCard : GameObject) (hnd : isDiscardableCard handCard = false) :
    g.auraSwapHandCardLegal ctrl src handCard = false := by
  unfold auraSwapHandCardLegal
  cases h : g.auraSwapCanExchangeSource ctrl src <;> simp [hnd]

/-- CR 702.65a / CR 712.8a / CR 702.103a: A card in hand without front-face subtype `Aura`
(including Bestow creature cards and MDFCs whose Aura face is only on the back) cannot be
exchanged via Aura swap. -/
theorem auraSwapHandCardLegal_false_of_not_aura_card (g : Game) (ctrl : PlayerId)
    (src handCard : GameObject) (hna : g.hasSubtype handCard .aura = false) :
    g.auraSwapHandCardLegal ctrl src handCard = false := by
  unfold auraSwapHandCardLegal
  cases h1 : g.auraSwapCanExchangeSource ctrl src <;>
    cases h2 : (handCard.zone != Zone.hand ctrl || !isDiscardableCard handCard) <;>
    simp [hna]

/-- CR 303.4d / CR 702.65b: An Aura card that would enter the battlefield as a creature cannot
enchant anything and therefore cannot complete Aura swap. -/
theorem auraSwapHandCardLegal_false_of_creature_probe (g : Game) (ctrl : PlayerId)
    (src handCard : GameObject)
    (hcr : g.isCreature (g.auraSwapProbe ctrl src handCard) = true) :
    g.auraSwapHandCardLegal ctrl src handCard = false := by
  unfold auraSwapHandCardLegal
  cases h1 : g.auraSwapCanExchangeSource ctrl src <;>
    cases h2 : (handCard.zone != Zone.hand ctrl || !isDiscardableCard handCard) <;>
    cases h3 : g.hasSubtype handCard .aura <;>
    simp [hcr]

/-- CR 310.10 / CR 702.65b: An Aura card that would enter the battlefield as a Battle cannot be
attached and therefore cannot complete Aura swap. -/
theorem auraSwapHandCardLegal_false_of_battle_probe (g : Game) (ctrl : PlayerId)
    (src handCard : GameObject)
    (hbt : g.isBattle (g.auraSwapProbe ctrl src handCard) = true) :
    g.auraSwapHandCardLegal ctrl src handCard = false := by
  unfold auraSwapHandCardLegal
  cases h1 : g.auraSwapCanExchangeSource ctrl src <;>
    cases h2 : (handCard.zone != Zone.hand ctrl || !isDiscardableCard handCard) <;>
    cases h3 : g.hasSubtype handCard .aura <;>
    simp [hbt]

/-- CR 304.4 / CR 307.4 / CR 702.65b: An instant or sorcery cannot enter the battlefield and
therefore cannot complete Aura swap. -/
theorem auraSwapHandCardLegal_false_of_instantOrSorcery_probe (g : Game) (ctrl : PlayerId)
    (src handCard : GameObject)
    (his : g.isInstantOrSorcery (g.auraSwapProbe ctrl src handCard) = true) :
    g.auraSwapHandCardLegal ctrl src handCard = false := by
  unfold auraSwapHandCardLegal
  cases h1 : g.auraSwapCanExchangeSource ctrl src <;>
    cases h2 : (handCard.zone != Zone.hand ctrl || !isDiscardableCard handCard) <;>
    cases h3 : g.hasSubtype handCard .aura <;>
    simp [his]

/-- CR 702.65a–b / CR 701.12e / CR 303.4d,i / CR 702.16c: Exact biconditional for
`auraSwapHandCardLegal` when `src` is attached to an object (`src.attachedTo = some hostId`). -/
theorem auraSwapHandCardLegal_attachedObj_iff (g : Game) (ctrl : PlayerId)
    (src handCard : GameObject) (hostId : ObjectId) (hatt : src.attachedTo = some hostId) :
    let probe := g.auraSwapProbe ctrl src handCard
    g.auraSwapHandCardLegal ctrl src handCard = true ↔
      g.auraSwapCanExchangeSource ctrl src = true ∧
      handCard.zone = Zone.hand ctrl ∧
      isDiscardableCard handCard = true ∧
      g.hasSubtype handCard .aura = true ∧
      g.isAura probe = true ∧
      g.isCreature probe = false ∧
      g.isBattle probe = false ∧
      g.isInstantOrSorcery probe = false ∧
      ∃ host, g.findObject? hostId = some host ∧ host.id ≠ src.id ∧
        g.auraObjCanEnchant host probe = true := by
  dsimp only
  unfold auraSwapHandCardLegal
  rw [hatt]
  cases hf : g.findObject? hostId with
  | none =>
    simp [hf, bne_iff_ne, Bool.or_eq_true]
  | some host =>
    simp [hf, bne_iff_ne, Bool.or_eq_true, Bool.and_eq_true, and_assoc]

/-- CR 702.65b Example 1 / CR 303.4i / CR 702.16c: When `src` is attached to `host` and
`probe` cannot legally enchant `host`, `auraSwapHandCardLegal` is `false`. -/
theorem auraSwapHandCardLegal_attachedObj_false_of_illegal_host (g : Game) (ctrl : PlayerId)
    (src handCard host : GameObject) (hatt : src.attachedTo = some host.id)
    (hfind : g.findObject? host.id = some host)
    (hill : g.auraObjCanEnchant host (g.auraSwapProbe ctrl src handCard) = false) :
    g.auraSwapHandCardLegal ctrl src handCard = false := by
  cases h : g.auraSwapHandCardLegal ctrl src handCard with
  | false => rfl
  | true =>
    have hiff := (auraSwapHandCardLegal_attachedObj_iff g ctrl src handCard host.id hatt).mp h
    rcases hiff.2.2.2.2.2.2.2.2 with ⟨host', hf', _, hcan⟩
    rw [hfind] at hf'
    cases Option.some.inj hf'
    rw [hill] at hcan
    exact absurd hcan (by decide)

/-- CR 702.65a–b / CR 701.12e / CR 303.4d,i: Exact biconditional for `auraSwapHandCardLegal`
when `src` is attached to a player (`src.attachedTo = none ∧ src.attachedToPlayer = some hostP`). -/
theorem auraSwapHandCardLegal_attachedPlayer_iff (g : Game) (ctrl : PlayerId)
    (src handCard : GameObject) (hostP : PlayerId)
    (hnoObj : src.attachedTo = none) (hattP : src.attachedToPlayer = some hostP) :
    let probe := g.auraSwapProbe ctrl src handCard
    g.auraSwapHandCardLegal ctrl src handCard = true ↔
      g.auraSwapCanExchangeSource ctrl src = true ∧
      handCard.zone = Zone.hand ctrl ∧
      isDiscardableCard handCard = true ∧
      g.hasSubtype handCard .aura = true ∧
      g.isAura probe = true ∧
      g.isCreature probe = false ∧
      g.isBattle probe = false ∧
      g.isInstantOrSorcery probe = false ∧
      g.auraObjCanEnchantPlayer hostP probe = true := by
  dsimp only
  unfold auraSwapHandCardLegal
  rw [hnoObj, hattP]
  simp [bne_iff_ne, Bool.or_eq_true, Bool.and_eq_true, and_assoc]

/-- CR 702.65a–b / CR 303.4f–g: Exact biconditional for `auraSwapHandCardLegal` when `src` is
unattached (`src.attachedTo = none ∧ src.attachedToPlayer = none`): legal iff `probe` has at least
one legal permanent/object host (other than `src.id`) or legal player host. -/
theorem auraSwapHandCardLegal_unattached_iff (g : Game) (ctrl : PlayerId)
    (src handCard : GameObject)
    (hnoObj : src.attachedTo = none) (hnoPl : src.attachedToPlayer = none) :
    let probe := g.auraSwapProbe ctrl src handCard
    g.auraSwapHandCardLegal ctrl src handCard = true ↔
      g.auraSwapCanExchangeSource ctrl src = true ∧
      handCard.zone = Zone.hand ctrl ∧
      isDiscardableCard handCard = true ∧
      g.hasSubtype handCard .aura = true ∧
      g.isAura probe = true ∧
      g.isCreature probe = false ∧
      g.isBattle probe = false ∧
      g.isInstantOrSorcery probe = false ∧
      ((g.auraSwapUnattachedObjHosts src.id probe).isEmpty = false ∨
        (g.auraSwapUnattachedPlayerHosts probe).isEmpty = false) := by
  dsimp only
  unfold auraSwapHandCardLegal
  rw [hnoObj, hnoPl]
  simp [bne_iff_ne, Bool.or_eq_true, Bool.and_eq_true, and_assoc]

/-- CR 702.65b Example 2: When `src` fails `auraSwapCanExchangeSource` (e.g. controlled but not
owned, departed, or off-battlefield), `auraSwapCandidates` is empty. -/
theorem auraSwapCandidates_empty_of_source_ineligible (g : Game) (ctrl : PlayerId)
    (src : GameObject) (hsrc : g.auraSwapCanExchangeSource ctrl src = false) :
    g.auraSwapCandidates ctrl src = #[] := by
  simp [auraSwapCandidates, hsrc]

/-- CR 702.65a–b: Exact membership characterization of `Game.auraSwapCandidates`. -/
theorem auraSwapCandidates_mem_iff (g : Game) (ctrl : PlayerId) (src : GameObject)
    (hid : ObjectId) :
    hid ∈ g.auraSwapCandidates ctrl src ↔
      g.auraSwapCanExchangeSource ctrl src = true ∧
      (∃ pl, g.findPlayer? ctrl = some pl ∧ hid ∈ pl.hand) ∧
      (∃ handCard, g.findObject? hid = some handCard ∧ g.auraSwapHandCardLegal ctrl src handCard = true) := by
  unfold auraSwapCandidates
  cases hsrc : g.auraSwapCanExchangeSource ctrl src with
  | false => simp
  | true =>
    simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, true_and]
    cases hpl : g.findPlayer? ctrl with
    | none => simp
    | some pl =>
      simp only [Option.map_some, Option.getD_some, Array.mem_filter, Option.some.injEq,
        exists_eq_left']
      constructor
      · intro ⟨hmem, hany⟩
        cases hf : g.findObject? hid with
        | none => simp [hf] at hany
        | some hc =>
          simp only [hf, Option.any_some] at hany
          exact ⟨hmem, hc, rfl, hany⟩
      · intro ⟨hmem, hc, hf, hleg⟩
        exact ⟨hmem, by simp [hf, hleg]⟩

/-! ### 4. CR 702.65b Atomicity, No-Effect Guards, Pause-Safe Completion, & Continuation Delivery -/

/-- CR 702.65b: If `replaceZoneMove` unconditionally redirects `handCard` away from `.battlefield`
(e.g. via `StaticReplacementSpec.exileIfNotCast`), `auraSwapIncomingRedirected` returns `true`. -/
theorem auraSwapIncomingRedirected_of_dest_ne (g : Game) (ctrl : PlayerId)
    (handCard : GameObject) (cause : EventCause)
    (hdest : (g.replaceZoneMove handCard (g.snapshot handCard) .battlefield
      (verb := some .put) (actor := some ctrl)
      (preBattlefield := some g.battlefield) (cause := some cause)).dest ≠ .battlefield) :
    g.auraSwapIncomingRedirected ctrl handCard cause = true := by
  unfold auraSwapIncomingRedirected
  have hne : ((g.replaceZoneMove handCard (g.snapshot handCard) .battlefield
      (verb := some .put) (actor := some ctrl)
      (preBattlefield := some g.battlefield) (cause := some cause)).dest != .battlefield) = true := by
    simp [bne_iff_ne, hdest]
  simp [hne]

/-- CR 702.65b: If `srcId` no longer exists, `executeAuraSwap` is a strict no-op returning
`(g, some false)`. -/
theorem executeAuraSwap_missing_src_noop (g : Game) (ctrl : PlayerId) (srcId handCardId : ObjectId)
    (attachObj? : Option ObjectId) (attachPlayer? : Option PlayerId) (cause : EventCause)
    (hmiss : g.findObject? srcId = none) :
    g.executeAuraSwap ctrl srcId handCardId attachObj? attachPlayer? cause = (g, some false) := by
  simp [executeAuraSwap, hmiss]

/-- CR 702.65b: If `handCardId` no longer exists, `executeAuraSwap` is a strict no-op returning
`(g, some false)`. -/
theorem executeAuraSwap_missing_hand_noop (g : Game) (ctrl : PlayerId) (srcId handCardId : ObjectId)
    (attachObj? : Option ObjectId) (attachPlayer? : Option PlayerId) (cause : EventCause)
    (hmiss : g.findObject? handCardId = none) :
    g.executeAuraSwap ctrl srcId handCardId attachObj? attachPlayer? cause = (g, some false) := by
  unfold executeAuraSwap
  cases g.findObject? srcId <;> simp [hmiss]

/-- CR 702.65b: If `handCard` is not legal for Aura swap with `src`, `executeAuraSwap` leaves `g`
unchanged and returns `(g, some false)`. -/
theorem executeAuraSwap_illegal_noop (g : Game) (ctrl : PlayerId)
    (src handCard : GameObject) (attachObj? : Option ObjectId) (attachPlayer? : Option PlayerId)
    (cause : EventCause)
    (hfSrc : g.findObject? src.id = some src)
    (hfHand : g.findObject? handCard.id = some handCard)
    (hill : g.auraSwapHandCardLegal ctrl src handCard = false) :
    g.executeAuraSwap ctrl src.id handCard.id attachObj? attachPlayer? cause = (g, some false) := by
  simp [executeAuraSwap, hfSrc, hfHand, hill]

/-- CR 701.12e / CR 702.65b: If `src` is attached to `hostId` and `executeAuraSwap` is given a
different object host (`attachObj? ≠ some hostId`), `executeAuraSwap` refuses and returns
`(g, some false)`. -/
theorem executeAuraSwap_attachedObj_mismatch_noop (g : Game) (ctrl : PlayerId)
    (src handCard : GameObject) (hostId : ObjectId)
    (attachObj? : Option ObjectId) (attachPlayer? : Option PlayerId) (cause : EventCause)
    (hfSrc : g.findObject? src.id = some src)
    (hfHand : g.findObject? handCard.id = some handCard)
    (hatt : src.attachedTo = some hostId)
    (hmis : attachObj? ≠ some hostId) :
    g.executeAuraSwap ctrl src.id handCard.id attachObj? attachPlayer? cause = (g, some false) := by
  unfold executeAuraSwap
  rw [hfSrc, hfHand]
  cases hleg : g.auraSwapHandCardLegal ctrl src handCard with
  | false => simp [hleg]
  | true =>
    have hbeq : (attachObj? == some hostId) = false := by
      cases h : (attachObj? == some hostId) with
      | false => rfl
      | true => exact absurd (beq_iff_eq.mp h) hmis
    simp [hleg, hatt, hbeq]

/-- CR 303.4i / CR 702.65b: If the specified attachment is illegal for `probe` (including both
`attachObj? = none` and `attachPlayer? = none`), `executeAuraSwap` returns `(g, some false)`
unchanged. -/
theorem executeAuraSwap_illegal_attachment_noop (g : Game) (ctrl : PlayerId)
    (src handCard : GameObject) (attachObj? : Option ObjectId) (attachPlayer? : Option PlayerId)
    (cause : EventCause)
    (hfSrc : g.findObject? src.id = some src)
    (hfHand : g.findObject? handCard.id = some handCard)
    (hill : g.auraSwapProbeLegalAttachment src.id (g.auraSwapProbe ctrl src handCard)
      attachObj? attachPlayer? = false) :
    g.executeAuraSwap ctrl src.id handCard.id attachObj? attachPlayer? cause = (g, some false) := by
  unfold executeAuraSwap
  rw [hfSrc, hfHand]
  cases hleg : g.auraSwapHandCardLegal ctrl src handCard <;> simp [hill]

/-- CR 702.65b / CR 701.12a: If a zone-change replacement unconditionally redirects the incoming
Aura away from `.battlefield` (e.g. `exileIfNotCast`), `executeAuraSwap` leaves `g` completely
unchanged (both cards stay in their original zones) and returns `(g, some false)`. -/
theorem executeAuraSwap_redirected_noop (g : Game) (ctrl : PlayerId)
    (src handCard : GameObject) (attachObj? : Option ObjectId) (attachPlayer? : Option PlayerId)
    (cause : EventCause)
    (hfSrc : g.findObject? src.id = some src)
    (hfHand : g.findObject? handCard.id = some handCard)
    (hred : g.auraSwapIncomingRedirected ctrl handCard cause = true) :
    g.executeAuraSwap ctrl src.id handCard.id attachObj? attachPlayer? cause = (g, some false) := by
  unfold executeAuraSwap
  rw [hfSrc, hfHand]
  cases hleg : g.auraSwapHandCardLegal ctrl src handCard <;> simp [hred]

/-- CR 702.65b / CR 701.12a: When a paused incoming Aura swap fails to land `handCardId` on the
battlefield (`followMovedToZone? = none`), `finishAuraSwap` skips returning `srcId` to hand and
delivers `{ succeeded := false }`. -/
theorem finishAuraSwap_notEntered_skips_outgoing (g : Game) (ctrl : PlayerId)
    (srcId handCardId : ObjectId) (srcName handName : String) (cause : EventCause)
    (hmiss : g.followMovedToZone? handCardId (· == .battlefield) = none) :
    g.finishAuraSwap ctrl srcId handCardId srcName handName cause =
      (g.deliverStepOutcomeToInterp? { succeeded := false }).getD g := by
  simp [finishAuraSwap, hmiss]

/-- CR 702.65b / CR 701.12a: If `srcId` no longer exists when `finishAuraSwap` resumes, it skips
moving `srcId` and delivers `{ succeeded := false }`. -/
theorem finishAuraSwap_missing_src_skips_outgoing (g : Game) (ctrl : PlayerId)
    (srcId handCardId : ObjectId) (srcName handName : String) (cause : EventCause)
    (hmiss : g.findObject? srcId = none) :
    g.finishAuraSwap ctrl srcId handCardId srcName handName cause =
      (g.deliverStepOutcomeToInterp? { succeeded := false }).getD g := by
  unfold finishAuraSwap
  cases g.followMovedToZone? handCardId (· == .battlefield) <;> simp [hmiss]

/-- CR 702.65b / CR 701.12a: If `src` is no longer phased-in on the battlefield when
`finishAuraSwap` resumes, it skips returning `src` and delivers `{ succeeded := false }`. -/
theorem finishAuraSwap_offBattlefield_src_skips_outgoing (g : Game) (ctrl : PlayerId)
    (src : GameObject) (handCardId : ObjectId) (srcName handName : String) (cause : EventCause)
    (hfSrc : g.findObject? src.id = some src)
    (hoff : src.isOnBattlefield = false) :
    g.finishAuraSwap ctrl src.id handCardId srcName handName cause =
      (g.deliverStepOutcomeToInterp? { succeeded := false }).getD g := by
  unfold finishAuraSwap
  cases g.followMovedToZone? handCardId (· == .battlefield) <;> simp [hfSrc, hoff]

/-- CR 702.65a / CR 616.1: When `handCardId` entered the battlefield (`followMovedToZone? = some _`)
and `src` is still phased-in on the battlefield, `finishAuraSwap` returns `src` to `ctrl`'s hand
(chaining `WorkStep.finishAuraSwapOutgoing` on outgoing replacement pause, or completing logging
and `{ succeeded := true }` delivery synchronously). -/
theorem finishAuraSwap_entered_returns_src (g : Game) (ctrl : PlayerId)
    (src entered : GameObject) (handCardId : ObjectId) (srcName handName : String)
    (cause : EventCause)
    (hent : g.followMovedToZone? handCardId (· == .battlefield) = some entered)
    (hfSrc : g.findObject? src.id = some src)
    (hon : src.isOnBattlefield = true) :
    g.finishAuraSwap ctrl src.id handCardId srcName handName cause =
      let (g1, _) := g.move src.id (.hand ctrl) none
        (verb := some .returnToHand) (actor := some ctrl) (cause := some cause)
      if g1.sbaPaused then
        g1.chainWork (.finishAuraSwapOutgoing ctrl srcName handName)
      else
        g1.finishAuraSwapOutgoing ctrl srcName handName := by
  simp [finishAuraSwap, hent, hfSrc, hon]

/-- CR 702.65a–b: Trampoline dispatch for `WorkStep.finishAuraSwap` delegates directly to
`Game.finishAuraSwap`. -/
theorem stepWorkStepWith_finishAuraSwap_as (g : Game) (drain : TrampolineDrain)
    (ctrl : PlayerId) (srcId handCardId : ObjectId) (srcName handName : String)
    (cause : EventCause) :
    g.stepWorkStepWith drain (.finishAuraSwap ctrl srcId handCardId srcName handName cause) =
      g.finishAuraSwap ctrl srcId handCardId srcName handName cause :=
  g.stepWorkStepWith_finishAuraSwap drain ctrl srcId handCardId srcName handName cause

/-- CR 702.65a: Trampoline dispatch for `WorkStep.finishAuraSwapOutgoing` delegates directly to
`Game.finishAuraSwapOutgoing`. -/
theorem stepWorkStepWith_finishAuraSwapOutgoing_as (g : Game) (drain : TrampolineDrain)
    (ctrl : PlayerId) (srcName handName : String) :
    g.stepWorkStepWith drain (.finishAuraSwapOutgoing ctrl srcName handName) =
      g.finishAuraSwapOutgoing ctrl srcName handName :=
  g.stepWorkStepWith_finishAuraSwapOutgoing drain ctrl srcName handName

/-- CR 702.65b: `beginAuraSwapAttachStep` is a strict no-op returning `(g, #[], some false)` when
`handCard` fails `auraSwapHandCardLegal`. -/
theorem beginAuraSwapAttachStep_illegal_noop (g : Game) (ctrl : PlayerId)
    (src handCard : GameObject) (cause : EventCause)
    (hfSrc : g.findObject? src.id = some src)
    (hfHand : g.findObject? handCard.id = some handCard)
    (hill : g.auraSwapHandCardLegal ctrl src handCard = false) :
    g.beginAuraSwapAttachStep ctrl src.id handCard.id cause = (g, #[], some false) := by
  simp [beginAuraSwapAttachStep, hfSrc, hfHand, hill]

/-- CR 702.65a / CR 701.12e: When `src` is attached to `hostId` and `handCard` is legal,
`beginAuraSwapAttachStep` delegates directly to `executeAuraSwap ... (some hostId) none` with no
extra prompt. -/
theorem beginAuraSwapAttachStep_attachedObj_eq (g : Game) (ctrl : PlayerId)
    (src handCard : GameObject) (hostId : ObjectId) (cause : EventCause)
    (hfSrc : g.findObject? src.id = some src)
    (hfHand : g.findObject? handCard.id = some handCard)
    (hleg : g.auraSwapHandCardLegal ctrl src handCard = true)
    (hatt : src.attachedTo = some hostId) :
    let (g1, doneOk?) := g.executeAuraSwap ctrl src.id handCard.id (some hostId) none cause
    g.beginAuraSwapAttachStep ctrl src.id handCard.id cause = (g1, #[], doneOk?) := by
  simp [beginAuraSwapAttachStep, hfSrc, hfHand, hleg, hatt]

/-- CR 702.65a / CR 701.12e: When `src` is attached to player `hostP` and `handCard` is legal,
`beginAuraSwapAttachStep` delegates directly to `executeAuraSwap ... none (some hostP)` with no
extra prompt. -/
theorem beginAuraSwapAttachStep_attachedPlayer_eq (g : Game) (ctrl : PlayerId)
    (src handCard : GameObject) (hostP : PlayerId) (cause : EventCause)
    (hfSrc : g.findObject? src.id = some src)
    (hfHand : g.findObject? handCard.id = some handCard)
    (hleg : g.auraSwapHandCardLegal ctrl src handCard = true)
    (hnoObj : src.attachedTo = none) (hattP : src.attachedToPlayer = some hostP) :
    let (g1, doneOk?) := g.executeAuraSwap ctrl src.id handCard.id none (some hostP) cause
    g.beginAuraSwapAttachStep ctrl src.id handCard.id cause = (g1, #[], doneOk?) := by
  simp [beginAuraSwapAttachStep, hfSrc, hfHand, hleg, hnoObj, hattP]

/-- Delivering chosen object IDs to a suspended `.onObjectsChoice (.auraSwapPick srcId cause)`
continuation populates `chosen? := some ids`. -/
theorem deliverObjectsChoice_auraSwapPick (g : Game) (st : InterpState)
    (srcId : ObjectId) (cause : EventCause) (ids : Array ObjectId)
    (htop : g.topInterp? = some st)
    (hback : st.stack.back? = some (.onObjectsChoice (.auraSwapPick srcId cause) none)) :
    g.deliverObjectsChoice ids =
      g.updateTopInterp { st with stack := st.stack.pop.push (.onObjectsChoice (.auraSwapPick srcId cause) (some ids)) } := by
  unfold deliverObjectsChoice modifyTopInterpCont
  simp [htop, hback]

/-- Delivering chosen object IDs to a suspended `.onObjectsChoice (.auraSwapAttachObj ..)`
continuation populates `chosen? := some ids`. -/
theorem deliverObjectsChoice_auraSwapAttachObj (g : Game) (st : InterpState)
    (srcId handCardId : ObjectId) (cause : EventCause) (ids : Array ObjectId)
    (htop : g.topInterp? = some st)
    (hback : st.stack.back? = some (.onObjectsChoice (.auraSwapAttachObj srcId handCardId cause) none)) :
    g.deliverObjectsChoice ids =
      g.updateTopInterp { st with stack := st.stack.pop.push (.onObjectsChoice (.auraSwapAttachObj srcId handCardId cause) (some ids)) } := by
  unfold deliverObjectsChoice modifyTopInterpCont
  simp [htop, hback]

/-- Delivering a mode index to a suspended `.ext (.auraSwapAttachAny ..)` continuation populates
`chosenIdx? := some idx`. -/
theorem deliverModeChoice_auraSwapAttachAny (g : Game) (st : InterpState)
    (srcId handCardId : ObjectId) (objHosts : Array ObjectId) (plHosts : Array PlayerId)
    (cause : EventCause) (idx : Nat)
    (htop : g.topInterp? = some st)
    (hback : st.stack.back? = some (.ext (.auraSwapAttachAny srcId handCardId objHosts plHosts cause none))) :
    g.deliverModeChoice idx =
      g.updateTopInterp { st with stack := st.stack.pop.push (.ext (.auraSwapAttachAny srcId handCardId objHosts plHosts cause (some idx))) } := by
  unfold deliverModeChoice modifyTopInterpCont
  simp [htop, hback]

end Game
end Mtg.Engine
