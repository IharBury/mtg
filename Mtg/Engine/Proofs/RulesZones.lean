import Mtg.Engine.Card.ExprTraverse
import Mtg.Engine.Game.Actions
import Mtg.Engine.Proofs.Primitives
import Mtg.Engine.Proofs.StateIndex
import Mtg.Engine.Proofs.RulesOwnerZone
import Mtg.Engine.Proofs.LayersLayer13
import Mtg.Engine.Proofs.RulesStartAlloc
import Mtg.Demo.Render

/-!
# CR 400.1–400.2 Zones Formal Proofs (`Mtg.Engine.Proofs.RulesZones`)

Non-precompiled Tier-B kernel-checked formal proof suite covering **CR 400.1**
and **CR 400.2** (6 November 2026 Comprehensive Rules,
`MagicCompRules 20261106.txt`):

> **400.1.** A zone is a place where objects can be during a game. There are
> normally seven zones: library, hand, battlefield, graveyard, stack, exile,
> and command. Some older cards also use the ante zone. Each player has their
> own library, hand, and graveyard. The other zones are shared by all players.
>
> **400.2.** Public zones are zones in which all players can see the cards’
> faces, except for those cards that some rule or effect specifically allow to
> be face down. Graveyard, battlefield, stack, exile, ante, and command are
> public zones. Hidden zones are zones in which not all players can be expected
> to see the cards’ faces. Library and hand are hidden zones, even if all the
> cards in one such zone happen to be revealed.

Complementing `Proofs/Primitives.lean` (`Zone.isHidden_eq_not_isPublic`,
`Zone.owner?_isSome_iff`), `Proofs/StateIndex.lean` (`Game.zoneObjects_mem_iff`),
`Proofs/RulesOwnerZone.lean` (CR 400.3 owner-zone redirection),
`Proofs/LayersLayer13.lean` (Layer-1b face-down masking), and
`Proofs/RulesStartAlloc.lean` (startup allocation), this suite is organized
into seven sections:

1. **CR 400.1 — The Seven Normal Zones, Legacy Ante Zone & Outside-the-Game
   Exclusion (`Zone.lean`, `Card/Primitives.lean`, `Card/Expr.lean`)**:
   - Exact constructor classification (`ZoneKind.eq_standard_ante_or_outside`,
     `Zone.eq_standard_ante_or_outside`), canonical seven-zone
     `ZoneSetSpec.allZones` enumeration (`ZoneSetSpec.allZones_zones_size`,
     `ZoneSetSpec.allZones_zones_nodup`, `ZoneSetSpec.allZones_mem_iff`,
     `ZoneSetSpec.allZones_excludes_ante`,
     `ZoneSetSpec.allZones_excludes_outside`,
     `ZoneSetSpec.allZones_owner_any`), pigeonhole bounds on duplicate-free
     lists (`ZoneKind.standard_nodup_length_le_seven`,
     `ZoneKind.inGame_nodup_length_le_eight`,
     `ZoneKind.all_nodup_length_le_nine`), `Zone.kind` / `ZoneKind.toZone`
     round-trips (`ZoneKind.toZone_kind`, `Zone.kind_toZone`,
     `Zone.kind_toZone_of_owner`), injective naming
     (`ZoneKind.englishName_injective`, `ZoneKind.toString_eq_englishName`,
     `Zone.toString_eq_englishName`), and Layer-3 text-change / `ExprTransform`
     invariance (`ZoneSetSpec.applyTextChanges_empty`,
     `ExprTransform.mapZoneSetSpec_zones`).
2. **CR 400.1 — Per-Player Owned Zones (Library, Hand, Graveyard) vs. Shared
   Zones (Battlefield, Stack, Exile, Command, Ante)**:
   - `ZoneKind.isOwned_iff`, `ZoneKind.isOwned_eq_false_inGame_iff`,
     `Zone.isOwned_eq_kind_isOwned`, `Zone.owner?_eq_none_iff`,
     `Zone.shared_iff_inGame_not_owned`, `Zone.owned_or_shared_of_inGame`,
     `Zone.owned_shared_exclusive`, `ZoneKind.toZone_shared_independent`,
     `ZoneKind.toZone_owned_injective`, per-player distinctness
     (`Zone.library_ne_of_ne`, `Zone.hand_ne_of_ne`, `Zone.graveyard_ne_of_ne`,
     `Zone.kind_ne_imp_ne`), and `ZoneSetSpec` shared vs. owned alignment.
3. **CR 400.2 — Public Zones vs. Hidden Zones & Cross-Classification Algebra**:
   - `ZoneKind.isHidden_eq_not_isPublic`, `Zone.isPublic_eq_kind_isPublic`,
     `Zone.isHidden_eq_kind_isHidden`, `ZoneKind.isPublic_iff`,
     `ZoneKind.isHidden_inGame_iff`, `Zone.isPublic_iff`,
     `Zone.isHidden_inGame_iff`, `Zone.public_hidden_exclusive`,
     `Zone.public_or_hidden`, `Zone.shared_implies_public`,
     `Zone.hidden_inGame_implies_owned`,
     `Zone.owned_and_public_iff_graveyard`,
     `Zone.owned_and_hidden_iff_library_or_hand`,
     `ZoneKind.toZone_isPublic`, `ZoneKind.toZone_isHidden`,
     `ZoneKind.toZone_isOwned`, and exact in-game partition counts
     (6 public + 2 hidden = 8; 5 shared + 3 owned = 8; 5 shared-public +
     1 owned-public graveyard + 2 owned-hidden = 8; 0 shared-hidden).
4. **CR 400.1 — Runtime Game State, Per-Player Zone Storage, Shared
   `StateIndex` Caches, Single-Zone Occupancy & Startup Placement**:
   - `StateIndex.zoneIds?_isNone_iff_isOwned`,
     `StateIndex.zoneIds?_isSome_of_shared`,
     `StateIndex.zoneIds?_all_eq`,
     `Game.zoneObjects_disjoint_of_ne_kind`,
     `Game.zoneObjects_shared_mem_iff`,
     `Game.zoneObjects_shared_all_public`,
     `Game.objects_in_distinct_owned_zones_ne`,
     `Game.stripFromZoneList_preserves_other_player`,
     `Game.stripFromZoneList_shared_preserves_players`,
     `Game.insertIntoZoneList_shared_preserves_players`,
     `Game.handObjects_of_findPlayer?_none`,
     `Game.handObjects_reads_owner_only`,
     `Game.allocObject_zone`,
     `Game.CoreInv.ownedZones_all_hasObject`,
     `Game.CoreInv.stack_all_hasObject`,
     `Game.materializeSeat_ok_new_objects_zone`.
5. **CR 400.2 — Face-Down Card Exception in Public Zones (`ZoneReducers`,
   `Layer13`, `EvalExprCore`)**:
   - `Game.materializeMovedObject_faceDown_iff`,
     `Game.materializeMovedObject_nonFaceDownZone_faceDown_false`,
     `Game.applyZoneCreatedEvent_faceDown_iff`,
     `Game.applyZoneCreatedEvent_nonFaceDownZone_faceDown_false`,
     `Game.isFaceDownMasked_implies_public`,
     `Game.isFaceDownExiled_implies_public`,
     `Game.isFaceDownMasked_false_of_faceUp`,
     `Game.isFaceDownExiled_false_of_faceUp`,
     `Game.copiableValues_faceDownMasked_name_empty`,
     `Game.name_faceDownMasked_noL3`,
     `Game.name_faceUp_public_noL3`,
     `Game.copiableValues_faceDownExiled_empty_characteristics`,
     `Game.collectInZonesCandidates_exile_faceDown_singleton`,
     `Game.collectInZonesCandidates_exile_faceUp_singleton`.
6. **CR 400.2 — Public vs. Hidden Zone Face Visibility, Reveal Persistence &
   Console Rendering (`Demo.Render`, `PlayerReducers`, `ApplyChange`,
   `ReplacementLoop`, `Replay`)**:
   - `Mtg.Demo.Render.allZones_size`, `allZones_mem_iff`,
     `allZones_excludes_outside`, `allZones_owned_count`,
     `allZones_shared_count`, `allZones_public_count`,
     `Mtg.Demo.Render.allZones_hidden_count`, `allZones_nodup_of_seatsAligned`,
     `zoneObjectIds_all_eq`,
     `canSeeZoneFaces_of_isPublic`, `canSeeZoneFaces_library`,
     `canSeeZoneFaces_hand_some_iff`,
     `canSeeZoneFaces_hand_other`, `canSeeZoneFaces_forall_iff_isPublic`,
     `canSeeZoneFaces_some_forall_iff_isPublic`,
     `canSeeExiledObject_faceUp`, `canSeeExiledObject_faceDown_unauthorized`,
     `zoneLine_exile_faceUp`, `zoneLine_exile_faceDown_redacted`,
     `zoneBlock_library_noLook`, `zoneBlock_hand_hidden`,
     `canSeeObjectChoice_public_nonExile`, `canSeeOrderObjects_public_nonExile`,
     `Game.applyPlayerEvent_revealed_eq`, `Game.applyChange_revealed_eq`,
     `Game.applyPlayerEvent_lookedAt_eq`, `Game.applyChange_lookedAt_eq`,
     `Game.replayEventCore_revealed_preserves_zones_and_hidden`,
     `Game.applyContinuousEffectEvent_handRevealed_preserves_hand_hidden`,
     `Game.applyContinuousEffectEvent_handRevealed_sets_flag`.
7. **Concrete End-to-End Non-Vacuity Witnesses**:
   - `Game.concrete_cr400_1_three_player_all_zones_witness`,
     `Game.concrete_cr400_2_public_hidden_facedown_reveal_witness`.
-/

namespace Mtg.Engine

private local instance instLawfulBEqZoneKind : LawfulBEq ZoneKind where
  eq_of_beq {a b} h := by cases a <;> cases b <;> first | rfl | cases h
  rfl {a} := by cases a <;> rfl

private local instance instLawfulBEqPlayerId : LawfulBEq PlayerId where
  eq_of_beq {a b} h := by
    cases a; cases b
    rename_i i1 i2
    change (i1 == i2) = true at h
    exact congrArg PlayerId.mk (beq_iff_eq.mp h)
  rfl {a} := by
    cases a with
    | mk i => exact beq_self_eq_true i

private local instance instLawfulBEqObjectId : LawfulBEq ObjectId where
  eq_of_beq {a b} h := by
    cases a; cases b
    rename_i r1 r2
    change (r1 == r2) = true at h
    exact congrArg ObjectId.mk (beq_iff_eq.mp h)
  rfl {a} := by
    cases a with
    | mk r => exact beq_self_eq_true r

private local instance instLawfulBEqZone : LawfulBEq Zone where
  eq_of_beq {a b} h := by
    cases a <;> cases b <;> first
      | rfl
      | cases h
      | (rename_i p1 p2
         have hp : p1 = p2 := eq_of_beq h
         subst hp; rfl)
  rfl {a} := by
    cases a <;> first
      | rfl
      | (rename_i p; exact beq_self_eq_true p)

/-! =========================================================================
    SECTION 1: CR 400.1 — The Seven Normal Zones, Legacy Ante Zone &
               Outside-the-Game Exclusion
    ========================================================================= -/

namespace ZoneKind

/-- The seven normal zones of a Magic game (CR 400.1). -/
private def standardSevenList : List ZoneKind :=
  [.library, .hand, .battlefield, .graveyard, .stack, .exile, .command]

/-- The eight in-game zones: the seven normal zones plus legacy ante (CR 400.1). -/
private def inGameEightList : List ZoneKind :=
  [.library, .hand, .battlefield, .graveyard, .stack, .exile, .command, .ante]

/-- All nine `ZoneKind` constructors (the eight in-game zones plus `outside`). -/
private def allNineList : List ZoneKind :=
  [.library, .hand, .battlefield, .graveyard, .stack, .exile, .command, .ante, .outside]

/-- CR 400.1: Every `ZoneKind` is one of the seven normal zones, legacy `ante`,
or `outside` (CR 400.11a outside the game). -/
theorem eq_standard_ante_or_outside (zk : ZoneKind) :
    (zk = .library ∨ zk = .hand ∨ zk = .battlefield ∨ zk = .graveyard ∨
      zk = .stack ∨ zk = .exile ∨ zk = .command) ∨
    zk = .ante ∨ zk = .outside := by
  cases zk <;> simp

private theorem mem_standardSevenList_iff (zk : ZoneKind) :
    zk ∈ standardSevenList ↔ zk ≠ .ante ∧ zk ≠ .outside := by
  cases zk <;> simp [standardSevenList]

private theorem mem_inGameEightList_iff (zk : ZoneKind) :
    zk ∈ inGameEightList ↔ zk ≠ .outside := by
  cases zk <;> simp [inGameEightList]

private theorem mem_allNineList (zk : ZoneKind) : zk ∈ allNineList := by
  cases zk <;> simp [allNineList]

private theorem length_le_of_nodup_subset {α : Type} [DecidableEq α]
    {xs ys : List α} (hnd : xs.Nodup) (hsub : ∀ x ∈ xs, x ∈ ys) :
    xs.length ≤ ys.length := by
  induction xs generalizing ys with
  | nil => exact Nat.zero_le _
  | cons a rest ih =>
    rw [List.nodup_cons] at hnd
    have ha : a ∈ ys := hsub a List.mem_cons_self
    have hrest : ∀ x ∈ rest, x ∈ ys.erase a := by
      intro x hx
      have hne : x ≠ a := fun heq => hnd.1 (heq ▸ hx)
      exact (List.mem_erase_of_ne hne).mpr (hsub x (List.mem_cons_of_mem _ hx))
    have hle := ih hnd.2 hrest
    have herase : (ys.erase a).length + 1 = ys.length := by
      rw [List.length_erase_of_mem ha]
      have hpos : 0 < ys.length := List.length_pos_of_mem ha
      omega
    simp only [List.length_cons]
    omega

/-- CR 400.1 pigeonhole bound: there are at most seven distinct normal
(non-ante, in-game) zone kinds. -/
theorem standard_nodup_length_le_seven (xs : List ZoneKind)
    (hnd : xs.Nodup) (hstd : ∀ zk ∈ xs, zk ≠ .ante ∧ zk ≠ .outside) :
    xs.length ≤ 7 := by
  have h := length_le_of_nodup_subset hnd (fun zk hzk =>
    (mem_standardSevenList_iff zk).mpr (hstd zk hzk))
  simpa [standardSevenList] using h

/-- CR 400.1 pigeonhole bound: there are at most eight distinct in-game zone
kinds (the seven normal zones plus legacy ante). -/
theorem inGame_nodup_length_le_eight (xs : List ZoneKind)
    (hnd : xs.Nodup) (hin : ∀ zk ∈ xs, zk ≠ .outside) :
    xs.length ≤ 8 := by
  have h := length_le_of_nodup_subset hnd (fun zk hzk =>
    (mem_inGameEightList_iff zk).mpr (hin zk hzk))
  simpa [inGameEightList] using h

/-- Pigeonhole bound across all `ZoneKind` constructors (the eight in-game zones
plus `outside`). -/
theorem all_nodup_length_le_nine (xs : List ZoneKind) (hnd : xs.Nodup) :
    xs.length ≤ 9 := by
  have h := length_le_of_nodup_subset hnd (fun zk _ => mem_allNineList zk)
  simpa [allNineList] using h

/-- CR 400.1: Instantiating a `ZoneKind` for a player and projecting back yields
the original `ZoneKind`. -/
@[simp] theorem toZone_kind (zk : ZoneKind) (p : PlayerId) :
    (zk.toZone p).kind = zk := by
  cases zk <;> rfl

/-- CR 400.1: `ZoneKind.englishName` uniquely identifies every `ZoneKind`. -/
theorem englishName_injective : Function.Injective ZoneKind.englishName := by
  intro a b h
  cases a <;> cases b <;> first | rfl | (simp [englishName] at h)

/-- CR 400.1: `toString` on `ZoneKind` matches `ZoneKind.englishName`. -/
theorem toString_eq_englishName (zk : ZoneKind) :
    toString zk = zk.englishName := rfl

end ZoneKind

namespace Zone

/-- CR 400.1: Every concrete `Zone` belongs to one of the seven normal zones,
legacy `ante`, or `outside` (CR 400.11a). -/
theorem eq_standard_ante_or_outside (z : Zone) :
    ((∃ p, z = .library p) ∨ (∃ p, z = .hand p) ∨ z = .battlefield ∨
      (∃ p, z = .graveyard p) ∨ z = .stack ∨ z = .exile ∨ z = .command) ∨
    z = .ante ∨ (∃ p, z = .outside p) := by
  cases z with
  | library p => exact Or.inl (Or.inl ⟨p, rfl⟩)
  | hand p => exact Or.inl (Or.inr (Or.inl ⟨p, rfl⟩))
  | battlefield => exact Or.inl (Or.inr (Or.inr (Or.inl rfl)))
  | graveyard p => exact Or.inl (Or.inr (Or.inr (Or.inr (Or.inl ⟨p, rfl⟩))))
  | stack => exact Or.inl (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))
  | exile => exact Or.inl (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))
  | command => exact Or.inl (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl))))))
  | ante => exact Or.inr (Or.inl rfl)
  | outside p => exact Or.inr (Or.inr ⟨p, rfl⟩)

/-- CR 400.1: Re-instantiating `z.kind` with `z`'s owner (or any fallback player
for shared zones) recovers `z` identically. -/
theorem kind_toZone (z : Zone) (p : PlayerId) :
    z.kind.toZone (z.owner?.getD p) = z := by
  cases z <;> rfl

/-- CR 400.1: Re-instantiating `z.kind` with its recorded owner `p` recovers `z`. -/
theorem kind_toZone_of_owner (z : Zone) (p : PlayerId) (h : z.owner? = some p) :
    z.kind.toZone p = z := by
  cases z <;> simp [owner?] at h <;> subst h <;> rfl

/-- CR 400.1: `toString` on `Zone` matches `Zone.englishName`. -/
theorem toString_eq_englishName (z : Zone) :
    toString z = z.englishName := rfl

end Zone

namespace ZoneSetSpec

/-- CR 400.1: `ZoneSetSpec.allZones` enumerates exactly the seven normal game
zones. -/
theorem allZones_zones_size : ZoneSetSpec.allZones.zones.size = 7 := rfl

/-- CR 400.1: `ZoneSetSpec.allZones.zones` contains no duplicates. -/
theorem allZones_zones_nodup : ZoneSetSpec.allZones.zones.toList.Nodup := by
  decide

/-- CR 400.1: `ZoneSetSpec.allZones.zones` contains a `ZoneKind` if and only if
it is one of the seven normal zones (library, hand, battlefield, graveyard,
stack, exile, or command). -/
theorem allZones_mem_iff (zk : ZoneKind) :
    zk ∈ ZoneSetSpec.allZones.zones ↔
      zk = .library ∨ zk = .hand ∨ zk = .battlefield ∨ zk = .graveyard ∨
        zk = .stack ∨ zk = .exile ∨ zk = .command := by
  rw [← Array.mem_toList_iff]
  cases zk <;> decide

/-- CR 400.1: Legacy `ante` is outside the normal seven-zone `allZones` set. -/
theorem allZones_excludes_ante : ZoneKind.ante ∉ ZoneSetSpec.allZones.zones := by
  rw [← Array.mem_toList_iff]
  decide

/-- CR 400.1 / 400.11a: `outside` (outside the game) is excluded from
`ZoneSetSpec.allZones`. -/
theorem allZones_excludes_outside : ZoneKind.outside ∉ ZoneSetSpec.allZones.zones := by
  rw [← Array.mem_toList_iff]
  decide

/-- CR 400.1: `ZoneSetSpec.allZones` applies across all players (`owner = .any`). -/
theorem allZones_owner_any : ZoneSetSpec.allZones.owner = .any := rfl

/-- CR 612.1 / 400.1: Empty Layer-3 text-change application is the identity on
`ZoneSetSpec`. -/
theorem applyTextChanges_empty (zs : ZoneSetSpec) :
    HasTextChange.applyTextChanges #[] zs = zs := rfl

end ZoneSetSpec

/-- Any `ExprTransform` leaves `ZoneSetSpec.zones` unchanged. -/
theorem ExprTransform.mapZoneSetSpec_zones (tr : ExprTransform) (zs : ZoneSetSpec) :
    (tr.mapZoneSetSpec zs).zones = zs.zones := by
  cases zs with
  | mk zones owner =>
    unfold ExprTransform.mapZoneSetSpec
    rfl

/-! =========================================================================
    SECTION 2: CR 400.1 — Per-Player Owned Zones vs. Shared Zones
    ========================================================================= -/

namespace ZoneKind

/-- CR 400.1: Each player has their own library, hand, and graveyard. -/
theorem isOwned_iff (zk : ZoneKind) :
    zk.isOwned = true ↔ zk = .library ∨ zk = .hand ∨ zk = .graveyard := by
  cases zk <;> simp [isOwned]

/-- CR 400.1: The other five in-game zones — battlefield, stack, exile, command,
and ante — are shared by all players (`isOwned = false`). -/
theorem isOwned_eq_false_inGame_iff (zk : ZoneKind) (hout : zk ≠ .outside) :
    zk.isOwned = false ↔
      zk = .battlefield ∨ zk = .stack ∨ zk = .exile ∨ zk = .command ∨ zk = .ante := by
  cases zk <;> simp [isOwned] at hout ⊢

/-- CR 400.1: Shared in-game zones are player-independent under `toZone`. -/
theorem toZone_shared_independent (zk : ZoneKind)
    (hnot : zk.isOwned = false) (hout : zk ≠ .outside) (p q : PlayerId) :
    zk.toZone p = zk.toZone q := by
  cases zk <;> simp [isOwned, toZone] at hnot hout ⊢

/-- CR 400.1: Owned zones (`library`, `hand`, `graveyard`) are distinct for
distinct players under `toZone`. -/
theorem toZone_owned_injective (zk : ZoneKind) (hown : zk.isOwned = true)
    {p q : PlayerId} :
    zk.toZone p = zk.toZone q ↔ p = q := by
  cases zk <;> simp [isOwned, toZone] at hown ⊢

end ZoneKind

namespace Zone

/-- CR 400.1: `Zone.isOwned` agrees with `ZoneKind.isOwned` on `z.kind`. -/
theorem isOwned_eq_kind_isOwned (z : Zone) : z.isOwned = z.kind.isOwned := by
  cases z <;> rfl

/-- CR 400.1: `Zone.owner? = none` characterizes the exact five shared zones:
battlefield, stack, exile, command, and ante. -/
theorem owner?_eq_none_iff (z : Zone) :
    z.owner? = none ↔
      z = .battlefield ∨ z = .stack ∨ z = .exile ∨ z = .command ∨ z = .ante := by
  cases z <;> simp [owner?]

/-- CR 400.1: Among in-game zones (`z.kind ≠ .outside`), being shared
(`owner? = none`) is equivalent to not being player-owned (`isOwned = false`). -/
theorem shared_iff_inGame_not_owned (z : Zone) (hout : z.kind ≠ .outside) :
    z.owner? = none ↔ z.isOwned = false := by
  cases z <;> simp [owner?, isOwned, kind] at hout ⊢

/-- CR 400.1: Every in-game zone is either player-owned (library, hand,
graveyard) or shared by all players (battlefield, stack, exile, command, ante). -/
theorem owned_or_shared_of_inGame (z : Zone) (hout : z.kind ≠ .outside) :
    z.isOwned = true ∨ z.owner? = none := by
  cases z <;> simp [isOwned, owner?, kind] at hout ⊢

/-- CR 400.1: No zone is both player-owned and shared. -/
theorem owned_shared_exclusive (z : Zone) : ¬(z.isOwned = true ∧ z.owner? = none) := by
  cases z <;> simp [isOwned, owner?]

/-- CR 400.1: Distinct players have distinct libraries. -/
theorem library_ne_of_ne {p q : PlayerId} (h : p ≠ q) : Zone.library p ≠ Zone.library q :=
  fun heq => h (Zone.library.inj heq)

/-- CR 400.1: Distinct players have distinct hands. -/
theorem hand_ne_of_ne {p q : PlayerId} (h : p ≠ q) : Zone.hand p ≠ Zone.hand q :=
  fun heq => h (Zone.hand.inj heq)

/-- CR 400.1: Distinct players have distinct graveyards. -/
theorem graveyard_ne_of_ne {p q : PlayerId} (h : p ≠ q) : Zone.graveyard p ≠ Zone.graveyard q :=
  fun heq => h (Zone.graveyard.inj heq)

/-- Zones of distinct `ZoneKind`s are distinct concrete zones. -/
theorem kind_ne_imp_ne {z₁ z₂ : Zone} (h : z₁.kind ≠ z₂.kind) : z₁ ≠ z₂ :=
  fun heq => h (congrArg Zone.kind heq)

end Zone

namespace ZoneSetSpec

/-- CR 400.1: Shared-zone `ZoneSetSpec` smart constructors target shared
`ZoneKind`s with unrestricted `.any` owner. -/
theorem shared_constructors_spec :
    (ZoneSetSpec.battlefield.zones = #[.battlefield] ∧ ZoneSetSpec.battlefield.owner = .any ∧ ZoneKind.battlefield.isOwned = false) ∧
    (ZoneSetSpec.stack.zones = #[.stack] ∧ ZoneSetSpec.stack.owner = .any ∧ ZoneKind.stack.isOwned = false) ∧
    (ZoneSetSpec.exile.zones = #[.exile] ∧ ZoneSetSpec.exile.owner = .any ∧ ZoneKind.exile.isOwned = false) ∧
    (ZoneSetSpec.command.zones = #[.command] ∧ ZoneSetSpec.command.owner = .any ∧ ZoneKind.command.isOwned = false) :=
  ⟨⟨rfl, rfl, rfl⟩, ⟨rfl, rfl, rfl⟩, ⟨rfl, rfl, rfl⟩, ⟨rfl, rfl, rfl⟩⟩

/-- CR 400.1: Player-owned `ZoneSetSpec` smart constructors target owned
`ZoneKind`s (`library`, `hand`, `graveyard`). -/
theorem owned_constructors_spec (who : PlayerExpr) :
    (ZoneSetSpec.yourLibrary.zones = #[.library] ∧ ZoneKind.library.isOwned = true) ∧
    (ZoneSetSpec.yourHand.zones = #[.hand] ∧ ZoneKind.hand.isOwned = true) ∧
    (ZoneSetSpec.yourGraveyard.zones = #[.graveyard] ∧ ZoneKind.graveyard.isOwned = true) ∧
    (ZoneSetSpec.opponentGraveyard.zones = #[.graveyard] ∧ ZoneKind.graveyard.isOwned = true) ∧
    ((ZoneSetSpec.libraryOf who).zones = #[.library] ∧ (ZoneSetSpec.libraryOf who).owner = .ofPlayer who) ∧
    ((ZoneSetSpec.handOf who).zones = #[.hand] ∧ (ZoneSetSpec.handOf who).owner = .ofPlayer who) ∧
    ((ZoneSetSpec.graveyardOf who).zones = #[.graveyard] ∧ (ZoneSetSpec.graveyardOf who).owner = .ofPlayer who) := by
  refine ⟨⟨rfl, rfl⟩, ⟨rfl, rfl⟩, ⟨rfl, rfl⟩, ⟨rfl, rfl⟩, ⟨rfl, rfl⟩, ⟨rfl, rfl⟩, ⟨rfl, rfl⟩⟩

end ZoneSetSpec

/-! =========================================================================
    SECTION 3: CR 400.2 — Public Zones vs. Hidden Zones & Cross-Classification
    ========================================================================= -/

namespace ZoneKind

/-- CR 400.2: `ZoneKind.isHidden` is the exact Boolean complement of
`ZoneKind.isPublic`. -/
theorem isHidden_eq_not_isPublic (zk : ZoneKind) : zk.isHidden = !zk.isPublic := rfl

/-- CR 400.2: Graveyard, battlefield, stack, exile, ante, and command are the
exact six public zone kinds. -/
theorem isPublic_iff (zk : ZoneKind) :
    zk.isPublic = true ↔
      zk = .graveyard ∨ zk = .battlefield ∨ zk = .stack ∨
        zk = .exile ∨ zk = .ante ∨ zk = .command := by
  cases zk <;> simp [isPublic]

/-- CR 400.2: Among in-game zones (`zk ≠ .outside`), library and hand are the
exact two hidden zone kinds. -/
theorem isHidden_inGame_iff (zk : ZoneKind) (hout : zk ≠ .outside) :
    zk.isHidden = true ↔ zk = .library ∨ zk = .hand := by
  cases zk <;> simp [isHidden, isPublic] at hout ⊢

/-- CR 400.2: `toZone` preserves `isPublic`. -/
@[simp] theorem toZone_isPublic (zk : ZoneKind) (p : PlayerId) :
    (zk.toZone p).isPublic = zk.isPublic := by
  cases zk <;> rfl

/-- CR 400.2: `toZone` preserves `isHidden`. -/
@[simp] theorem toZone_isHidden (zk : ZoneKind) (p : PlayerId) :
    (zk.toZone p).isHidden = zk.isHidden := by
  cases zk <;> rfl

/-- CR 400.1: `toZone` preserves `isOwned`. -/
@[simp] theorem toZone_isOwned (zk : ZoneKind) (p : PlayerId) :
    (zk.toZone p).isOwned = zk.isOwned := by
  cases zk <;> rfl

/-- CR 400.1–400.2 exact partition counts across the eight in-game `ZoneKind`s:
6 public + 2 hidden = 8; 5 shared + 3 owned = 8; 5 shared-public +
1 owned-public (graveyard) + 2 owned-hidden (library, hand) = 8; 0 shared-hidden. -/
theorem inGame_partition_counts :
    (inGameEightList.filter ZoneKind.isPublic).length = 6 ∧
    (inGameEightList.filter ZoneKind.isHidden).length = 2 ∧
    (inGameEightList.filter ZoneKind.isOwned).length = 3 ∧
    (inGameEightList.filter (fun zk => !zk.isOwned)).length = 5 ∧
    (inGameEightList.filter (fun zk => !zk.isOwned && zk.isPublic)).length = 5 ∧
    (inGameEightList.filter (fun zk => zk.isOwned && zk.isPublic)).length = 1 ∧
    (inGameEightList.filter (fun zk => zk.isOwned && zk.isHidden)).length = 2 ∧
    (inGameEightList.filter (fun zk => !zk.isOwned && zk.isHidden)).length = 0 := by
  decide

end ZoneKind

namespace Zone

/-- CR 400.2: `Zone.isPublic` agrees with `ZoneKind.isPublic` on `z.kind`. -/
theorem isPublic_eq_kind_isPublic (z : Zone) : z.isPublic = z.kind.isPublic := by
  cases z <;> rfl

/-- CR 400.2: `Zone.isHidden` agrees with `ZoneKind.isHidden` on `z.kind`. -/
theorem isHidden_eq_kind_isHidden (z : Zone) : z.isHidden = z.kind.isHidden := by
  cases z <;> rfl

/-- CR 400.2: A zone is public if and only if it is a player's graveyard, the
battlefield, the stack, exile, ante, or the command zone. -/
theorem isPublic_iff (z : Zone) :
    z.isPublic = true ↔
      (∃ p, z = .graveyard p) ∨ z = .battlefield ∨ z = .stack ∨
        z = .exile ∨ z = .ante ∨ z = .command := by
  cases z with
  | graveyard p => exact ⟨fun _ => Or.inl ⟨p, rfl⟩, fun _ => rfl⟩
  | battlefield => exact ⟨fun _ => Or.inr (Or.inl rfl), fun _ => rfl⟩
  | stack => exact ⟨fun _ => Or.inr (Or.inr (Or.inl rfl)), fun _ => rfl⟩
  | exile => exact ⟨fun _ => Or.inr (Or.inr (Or.inr (Or.inl rfl))), fun _ => rfl⟩
  | ante => exact ⟨fun _ => Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))), fun _ => rfl⟩
  | command => exact ⟨fun _ => Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl)))), fun _ => rfl⟩
  | library _ | hand _ | outside _ =>
    constructor
    · intro h; cases h
    · rintro (⟨_, h⟩ | h | h | h | h | h) <;> cases h

/-- CR 400.2: Among in-game zones (`z.kind ≠ .outside`), a zone is hidden if and
only if it is a player's library or a player's hand. -/
theorem isHidden_inGame_iff (z : Zone) (hout : z.kind ≠ .outside) :
    z.isHidden = true ↔ (∃ p, z = .library p) ∨ (∃ p, z = .hand p) := by
  cases z with
  | library p => exact ⟨fun _ => Or.inl ⟨p, rfl⟩, fun _ => rfl⟩
  | hand p => exact ⟨fun _ => Or.inr ⟨p, rfl⟩, fun _ => rfl⟩
  | outside _ => exact absurd rfl hout
  | battlefield | graveyard _ | stack | exile | command | ante =>
    constructor
    · intro h; cases h
    · rintro (⟨_, h⟩ | ⟨_, h⟩) <;> cases h

/-- CR 400.2: No zone is both public and hidden. -/
theorem public_hidden_exclusive (z : Zone) : ¬(z.isPublic = true ∧ z.isHidden = true) := by
  cases z <;> simp [isPublic, isHidden]

/-- CR 400.2: Every zone is either public or hidden. -/
theorem public_or_hidden (z : Zone) : z.isPublic = true ∨ z.isHidden = true := by
  cases z <;> simp [isPublic, isHidden]

/-- CR 400.1–400.2: Every shared zone is a public zone. -/
theorem shared_implies_public (z : Zone) (h : z.owner? = none) : z.isPublic = true := by
  cases z <;> simp [owner?, isPublic] at h ⊢

/-- CR 400.1–400.2: Every hidden in-game zone is player-owned. -/
theorem hidden_inGame_implies_owned (z : Zone) (hout : z.kind ≠ .outside)
    (h : z.isHidden = true) : z.isOwned = true := by
  cases z <;> simp [kind, isHidden, isPublic, isOwned] at hout h ⊢

/-- CR 400.1–400.2: A player's graveyard is the unique zone that is both
player-owned and public. -/
theorem owned_and_public_iff_graveyard (z : Zone) :
    (z.isOwned = true ∧ z.isPublic = true) ↔ ∃ p, z = .graveyard p := by
  cases z with
  | graveyard p => exact ⟨fun _ => ⟨p, rfl⟩, fun _ => ⟨rfl, rfl⟩⟩
  | library _ | hand _ | battlefield | stack | exile | command | ante | outside _ =>
    constructor
    · intro ⟨h1, h2⟩; simp [isOwned, isPublic] at h1 h2
    · rintro ⟨_, h⟩; cases h

/-- CR 400.1–400.2: A zone is both player-owned and hidden if and only if it is
a player's library or a player's hand. -/
theorem owned_and_hidden_iff_library_or_hand (z : Zone) :
    (z.isOwned = true ∧ z.isHidden = true) ↔ (∃ p, z = .library p) ∨ (∃ p, z = .hand p) := by
  cases z with
  | library p => exact ⟨fun _ => Or.inl ⟨p, rfl⟩, fun _ => ⟨rfl, rfl⟩⟩
  | hand p => exact ⟨fun _ => Or.inr ⟨p, rfl⟩, fun _ => ⟨rfl, rfl⟩⟩
  | graveyard _ | battlefield | stack | exile | command | ante | outside _ =>
    constructor
    · intro ⟨h1, h2⟩; simp [isOwned, isHidden, isPublic] at h1 h2
    · rintro (⟨_, h⟩ | ⟨_, h⟩) <;> cases h

end Zone

/-! =========================================================================
    SECTION 4: CR 400.1 — Runtime Game State, Per-Player Zone Storage,
               Shared `StateIndex` Caches, Single-Zone Occupancy & Startup
    ========================================================================= -/

namespace StateIndex

/-- CR 400.1: `StateIndex.zoneIds?` omits exactly the three player-owned zone
kinds (`library`, `hand`, `graveyard`, which live on per-player `Player`
arrays) and maintains a global ID array for every non-owned zone kind. -/
theorem zoneIds?_isNone_iff_isOwned (ix : StateIndex) (zk : ZoneKind) :
    (ix.zoneIds? zk).isNone = true ↔ zk.isOwned = true := by
  cases zk <;> simp [zoneIds?, ZoneKind.isOwned]

/-- CR 400.1: Every shared zone kind has a dedicated global array in
`StateIndex`. -/
theorem zoneIds?_isSome_of_shared (ix : StateIndex) (zk : ZoneKind)
    (hnot : zk.isOwned = false) :
    (ix.zoneIds? zk).isSome = true := by
  cases zk <;> simp [zoneIds?, ZoneKind.isOwned] at hnot ⊢

/-- Exact `StateIndex.zoneIds?` projections for all nine `ZoneKind`s. -/
theorem zoneIds?_all_eq (ix : StateIndex) :
    ix.zoneIds? .battlefield = some ix.battlefieldIds ∧
    ix.zoneIds? .stack = some ix.stackIds ∧
    ix.zoneIds? .exile = some ix.exileIds ∧
    ix.zoneIds? .command = some ix.commandIds ∧
    ix.zoneIds? .ante = some ix.anteIds ∧
    ix.zoneIds? .outside = some ix.outsideIds ∧
    ix.zoneIds? .library = none ∧
    ix.zoneIds? .hand = none ∧
    ix.zoneIds? .graveyard = none :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

end StateIndex

namespace Game

/-- CR 400.1: Under `CoreInv`, an object cannot occupy two distinct zone kinds
simultaneously in `Game.zoneObjects`. -/
theorem zoneObjects_disjoint_of_ne_kind {g : Game} (hinv : g.CoreInv)
    {zk₁ zk₂ : ZoneKind} (hne : zk₁ ≠ zk₂) (o : GameObject)
    (h₁ : o ∈ g.zoneObjects zk₁) :
    o ∉ g.zoneObjects zk₂ := by
  intro h₂
  have hm₁ := (g.zoneObjects_mem_iff hinv.indexObjectsValid hinv.distinctIds zk₁ o).mp h₁
  have hm₂ := (g.zoneObjects_mem_iff hinv.indexObjectsValid hinv.distinctIds zk₂ o).mp h₂
  exact hne (hm₁.2.symm.trans hm₂.2)

/-- CR 400.1: Under `CoreInv`, membership in `g.zoneObjects zk` for any shared
in-game zone kind is equivalent to occupying that single shared zone
(independent of any `PlayerId` argument). -/
theorem zoneObjects_shared_mem_iff {g : Game} (hinv : g.CoreInv)
    (zk : ZoneKind) (hnot : zk.isOwned = false) (hout : zk ≠ .outside)
    (p : PlayerId) (o : GameObject) :
    o ∈ g.zoneObjects zk ↔ o ∈ g.objects ∧ o.zone = zk.toZone p := by
  rw [g.zoneObjects_mem_iff hinv.indexObjectsValid hinv.distinctIds zk o]
  constructor
  · rintro ⟨hm, hkind⟩
    refine ⟨hm, ?_⟩
    have h1 : o.zone.kind.toZone (o.zone.owner?.getD p) = o.zone := o.zone.kind_toZone p
    rw [hkind] at h1
    rw [← h1]
    exact ZoneKind.toZone_shared_independent zk hnot hout _ p
  · rintro ⟨hm, hz⟩
    exact ⟨hm, by rw [hz, ZoneKind.toZone_kind]⟩

/-- CR 400.1–400.2: Every object in a shared in-game `Game.zoneObjects`
collection occupies a public zone. -/
theorem zoneObjects_shared_all_public {g : Game} (hinv : g.CoreInv)
    (zk : ZoneKind) (hnot : zk.isOwned = false) (hout : zk ≠ .outside)
    (o : GameObject) (hm : o ∈ g.zoneObjects zk) :
    o.zone.isPublic = true := by
  have hkind := ((g.zoneObjects_mem_iff hinv.indexObjectsValid hinv.distinctIds zk o).mp hm).2
  rw [Zone.isPublic_eq_kind_isPublic, hkind]
  cases zk <;> simp [ZoneKind.isOwned, ZoneKind.isPublic] at hnot hout ⊢

/-- CR 400.1: Objects in distinct players' libraries, hands, or graveyards are
necessarily distinct objects. -/
theorem objects_in_distinct_owned_zones_ne {o₁ o₂ : GameObject}
    {zk : ZoneKind} (hown : zk.isOwned = true) {p q : PlayerId} (hne : p ≠ q)
    (h₁ : o₁.zone = zk.toZone p) (h₂ : o₂.zone = zk.toZone q) :
    o₁ ≠ o₂ := by
  intro heq
  have hz : zk.toZone p = zk.toZone q := h₁.symm.trans ((congrArg GameObject.zone heq).trans h₂)
  exact hne ((ZoneKind.toZone_owned_injective zk hown).mp hz)

/-- CR 400.1: `stripFromZoneList` preserves `players.size`. -/
private theorem stripFromZoneList_players_size (g : Game) (id : ObjectId) (z : Zone) :
    (g.stripFromZoneList id z).players.size = g.players.size := by
  cases z with
  | library p | hand p | graveyard p =>
    unfold stripFromZoneList
    dsimp only
    unfold modifyPlayer
    split <;> simp
  | battlefield | stack | exile | command | ante | outside _ => rfl

/-- CR 400.1: `stripFromZoneList` on a player-owned zone leaves every other
player's record (library, hand, graveyard) completely untouched. -/
theorem stripFromZoneList_preserves_other_player (g : Game) (id : ObjectId)
    (z : Zone) (p : PlayerId) (q : PlayerId) (hq : q.idx < g.players.size)
    (howner : z.owner? = some p) (hne : q ≠ p) :
    (g.stripFromZoneList id z).players[q.idx]'(by rw [stripFromZoneList_players_size]; exact hq) =
      g.players[q.idx]'hq := by
  cases z with
  | library p0 | hand p0 | graveyard p0 =>
    simp [Zone.owner?] at howner
    subst howner
    have hidxNe : p0.idx ≠ q.idx := fun h => hne (by cases q; cases p0; simp_all)
    unfold stripFromZoneList
    dsimp only
    unfold modifyPlayer
    split
    · simp [Array.getElem_set, hidxNe]
    · rfl
  | outside p0 =>
    rfl
  | battlefield | stack | exile | command | ante =>
    simp [Zone.owner?] at howner

/-- CR 400.1: `stripFromZoneList` on any shared zone (`battlefield`, `stack`,
`exile`, `command`, `ante`) or `outside` leaves every player's owned-zone
arrays (`g.players`) unchanged. -/
theorem stripFromZoneList_shared_preserves_players (g : Game) (id : ObjectId)
    (z : Zone) (hnot : z.isOwned = false) :
    (g.stripFromZoneList id z).players = g.players := by
  cases z <;> simp [Zone.isOwned, stripFromZoneList] at hnot ⊢

/-- CR 400.1: `insertIntoZoneList` on any shared zone (`battlefield`, `stack`,
`exile`, `command`, `ante`) or `outside` leaves every player's owned-zone
arrays (`g.players`) unchanged. -/
theorem insertIntoZoneList_shared_preserves_players (g : Game) (id : ObjectId)
    (z : Zone) (libPos : Option LibraryPosition) (hnot : z.isOwned = false) :
    (g.insertIntoZoneList id z libPos).players = g.players := by
  cases z <;> simp [Zone.isOwned, insertIntoZoneList] at hnot ⊢

/-- CR 400.1: `handObjects` returns `#[]` for a non-existent seat. -/
theorem handObjects_of_findPlayer?_none (g : Game) (p : PlayerId)
    (h : g.findPlayer? p = none) :
    g.handObjects p = #[] := by
  unfold handObjects
  simp [h]

/-- CR 400.1: `handObjects g p` reads strictly from seat `p`'s `Player.hand`. -/
theorem handObjects_reads_owner_only (g : Game) (p : PlayerId) (hp : g.HasPlayer p) :
    g.handObjects p = (g.playerOf p hp).hand.filterMap (fun id => g.findObject? id) := by
  unfold handObjects findPlayer?
  simp [hp]

/-- CR 400.1: `CoreInv` guarantees every id stored in any player's per-player
`library`, `hand`, or `graveyard` refers to a live object in `g.objects`. -/
theorem CoreInv.ownedZones_all_hasObject {g : Game} (hinv : g.CoreInv)
    (pl : Player) (hpl : pl ∈ g.players) :
    (∀ id ∈ pl.library, g.HasObject id) ∧
    (∀ id ∈ pl.hand, g.HasObject id) ∧
    (∀ id ∈ pl.graveyard, g.HasObject id) :=
  hinv.ownedZonesIntegrity pl hpl

/-- CR 400.1: `CoreInv` guarantees every entry on the shared `g.stack` refers
to a live object in `g.objects`. -/
theorem CoreInv.stack_all_hasObject {g : Game} (hinv : g.CoreInv)
    (se : StackEntry) (hse : se ∈ g.stack) :
    g.HasObject se.objectId :=
  hinv.stackIntegrity se hse

private def ObjIdOwnerZonePreserved (g1 g2 : Game) : Prop :=
  g2.objects.size = g1.objects.size ∧
  ∀ (i : Nat) (h1 : i < g1.objects.size) (h2 : i < g2.objects.size),
    (g2.objects[i]'h2).id = (g1.objects[i]'h1).id ∧
    (g2.objects[i]'h2).owner = (g1.objects[i]'h1).owner ∧
    (g2.objects[i]'h2).zone = (g1.objects[i]'h1).zone

private theorem ObjIdOwnerZonePreserved.refl (g : Game) :
    ObjIdOwnerZonePreserved g g :=
  ⟨rfl, fun _ _ _ => ⟨rfl, rfl, rfl⟩⟩

private theorem ObjIdOwnerZonePreserved.trans {g1 g2 g3 : Game}
    (h12 : ObjIdOwnerZonePreserved g1 g2) (h23 : ObjIdOwnerZonePreserved g2 g3) :
    ObjIdOwnerZonePreserved g1 g3 := by
  refine ⟨h23.1.trans h12.1, fun i h1 h3 => ?_⟩
  have h2 : i < g2.objects.size := h12.1.symm ▸ h1
  have ⟨a1, a2, a3⟩ := h12.2 i h1 h2
  have ⟨b1, b2, b3⟩ := h23.2 i h2 h3
  exact ⟨b1.trans a1, b2.trans a2, b3.trans a3⟩

private theorem putObject_objects_of_none (g : Game) (o : GameObject)
    (hcnt : g.stateIndex.objCount = g.objects.size)
    (hnone : g.findObjectIdx? o.id = none) :
    (g.putObject o).objects = g.objects.push o := by
  unfold putObject
  extract_lets g1
  have hb : (g.stateIndex.objCount == g.objects.size) = true := beq_iff_eq.mpr hcnt
  have hg1 : g1 = g := by dsimp only [g1]; simp [hb]
  split
  · rename_i i hi
    rw [hg1, hnone] at hi
    cases hi
  · simp [hg1]

private theorem setObjectAt_preserves_idOwnerZone {g : Game} {idx : Nat} {o : GameObject}
    (hi : idx < g.objects.size)
    (hid : g.objects[idx].id = o.id) (hown : g.objects[idx].owner = o.owner)
    (hzone : g.objects[idx].zone = o.zone) :
    ObjIdOwnerZonePreserved g (g.setObjectAt idx o hi hid hzone) := by
  refine ⟨by simp [setObjectAt], fun i h1 h2 => ?_⟩
  by_cases heq : idx = i
  · subst heq
    simp [setObjectAt, hid, hown, hzone]
  · simp [setObjectAt, Array.getElem_set, heq]

private theorem setPhasedFields_preserves_idOwnerZone (g : Game) (oid : ObjectId)
    (pIdx? : Option Nat) (pCtrl? : Option PlayerId) :
    ObjIdOwnerZonePreserved g (setPhasedFields g oid pIdx? pCtrl?) := by
  unfold setPhasedFields
  split
  · apply setObjectAt_preserves_idOwnerZone
    rfl
  · exact ObjIdOwnerZonePreserved.refl g

private theorem updatePhasedOutTracking_preserves_idOwnerZone (g g1 : Game)
    (c : GameChange) (evIdx? : Option Nat) :
    ObjIdOwnerZonePreserved g1 (updatePhasedOutTracking g g1 c evIdx?) := by
  unfold updatePhasedOutTracking
  split
  · split
    · dsimp only; exact setPhasedFields_preserves_idOwnerZone ..
    · exact ObjIdOwnerZonePreserved.refl g1
  · split
    · exact ObjIdOwnerZonePreserved.refl g1
    · dsimp only; split
      · split
        · exact setPhasedFields_preserves_idOwnerZone ..
        · exact (setPhasedFields_preserves_idOwnerZone ..).trans (setPhasedFields_preserves_idOwnerZone ..)
      · exact (setPhasedFields_preserves_idOwnerZone ..).trans (setPhasedFields_preserves_idOwnerZone ..)
  · split
    · exact ObjIdOwnerZonePreserved.refl g1
    · dsimp only; exact (setPhasedFields_preserves_idOwnerZone ..).trans (setPhasedFields_preserves_idOwnerZone ..)
  · split
    · dsimp only; split
      · exact setPhasedFields_preserves_idOwnerZone ..
      · exact (setPhasedFields_preserves_idOwnerZone ..).trans (setPhasedFields_preserves_idOwnerZone ..)
    · split
      · exact setPhasedFields_preserves_idOwnerZone ..
      · exact ObjIdOwnerZonePreserved.refl g1
  · exact ObjIdOwnerZonePreserved.refl g1

private theorem syncBattlefieldControlChangesStep_preserves_idOwnerZone (g2 : Game)
    (nonInitMatId? : Option ObjectId) (preBf : Array (ObjectId × Option PlayerId))
    (evIdx? : Option Nat) (gOut : Game) (o' : GameObject) :
    ObjIdOwnerZonePreserved gOut (syncBattlefieldControlChangesStep g2 nonInitMatId? preBf evIdx? gOut o') := by
  unfold syncBattlefieldControlChangesStep
  dsimp only
  split
  · split
    · apply setObjectAt_preserves_idOwnerZone
      rfl
    · exact ObjIdOwnerZonePreserved.refl gOut
  · exact ObjIdOwnerZonePreserved.refl gOut

private theorem syncBattlefieldControlChanges_preserves_idOwnerZone (g2 : Game)
    (c : GameChange) (preBf : Array (ObjectId × Option PlayerId)) (evIdx? : Option Nat) :
    ObjIdOwnerZonePreserved g2 (syncBattlefieldControlChanges g2 c preBf evIdx?) := by
  unfold syncBattlefieldControlChanges
  dsimp only
  rw [← Array.foldl_toList]
  have hfold : ∀ (xs : List GameObject) (acc : Game),
      ObjIdOwnerZonePreserved acc
        (xs.foldl (syncBattlefieldControlChangesStep g2
          (match c with | .engine (.materializeObject obj _ false) => some obj.id | _ => none)
          preBf evIdx?) acc) := by
    intro xs
    induction xs with
    | nil => intro acc; exact ObjIdOwnerZonePreserved.refl acc
    | cons x rest ih =>
      intro acc
      exact (syncBattlefieldControlChangesStep_preserves_idOwnerZone ..).trans (ih _)
  exact hfold _ g2

private theorem applyChange_engine_preserves_idOwnerZone (g : Game) (c : EngineChange)
    (evIdx? : Option Nat) :
    ObjIdOwnerZonePreserved (g.applyEngineChange c evIdx?) (g.applyChange (.engine c) evIdx?) := by
  unfold applyChange
  extract_lets capturedExilePerms? mayAffectLayer2 preBf g1 g1' g2
  have hg1' : ObjIdOwnerZonePreserved g1 g1' := by
    dsimp only [g1']
    cases capturedExilePerms? with
    | none => exact ObjIdOwnerZonePreserved.refl g1
    | some p =>
      dsimp only
      split
      · apply setObjectAt_preserves_idOwnerZone
        rfl
      · exact ObjIdOwnerZonePreserved.refl g1
  have hu : ObjIdOwnerZonePreserved g1 g2 :=
    hg1'.trans (updatePhasedOutTracking_preserves_idOwnerZone g g1' (.engine c) evIdx?)
  split
  · exact hu
  · exact hu.trans (syncBattlefieldControlChanges_preserves_idOwnerZone g2 (.engine c) preBf evIdx?)

private theorem allocObject_idOwnerZone_spec (g : Game) (printed : CardDef) (owner : PlayerId)
    (zone : Zone) (controller : Option PlayerId := none) (status : Status := {})
    (abilityEffect : Option Effect := none)
    (triggeredAbility : Option TriggeredAbility := none)
    (sourceId : Option ObjectId := none)
    (attachedTo : Option ObjectId := none)
    (adventurerCard : Option CardDef := none)
    (isCommander : Bool := false)
    (grantorId? : Option ObjectId := none)
    (hinv : g.CoreInv) :
    let res := g.allocObject printed owner zone controller status abilityEffect
      triggeredAbility sourceId attachedTo adventurerCard isCommander grantorId?
    res.2.owner = owner ∧
    res.2.zone = zone ∧
    (∀ o ∈ res.1.objects,
      (∃ x ∈ g.objects, o.id = x.id ∧ o.owner = x.owner ∧ o.zone = x.zone) ∨
      (o.id = ⟨g.nextObjectId⟩ ∧ o.owner = owner ∧ o.zone = zone)) := by
  unfold allocObject
  dsimp only
  let id : ObjectId := ⟨g.nextObjectId⟩
  let obj : GameObject := {
    id := id, printed := printed, owner := owner, controller := controller,
    zone := zone, status := status, timestamp := g.timestamp + 1,
    abilityEffect := abilityEffect, triggeredAbility := triggeredAbility,
    sourceId := sourceId, attachedTo := if zone == .battlefield then attachedTo else none,
    adventurerCard := adventurerCard, isCommander := isCommander,
    defaultController := if zone == .battlefield then controller else none,
    grantorId? := grantorId?
  }
  let isInit : Bool := true && (g.findObject? obj.id).isNone
  let ev0 : GameEvent := GameEvent.engine g.turnNumber (.materializeObject obj none isInit)
  let g0 : Game := g.pushEvent ev0
  let gStep : Game := g0.applyEngineChange (.materializeObject obj none isInit) (some g.events.size)
  have hpres : ObjIdOwnerZonePreserved gStep (g.change (.materializeObject obj)) := by
    unfold change applyEngineEvent
    dsimp only [GameEvent.change]
    exact applyChange_engine_preserves_idOwnerZone g0 (.materializeObject obj none isInit) (some g.events.size)
  have hfresh : ∀ x ∈ g.objects, x.id ≠ id := by
    intro x hx heq
    have hlt := hinv.objIdBounds x hx
    rw [heq] at hlt
    exact Nat.lt_irrefl _ hlt
  have hv0 : g0.stateIndex.ObjectsValid g0.objects :=
    (pushEvent_preserves_objectsValid g ev0).mpr hinv.indexObjectsValid
  have hno0 : g0.findObjectIdx? id = none := by
    rw [findObjectIdx?_eq_linear hv0 hinv.distinctIds id]
    change g.objects.findIdx? (·.id == id) = none
    cases hfi : g.objects.findIdx? (·.id == id) with
    | none => rfl
    | some idx =>
      have hp := (hinv.distinctIds.findIdx?_eq_some_iff id idx).mp hfi
      exact absurd hp.2 (hfresh _ (Array.getElem_mem hp.1))
  have hstepObjs : ∃ fresh : GameObject,
      gStep.objects = g.objects.push fresh ∧
      fresh.id = id ∧ fresh.owner = owner ∧ fresh.zone = zone := by
    dsimp only [gStep]
    unfold applyEngineChange applyObjectOrStackChange applyMaterializeObject
    dsimp only
    rw [insertIntoZoneList_preserves_objects]
    exact ⟨_, putObject_objects_of_none g0 _ hv0.1 hno0, rfl, rfl, rfl⟩
  obtain ⟨fresh, hgStepObjs, hfid, hfown, hfzone⟩ := hstepObjs
  have hinv' : (g.change (.materializeObject obj)).CoreInv :=
    change_materializeObject_preserves_coreInv obj none true hinv
  have hsz' : (g.change (.materializeObject obj)).objects.size = g.objects.size + 1 := by
    rw [hpres.1, hgStepObjs, Array.size_push]
  have hlast : g.objects.size < (g.change (.materializeObject obj)).objects.size := by omega
  have hlastStep : g.objects.size < gStep.objects.size := by rw [hgStepObjs, Array.size_push]; omega
  have hlastEq := hpres.2 g.objects.size hlastStep hlast
  have hstepLast : gStep.objects[g.objects.size]'hlastStep = fresh := by
    simp [hgStepObjs]
  rw [hstepLast, hfid, hfown, hfzone] at hlastEq
  have hfind : (g.change (.materializeObject obj)).findObject? id =
      some ((g.change (.materializeObject obj)).objects[g.objects.size]'hlast) := by
    rw [findObject?_eq_linear hinv'.indexObjectsValid hinv'.distinctIds id]
    have hidx : (g.change (.materializeObject obj)).objects.findIdx? (·.id == id) = some g.objects.size :=
      (hinv'.distinctIds.findIdx?_eq_some_iff id g.objects.size).mpr ⟨hlast, hlastEq.1⟩
    simp [hidx, Array.getElem?_eq_getElem hlast]
  have hobjEq : (g.change (.materializeObject obj)).object id (g.change_materializeObject_hasObject obj) =
      (g.change (.materializeObject obj)).objects[g.objects.size]'hlast := by
    unfold object
    simp [hfind]
  refine ⟨by rw [hobjEq]; exact hlastEq.2.1, by rw [hobjEq]; exact hlastEq.2.2, ?_⟩
  intro o ho
  obtain ⟨i, hi, rfl⟩ := Array.mem_iff_getElem.mp ho
  have hiStep : i < gStep.objects.size := hpres.1 ▸ hi
  have hiEq := hpres.2 i hiStep hi
  have hlt : i < g.objects.size + 1 := hsz' ▸ hi
  by_cases hprev : i < g.objects.size
  · left
    have hget : gStep.objects[i]'hiStep = g.objects[i]'hprev := by
      simp [hgStepObjs, Array.getElem_push_lt hprev]
    rw [hget] at hiEq
    exact ⟨g.objects[i]'hprev, Array.getElem_mem hprev, hiEq⟩
  · right
    have heqi : i = g.objects.size := by omega
    subst heqi
    rw [hstepLast, hfid, hfown, hfzone] at hiEq
    exact hiEq

/-- CR 400.1: `Game.allocObject` places the newly allocated object in the
requested zone `zone`. -/
theorem allocObject_zone (g : Game) (printed : CardDef) (owner : PlayerId) (zone : Zone)
    (controller : Option PlayerId := none) (status : Status := {})
    (abilityEffect : Option Effect := none)
    (triggeredAbility : Option TriggeredAbility := none)
    (sourceId : Option ObjectId := none)
    (attachedTo : Option ObjectId := none)
    (adventurerCard : Option CardDef := none)
    (isCommander : Bool := false)
    (grantorId? : Option ObjectId := none)
    (hinv : g.CoreInv) :
    (g.allocObject printed owner zone controller status abilityEffect
      triggeredAbility sourceId attachedTo adventurerCard isCommander grantorId?).2.zone = zone :=
  (allocObject_idOwnerZone_spec g printed owner zone controller status abilityEffect
    triggeredAbility sourceId attachedTo adventurerCard isCommander grantorId? hinv).2.1

private theorem allocDeckFold_all_in_zone (cards : List CardDef) (g : Game) (pid : PlayerId)
    (zone : Zone) (isCmd : Bool) (hinv : g.CoreInv) :
    let g' := cards.foldl (fun g c => (g.allocObject c pid zone (isCommander := isCmd)).1) g
    g'.CoreInv ∧
    (∀ o ∈ g'.objects,
      (∃ x ∈ g.objects, o.id = x.id ∧ o.owner = x.owner ∧ o.zone = x.zone) ∨
      (o.owner = pid ∧ o.zone = zone)) := by
  induction cards generalizing g with
  | nil =>
    exact ⟨hinv, fun o ho => Or.inl ⟨o, ho, rfl, rfl, rfl⟩⟩
  | cons c rest ih =>
    simp only [List.foldl_cons]
    have hinv1 : (g.allocObject c pid zone (isCommander := isCmd)).1.CoreInv :=
      allocObject_preserves_coreInv c pid zone (isCommander := isCmd) (hinv := hinv)
    have ⟨_, _, hstep⟩ := allocObject_idOwnerZone_spec g c pid zone (isCommander := isCmd) (hinv := hinv)
    have ⟨hinv2, hall⟩ := ih _ hinv1
    refine ⟨hinv2, fun o ho => ?_⟩
    rcases hall o ho with ⟨y, hy, hyid, hyown, hyz⟩ | hnew
    · rcases hstep y hy with ⟨x, hx, hxid, hxown, hxz⟩ | ⟨_, hown, hz⟩
      · exact Or.inl ⟨x, hx, hyid.trans hxid, hyown.trans hxown, hyz.trans hxz⟩
      · exact Or.inr ⟨hyown.trans hown, hyz.trans hz⟩
    · exact Or.inr hnew

/-- CR 400.1: `Start.materializeSeat` places every new object allocated for
seat `seatIdx` either in that player's own `.library ⟨seatIdx⟩` (deck cards)
or in the shared `.command` zone (commanders), preserving existing objects'
owners and zones. -/
theorem materializeSeat_ok_new_objects_zone {g g' : Game} {seatIdx : Nat}
    {seat : Seat} {teamSize : Nat}
    (hinv : g.CoreInv) (hidx : seatIdx = g.players.size)
    (hok : Start.materializeSeat g seatIdx seat teamSize = .ok g') :
    ∀ o ∈ g'.objects,
      (∃ x ∈ g.objects, o.id = x.id ∧ o.owner = x.owner ∧ o.zone = x.zone) ∨
      (o.owner = ⟨seatIdx⟩ ∧ (o.zone = .library ⟨seatIdx⟩ ∨ o.zone = .command)) := by
  have haddStep : ∀ (pl : Player), pl.id.idx = g.players.size →
      pl.library = #[] → pl.hand = #[] → pl.graveyard = #[] →
      let g1 := g.change (.addPlayer pl)
      let g2 := seat.deck.foldl (fun g c => (g.allocObject c ⟨seatIdx⟩ (.library ⟨seatIdx⟩)).1) g1
      let g3 := seat.commanders.foldl (fun g c => (g.allocObject c ⟨seatIdx⟩ .command (isCommander := true)).1) g2
      ∀ o ∈ g3.objects,
        (∃ x ∈ g.objects, o.id = x.id ∧ o.owner = x.owner ∧ o.zone = x.zone) ∨
        (o.owner = ⟨seatIdx⟩ ∧ (o.zone = .library ⟨seatIdx⟩ ∨ o.zone = .command)) := by
    intro pl hpid hlib hhand hgy
    dsimp only
    have hinv1 : (g.change (.addPlayer pl)).CoreInv :=
      change_addPlayer_preserves_coreInv pl hpid hlib hhand hgy hinv
    have hpres1 : ObjIdOwnerZonePreserved g (g.change (.addPlayer pl)) := by
      unfold change
      rw [applyEngineEvent_of_ne_materialize g g.turnNumber (.addPlayer pl) none (fun _ _ _ h => nomatch h)]
      exact applyChange_engine_preserves_idOwnerZone (g.pushEvent _) (.addPlayer pl) (some g.events.size)
    rw [← Array.foldl_toList, ← Array.foldl_toList]
    have ⟨hinvD, hdeck⟩ := allocDeckFold_all_in_zone seat.deck.toList (g.change (.addPlayer pl)) ⟨seatIdx⟩ (.library ⟨seatIdx⟩) false hinv1
    have ⟨_, hcmd⟩ := allocDeckFold_all_in_zone seat.commanders.toList _ ⟨seatIdx⟩ .command true hinvD
    intro o ho
    rcases hcmd o ho with ⟨y, hy, hyid, hyown, hyz⟩ | ⟨hown, hz⟩
    · rcases hdeck y hy with ⟨z, hz1, hzid, hzown, hzz⟩ | ⟨hown, hz⟩
      · left
        obtain ⟨i, hi1, rfl⟩ := Array.mem_iff_getElem.mp hz1
        have hi0 : i < g.objects.size := hpres1.1 ▸ hi1
        have hiEq := hpres1.2 i hi0 hi1
        exact ⟨g.objects[i]'hi0, Array.getElem_mem hi0,
          hyid.trans (hzid.trans hiEq.1), hyown.trans (hzown.trans hiEq.2.1),
          hyz.trans (hzz.trans hiEq.2.2)⟩
      · exact Or.inr ⟨hyown.trans hown, Or.inl (hyz.trans hz)⟩
    · exact Or.inr ⟨hown, Or.inr hz⟩
  unfold Start.materializeSeat at hok
  by_cases hemp : seat.deck.isEmpty = true
  · simp [hemp, throw, throwThe, MonadExceptOf.throw, bind, Except.bind] at hok
  · simp only [hemp, Bool.false_eq_true, ↓reduceIte, bind, Except.bind] at hok
    cases hval : validateDeck g.format seat.deck with
    | error e => simp [hval, throw, throwThe, MonadExceptOf.throw] at hok
    | ok _ =>
      simp only [hval] at hok
      cases hcomp : seat.companion with
      | none =>
        simp only [hcomp, pure, Except.pure, Except.ok.injEq] at hok
        subst hok
        exact haddStep _ hidx rfl rfl rfl
      | some comp =>
        simp only [hcomp] at hok
        cases hvc : validateCompanion comp (seat.deck ++ seat.commanders) with
        | error e => simp [hvc, throw, throwThe, MonadExceptOf.throw] at hok
        | ok _ =>
          simp only [hvc, pure, Except.pure, Except.ok.injEq] at hok
          subst hok
          exact haddStep _ hidx rfl rfl rfl

/-! =========================================================================
    SECTION 5: CR 400.2 — Face-Down Card Exception in Public Zones
               (`ZoneReducers`, `Layer13`, `EvalExprCore`)
    ========================================================================= -/

/-- CR 400.2: `materializeMovedObject` permits `status.faceDown = true` only
when entering `.battlefield`, `.stack`, or `.exile` with `after.faceDown = true`;
entering any other zone (including `.graveyard`, `.command`, `.ante`, `.library`,
`.hand`, `.outside`) always clears `status.faceDown` to `false`. -/
theorem materializeMovedObject_faceDown_iff (before after : EventObject)
    (toZone : Zone) (entersWith : CounterBag) (evIdx? : Option Nat)
    (newId : ObjectId) (ts : Nat) (printed : CardDef) (existing? : Option GameObject) :
    (materializeMovedObject before after toZone entersWith evIdx? newId ts printed existing?).status.faceDown = true ↔
      (toZone.toOwnerZone after.owner = .battlefield ∨
        toZone.toOwnerZone after.owner = .stack ∨
        toZone.toOwnerZone after.owner = .exile) ∧
      after.faceDown = true := by
  unfold materializeMovedObject
  extract_lets effToZone mergedCounters faceDown prepared sick echoUnpaid bestowed baseStatus status
  have hcb : ∀ (st : Status) (bag : CounterBag), (st.withCounterBag bag).faceDown = st.faceDown := by
    intro st bag
    unfold Status.withCounterBag
    simp
  have hst : status.faceDown = baseStatus.faceDown := by
    dsimp only [status]
    split
    · rfl
    · exact hcb baseStatus mergedCounters
  change status.faceDown = true ↔ _
  rw [hst]
  have hbase : baseStatus.faceDown = ((effToZone == .battlefield || effToZone == .stack || effToZone == .exile) && after.faceDown) := by
    dsimp only [baseStatus, faceDown]
    split
    · rfl
    · split
      · rfl
      · split
        · rfl
        · rename_i h1 h2 h3
          have hb : (effToZone == .battlefield) = false := Bool.eq_false_iff.mpr h1
          have hs : (effToZone == .stack) = false := Bool.eq_false_iff.mpr h2
          have he : (effToZone == .exile) = false := Bool.eq_false_iff.mpr h3
          simp [hb, hs, he]
  rw [hbase]
  simp [effToZone, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, or_assoc]

/-- CR 400.2: Moving an object to `.graveyard`, `.command`, `.ante`, `.library`,
`.hand`, or `.outside` always clears `status.faceDown` to `false`. -/
theorem materializeMovedObject_nonFaceDownZone_faceDown_false (before after : EventObject)
    (toZone : Zone) (entersWith : CounterBag) (evIdx? : Option Nat)
    (newId : ObjectId) (ts : Nat) (printed : CardDef) (existing? : Option GameObject)
    (hnb : toZone ≠ .battlefield) (hns : toZone ≠ .stack) (hne : toZone ≠ .exile) :
    (materializeMovedObject before after toZone entersWith evIdx? newId ts printed existing?).status.faceDown = false := by
  by_cases hfd : (materializeMovedObject before after toZone entersWith evIdx? newId ts printed existing?).status.faceDown = true
  · exfalso
    have ⟨hz, _⟩ := (materializeMovedObject_faceDown_iff before after toZone entersWith evIdx? newId ts printed existing?).mp hfd
    rcases hz with hb | hs | he
    · exact hnb ((Zone.toOwnerZone_eq_battlefield_iff toZone after.owner).mp hb)
    · exact hns ((Zone.toOwnerZone_eq_stack_iff toZone after.owner).mp hs)
    · exact hne ((Zone.toOwnerZone_eq_exile_iff toZone after.owner).mp he)
  · cases h : (materializeMovedObject before after toZone entersWith evIdx? newId ts printed existing?).status.faceDown
    · rfl
    · exact absurd h hfd

/-- CR 400.2: Creating an object via `applyZoneCreatedEvent` yields
`status.faceDown = true` if and only if the target zone is `.battlefield`,
`.stack`, or `.exile` and `object.faceDown = true`. -/
theorem applyZoneCreatedEvent_faceDown_iff (g : Game)
    (object : EventObject) (controller : PlayerId) (evIdx? : Option Nat)
    (hinv : g.CoreInv)
    (hfresh : g.findObjectIdx? (object.id.getD ⟨g.nextObjectId⟩) = none) :
    ∀ o ∈ (g.applyZoneCreatedEvent object controller evIdx?).objects,
      o.id = object.id.getD ⟨g.nextObjectId⟩ →
        (o.status.faceDown = true ↔
          (object.zone.toOwnerZone object.owner = .battlefield ∨
            object.zone.toOwnerZone object.owner = .stack ∨
            object.zone.toOwnerZone object.owner = .exile) ∧
          object.faceDown = true) := by
  have hcb : ∀ (st : Status) (bag : CounterBag), (st.withCounterBag bag).faceDown = st.faceDown := by
    intro st bag
    unfold Status.withCounterBag
    simp
  have hnotmem : ∀ x ∈ g.objects, x.id ≠ object.id.getD ⟨g.nextObjectId⟩ := by
    intro x hx heq
    rw [findObjectIdx?_eq_linear hinv.indexObjectsValid hinv.distinctIds] at hfresh
    obtain ⟨idx, hidx, rfl⟩ := Array.mem_iff_getElem.mp hx
    have hsome := (hinv.distinctIds.findIdx?_eq_some_iff (object.id.getD ⟨g.nextObjectId⟩) idx).mpr ⟨hidx, heq⟩
    rw [hsome] at hfresh
    cases hfresh
  intro o ho hid
  unfold applyZoneCreatedEvent at ho
  dsimp only at ho
  rw [insertIntoZoneList_preserves_objects, putObject_objects_of_none g _ hinv.indexObjectsValid.1 hfresh,
    Array.mem_push] at ho
  rcases ho with hmem | rfl
  · exact absurd hid (hnotmem o hmem)
  · have hst : ∀ (bs : Status), (if object.counters.isEmpty then bs else bs.withCounterBag object.counters).faceDown = bs.faceDown := by
      intro bs
      split
      · rfl
      · exact hcb bs object.counters
    dsimp only
    rw [hst]
    cases htz : object.zone.toOwnerZone object.owner with
    | battlefield =>
      simp
    | stack =>
      simp
    | exile =>
      simp
    | library _ | hand _ | graveyard _ | command | ante | outside _ =>
      simp

/-- CR 400.2: Creating an object via `applyZoneCreatedEvent` in `.graveyard`,
`.command`, `.ante`, `.library`, `.hand`, or `.outside` always creates a
face-up object (`status.faceDown = false`). -/
theorem applyZoneCreatedEvent_nonFaceDownZone_faceDown_false (g : Game)
    (object : EventObject) (controller : PlayerId) (evIdx? : Option Nat)
    (hnb : object.zone ≠ .battlefield) (hns : object.zone ≠ .stack) (hne : object.zone ≠ .exile)
    (hinv : g.CoreInv)
    (hfresh : g.findObjectIdx? (object.id.getD ⟨g.nextObjectId⟩) = none) :
    ∀ o ∈ (g.applyZoneCreatedEvent object controller evIdx?).objects,
      o.id = object.id.getD ⟨g.nextObjectId⟩ → o.status.faceDown = false := by
  intro o ho hid
  by_cases hfd : o.status.faceDown = true
  · exfalso
    have ⟨hz, _⟩ := (applyZoneCreatedEvent_faceDown_iff g object controller evIdx? hinv hfresh o ho hid).mp hfd
    rcases hz with hb | hs | he
    · exact hnb ((Zone.toOwnerZone_eq_battlefield_iff object.zone object.owner).mp hb)
    · exact hns ((Zone.toOwnerZone_eq_stack_iff object.zone object.owner).mp hs)
    · exact hne ((Zone.toOwnerZone_eq_exile_iff object.zone object.owner).mp he)
  · cases h : o.status.faceDown
    · rfl
    · exact absurd h hfd

/-- CR 400.2: `isFaceDownMasked` applies strictly to face-down objects in the
public `.battlefield` or `.stack` zones. -/
theorem isFaceDownMasked_implies_public (o : GameObject)
    (h : isFaceDownMasked o = true) :
    o.zone.isPublic = true ∧ (o.zone = .battlefield ∨ o.zone = .stack) := by
  unfold isFaceDownMasked at h
  simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at h
  rcases h.2 with hb | hs
  · exact ⟨by rw [hb]; rfl, Or.inl hb⟩
  · exact ⟨by rw [hs]; rfl, Or.inr hs⟩

/-- CR 400.2: `isFaceDownExiled` applies strictly to face-down objects in the
public `.exile` zone. -/
theorem isFaceDownExiled_implies_public (o : GameObject)
    (h : isFaceDownExiled o = true) :
    o.zone.isPublic = true ∧ o.zone = .exile := by
  unfold isFaceDownExiled at h
  simp only [Bool.and_eq_true, beq_iff_eq] at h
  exact ⟨by rw [h.2]; rfl, h.2⟩

/-- CR 400.2: Face-up objects are never face-down masked on battlefield/stack. -/
theorem isFaceDownMasked_false_of_faceUp (o : GameObject) (h : o.status.faceDown = false) :
    isFaceDownMasked o = false := by
  simp [isFaceDownMasked, h]

/-- CR 400.2: Face-up objects are never face-down masked in exile. -/
theorem isFaceDownExiled_false_of_faceUp (o : GameObject) (h : o.status.faceDown = false) :
    isFaceDownExiled o = false := by
  simp [isFaceDownExiled, h]

/-- CR 400.2 / 708.2a: Every face-down battlefield or stack object has an empty
copiable name `""` regardless of its face-down variant (default 2/2, ward 2/2,
Forest, or Cyberman), hiding its printed card face. -/
theorem copiableValues_faceDownMasked_name_empty (g : Game) (o : GameObject)
    (h : isFaceDownMasked o = true) :
    (g.copiableValues o).name = "" := by
  unfold copiableValues
  simp only [h, ↓reduceIte]
  split
  · rfl
  · split <;> rfl

/-- CR 400.2 / 708.2a: With no active Layer-3 name overrides and no attached
permanents, a face-down object in public `.battlefield` or `.stack` has empty
evaluated name `""`, hiding its printed face. -/
theorem name_faceDownMasked_noL3 (g : Game) (o : GameObject)
    (hfd : isFaceDownMasked o = true)
    (heff : g.activeEffects = #[]) (hlki : o.isLkiSnapshot = false)
    (hnoAtt : ∀ att ∈ g.battlefield, att.id ≠ o.id → att.attachedTo ≠ some o.id) :
    g.name o = "" := by
  rw [g.name_eq_baseCard_name_noL3 o heff hlki hnoAtt]
  unfold baseCard
  have hstatusFd : o.status.faceDown = true := by
    unfold isFaceDownMasked at hfd
    exact (Bool.and_eq_true _ _ |>.mp hfd).1
  simp only [hstatusFd, Bool.not_true, Bool.and_false, Bool.false_and]
  exact copiableValues_faceDownMasked_name_empty g o hfd

/-- CR 400.2: With no active continuous effects and no attached permanents, a
face-up non-LKI, non-Room object in any public zone exposes its printed face
name (`g.name o = o.printed.name`). -/
theorem name_faceUp_public_noL3 (g : Game) (o : GameObject)
    (hfu : o.status.faceDown = false)
    (hnonRoom : o.printed.isRoomCard = false)
    (heff : g.activeEffects = #[]) (hlki : o.isLkiSnapshot = false)
    (hnoAtt : ∀ att ∈ g.battlefield, att.id ≠ o.id → att.attachedTo ≠ some o.id) :
    g.name o = o.printed.name := by
  rw [g.name_eq_baseCard_name_noL3 o heff hlki hnoAtt]
  unfold baseCard copiableValues unmaskedCopiableValues
  have hls : g.layerSummary.hasCopy = false := by
    unfold layerSummary; simp [heff]
  simp [isFaceDownMasked_false_of_faceUp o hfu, isFaceDownExiled_false_of_faceUp o hfu,
    hlki, hls, hnonRoom]

/-- CR 400.2 / 406.3a: A face-down exiled card has all face characteristics
stripped in `copiableValues` (empty name, types, subtypes, supertypes, colors,
and mana cost). -/
theorem copiableValues_faceDownExiled_empty_characteristics (g : Game) (o : GameObject)
    (hfd : o.status.faceDown = true) (hz : o.zone = .exile) :
    let c := g.copiableValues o
    c.name = "" ∧ c.types = #[] ∧ c.subtypes = #[] ∧ c.supertypes = #[] ∧
      c.colors = ColorSet.empty ∧ c.manaCost = ManaCost.empty := by
  have h := g.copiableValues_faceDownExiled o hfd hz
  rw [h]
  refine ⟨rfl, rfl, rfl, rfl, ?_, rfl⟩
  simp [CardDef.colors, ManaCost.colors, ManaCost.empty]
  rfl

/-- CR 400.2 / 406.3a: When `EvalExpr.collectInZonesCandidates` scans public
`ZoneKind.exile` containing a single face-down exiled card, it exposes only a
stripped `ObjectView.lki` with `faceDown = true`, empty name, empty types, and
empty colors (hiding the card's printed face). -/
theorem collectInZonesCandidates_exile_faceDown_singleton
    (ops : EvalExpr.CharacteristicOps) (st : Game) (env : EvalEnv)
    (o : GameObject) (hex : st.zoneObjects .exile = #[o])
    (hfd : o.status.faceDown = true) :
    (EvalExpr.collectInZonesCandidates ops st env #[.exile] false #[] false #[] #[]).1 =
      #[.lki {
        id := some o.id
        owner := o.owner
        controller := o.controller
        zone := .exile
        faceDown := true
        warpedTurn := o.status.warpedTurn
        counters := o.status.toCounterBag
        token := o.printed.isToken
        isCopy := o.isCopy
        isCommander := o.isCommander
      }] := by
  unfold EvalExpr.collectInZonesCandidates
  simp [hex, hfd]

/-- CR 400.2: When `EvalExpr.collectInZonesCandidates` scans public
`ZoneKind.exile` containing a single face-up exiled card, it exposes the live
object `.live o` with its full printed face. -/
theorem collectInZonesCandidates_exile_faceUp_singleton
    (ops : EvalExpr.CharacteristicOps) (st : Game) (env : EvalEnv)
    (o : GameObject) (hex : st.zoneObjects .exile = #[o])
    (hfu : o.status.faceDown = false) :
    (EvalExpr.collectInZonesCandidates ops st env #[.exile] false #[] false #[] #[]).1 =
      #[.live o] := by
  unfold EvalExpr.collectInZonesCandidates
  simp [hex, hfu]

/-! =========================================================================
    SECTION 6: CR 400.2 — Public vs. Hidden Zone Face Visibility, Reveal
               Persistence & Console Rendering
    ========================================================================= -/

/-- CR 400.2: Revealing cards (`PlayerEvent.revealed`) never modifies game
objects, zones, or player zone arrays. -/
theorem applyPlayerEvent_revealed_eq (g : Game) (p : PlayerId) (ids : Array ObjectId) :
    g.applyPlayerEvent (.revealed p ids) = g := rfl

/-- CR 400.2: `applyChange` on `PlayerEvent.revealed` is the identity on game
state (no card leaves its hidden zone and no zone ceases to be hidden). -/
theorem applyChange_revealed_eq (g : Game) (p : PlayerId) (ids : Array ObjectId)
    (evIdx? : Option Nat := none) :
    g.applyChange (.rules (.player (.revealed p ids))) evIdx? = g := by
  unfold applyChange
  rfl

/-- CR 400.2: Looking at cards (`PlayerEvent.lookedAt`) never modifies game
objects, zones, or player zone arrays. -/
theorem applyPlayerEvent_lookedAt_eq (g : Game) (p : PlayerId) (ids : Array ObjectId) :
    g.applyPlayerEvent (.lookedAt p ids) = g := rfl

/-- CR 400.2: `applyChange` on `PlayerEvent.lookedAt` is the identity on game
state. -/
theorem applyChange_lookedAt_eq (g : Game) (p : PlayerId) (ids : Array ObjectId)
    (evIdx? : Option Nat := none) :
    g.applyChange (.rules (.player (.lookedAt p ids))) evIdx? = g := by
  unfold applyChange
  rfl

/-- CR 400.2: Replaying a `PlayerEvent.revealed` event (even revealing every
card in a player's hand or library) preserves `objects`, `players`, every
object's zone, and the hidden-zone status of `.hand p` and `.library p`. -/
theorem replayEventCore_revealed_preserves_zones_and_hidden (g : Game)
    (turn : Nat) (p : PlayerId) (ids : Array ObjectId)
    (cause : EventCause) (batch : Option BatchId) :
    let g' := g.replayEventCore (.rules turn (.player (.revealed p ids)) cause batch)
    g'.objects = g.objects ∧
    g'.players = g.players ∧
    (Zone.hand p).isHidden = true ∧
    (Zone.library p).isHidden = true ∧
    (∀ o ∈ g'.objects, o.zone = .hand p ∨ o.zone = .library p →
      o.zone.isHidden = true ∧ o.zone.isPublic = false) := by
  dsimp only
  have hchg : (g.pushEvent (.rules turn (.player (.revealed p ids)) cause batch)).applyChange
      (.rules (.player (.revealed p ids))) (some g.events.size) =
      g.pushEvent (.rules turn (.player (.revealed p ids)) cause batch) :=
    applyChange_revealed_eq _ p ids (some g.events.size)
  have hobj : (g.replayEventCore (.rules turn (.player (.revealed p ids)) cause batch)).objects = g.objects := by
    unfold replayEventCore
    dsimp only [GameEvent.change]
    rw [hchg]
    rfl
  have hpl : (g.replayEventCore (.rules turn (.player (.revealed p ids)) cause batch)).players = g.players := by
    unfold replayEventCore
    dsimp only [GameEvent.change]
    rw [hchg]
    rfl
  refine ⟨hobj, hpl, rfl, rfl, ?_⟩
  intro o _ hor
  rcases hor with hh | hl
  · rw [hh]; exact ⟨rfl, rfl⟩
  · rw [hl]; exact ⟨rfl, rfl⟩

/-- CR 400.2: Installing a continuous `PlayerRule.handRevealed` effect (e.g.
"reveal your hand for the rest of the turn") preserves `objects` and `players`
unchanged, so every card in `p`'s hand remains in hidden zone `Zone.hand p`
(`isHidden = true`, `isPublic = false`) even while all cards in that hand are
revealed. -/
theorem applyContinuousEffectEvent_handRevealed_preserves_hand_hidden (g : Game)
    (eid : EffectId) (p : PlayerId) (dur : EffectDuration) :
    let g' := g.applyContinuousEffectEvent (.created eid (.playerRule p .handRevealed dur))
    g'.objects = g.objects ∧
    g'.players = g.players ∧
    (Zone.hand p).isHidden = true ∧
    (Zone.hand p).isPublic = false ∧
    (∀ o ∈ g'.objects, o.zone = .hand p → o.zone.isHidden = true ∧ o.zone.isPublic = false) := by
  dsimp only
  refine ⟨rfl, rfl, rfl, rfl, ?_⟩
  intro o _ hh
  rw [hh]
  exact ⟨rfl, rfl⟩

/-- CR 400.2: Installing an `.untilEndOfTurn` `PlayerRule.handRevealed` effect
causes `g'.handRevealedThisTurn p = true`, demonstrating non-vacuously that a
hand with all cards revealed still has `(Zone.hand p).isHidden = true`. -/
theorem applyContinuousEffectEvent_handRevealed_sets_flag (g : Game)
    (eid : EffectId) (p : PlayerId) :
    let g' := g.applyContinuousEffectEvent (.created eid (.playerRule p .handRevealed .untilEndOfTurn))
    g'.handRevealedThisTurn p = true ∧
    (Zone.hand p).isHidden = true ∧
    (Zone.hand p).isPublic = false := by
  dsimp only
  refine ⟨?_, rfl, rfl⟩
  let g' := g.applyContinuousEffectEvent (.created eid (.playerRule p .handRevealed .untilEndOfTurn))
  have hdur : g'.durationActive .untilEndOfTurn = true := by
    have hpos : ∃ k, (g'.activeEffects.size + 6) * 2 = k + 1 :=
      ⟨(g'.activeEffects.size + 6) * 2 - 1, by omega⟩
    obtain ⟨k, hk⟩ := hpos
    unfold durationActive
    rw [hk]
    rfl
  unfold handRevealedThisTurn
  change (g.activeEffects.push (eid, .playerRule p .handRevealed .untilEndOfTurn)).any
    (fun (_, s) => match s with | .playerRule q .handRevealed d => q == p && g'.durationActive d | _ => false) = true
  rw [Array.any_push]
  simp [hdur]

end Game
end Mtg.Engine

namespace Mtg.Demo.Render

open Mtg.Engine

private local instance instLawfulBEqPlayerIdRender : LawfulBEq PlayerId where
  eq_of_beq {a b} h := by
    cases a; cases b
    rename_i i1 i2
    change (i1 == i2) = true at h
    exact congrArg PlayerId.mk (beq_iff_eq.mp h)
  rfl {a} := by
    cases a with
    | mk i => exact beq_self_eq_true i

private local instance instLawfulBEqObjectIdRender : LawfulBEq ObjectId where
  eq_of_beq {a b} h := by
    cases a; cases b
    rename_i r1 r2
    change (r1 == r2) = true at h
    exact congrArg ObjectId.mk (beq_iff_eq.mp h)
  rfl {a} := by
    cases a with
    | mk r => exact beq_self_eq_true r

private def ownedZonesLoop (pls : List Player) (acc : Array Zone) : Array Zone :=
  match pls with
  | [] => acc
  | pl :: rest =>
    ownedZonesLoop rest (((acc.push (.library pl.id)).push (.hand pl.id)).push (.graveyard pl.id))

private theorem forIn_allZones_eq (pls : List Player) (acc : Array Zone) :
    (forIn (m := Id) pls acc (fun pl zs =>
      ForInStep.yield (((zs.push (.library pl.id)).push (.hand pl.id)).push (.graveyard pl.id)))) =
    ownedZonesLoop pls acc := by
  induction pls generalizing acc with
  | nil => rfl
  | cons pl rest ih =>
    simp only [List.forIn_cons, ownedZonesLoop]
    exact ih _

private theorem allZones_eq_ownedZonesLoop (g : Game) :
    allZones g =
      (((((ownedZonesLoop g.players.toList #[]).push .battlefield).push .stack).push .exile).push .command).push .ante := by
  unfold allZones
  simp only [Id.run, pure, bind, ← Array.forIn_toList]
  rw [forIn_allZones_eq]

private theorem ownedZonesLoop_size (pls : List Player) (acc : Array Zone) :
    (ownedZonesLoop pls acc).size = acc.size + 3 * pls.length := by
  induction pls generalizing acc with
  | nil => simp [ownedZonesLoop]
  | cons pl rest ih =>
    simp only [ownedZonesLoop, List.length_cons]
    rw [ih]
    simp only [Array.size_push]
    omega

private theorem ownedZonesLoop_mem_iff (pls : List Player) (acc : Array Zone) (z : Zone) :
    z ∈ ownedZonesLoop pls acc ↔
      z ∈ acc ∨ ∃ pl ∈ pls, z = .library pl.id ∨ z = .hand pl.id ∨ z = .graveyard pl.id := by
  induction pls generalizing acc with
  | nil => simp [ownedZonesLoop]
  | cons pl rest ih =>
    simp only [ownedZonesLoop]
    rw [ih]
    simp only [Array.mem_push, List.mem_cons]
    constructor
    · rintro ((((h | rfl) | rfl) | rfl) | ⟨q, hq, hzq⟩)
      · exact Or.inl h
      · exact Or.inr ⟨pl, Or.inl rfl, Or.inl rfl⟩
      · exact Or.inr ⟨pl, Or.inl rfl, Or.inr (Or.inl rfl)⟩
      · exact Or.inr ⟨pl, Or.inl rfl, Or.inr (Or.inr rfl)⟩
      · exact Or.inr ⟨q, Or.inr hq, hzq⟩
    · rintro (h | ⟨q, (rfl | hq), (rfl | rfl | rfl)⟩)
      · exact Or.inl (Or.inl (Or.inl (Or.inl h)))
      · exact Or.inl (Or.inl (Or.inl (Or.inr rfl)))
      · exact Or.inl (Or.inl (Or.inr rfl))
      · exact Or.inl (Or.inr rfl)
      · exact Or.inr ⟨q, hq, Or.inl rfl⟩
      · exact Or.inr ⟨q, hq, Or.inr (Or.inl rfl)⟩
      · exact Or.inr ⟨q, hq, Or.inr (Or.inr rfl)⟩

private theorem ownedZonesLoop_filter_size (pls : List Player) (acc : Array Zone)
    (pred : Zone → Bool) (k : Nat)
    (hstep : ∀ p : PlayerId,
      (if pred (.library p) then 1 else 0) +
      (if pred (.hand p) then 1 else 0) +
      (if pred (.graveyard p) then 1 else 0) = k) :
    ((ownedZonesLoop pls acc).filter pred).size = (acc.filter pred).size + k * pls.length := by
  induction pls generalizing acc with
  | nil => simp [ownedZonesLoop]
  | cons pl rest ih =>
    simp only [ownedZonesLoop, List.length_cons]
    rw [ih]
    have hp : ∀ (a : Array Zone) (z : Zone),
        ((a.push z).filter pred).size = (a.filter pred).size + (if pred z then 1 else 0) := by
      intro a z
      rw [Array.filter_push]
      split <;> simp
    rw [hp, hp, hp]
    have hs := hstep pl.id
    rw [Nat.mul_succ]
    omega

/-- CR 400.1: `Mtg.Demo.Render.allZones g` tracks exact `3 * g.players.size + 5`
in-game zones: each player's library, hand, and graveyard, plus the five shared
zones (battlefield, stack, exile, command, and ante). -/
theorem allZones_size (g : Game) :
    (allZones g).size = 3 * g.players.size + 5 := by
  rw [allZones_eq_ownedZonesLoop]
  simp only [Array.size_push, ownedZonesLoop_size, Array.size_empty, Array.length_toList]
  omega

/-- CR 400.1: Exact membership characterization of `Mtg.Demo.Render.allZones g`. -/
theorem allZones_mem_iff (g : Game) (z : Zone) :
    z ∈ allZones g ↔
      (∃ pl ∈ g.players, z = .library pl.id ∨ z = .hand pl.id ∨ z = .graveyard pl.id) ∨
      z = .battlefield ∨ z = .stack ∨ z = .exile ∨ z = .command ∨ z = .ante := by
  rw [allZones_eq_ownedZonesLoop]
  simp only [Array.mem_push, ownedZonesLoop_mem_iff, Array.not_mem_empty, false_or,
    Array.mem_toList_iff]
  constructor
  · rintro (((((h | rfl) | rfl) | rfl) | rfl) | rfl)
    · exact Or.inl h
    · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inr (Or.inl rfl))
    · exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl))))
  · rintro (h | rfl | rfl | rfl | rfl | rfl)
    · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl h))))
    · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr rfl))))
    · exact Or.inl (Or.inl (Or.inl (Or.inr rfl)))
    · exact Or.inl (Or.inl (Or.inr rfl))
    · exact Or.inl (Or.inr rfl)
    · exact Or.inr rfl

/-- CR 400.1 / 400.11a: `Zone.outside p` is never included in `allZones g`. -/
theorem allZones_excludes_outside (g : Game) (p : PlayerId) :
    Zone.outside p ∉ allZones g := by
  rw [allZones_mem_iff]
  rintro (⟨_, _, h | h | h⟩ | h | h | h | h | h) <;> cases h

/-- CR 400.1: Exact count of player-owned zones in `allZones g` is
`3 * g.players.size`. -/
theorem allZones_owned_count (g : Game) :
    ((allZones g).filter Zone.isOwned).size = 3 * g.players.size := by
  rw [allZones_eq_ownedZonesLoop]
  have hp : ∀ (a : Array Zone) (z : Zone),
      ((a.push z).filter Zone.isOwned).size = (a.filter Zone.isOwned).size + (if z.isOwned then 1 else 0) := by
    intro a z; rw [Array.filter_push]; split <;> simp
  rw [hp, hp, hp, hp, hp]
  rw [ownedZonesLoop_filter_size g.players.toList #[] Zone.isOwned 3 (fun _ => rfl)]
  simp [Zone.isOwned]

/-- CR 400.1: Exact count of shared zones (`owner?.isNone`) in `allZones g` is `5`. -/
theorem allZones_shared_count (g : Game) :
    ((allZones g).filter (fun z => z.owner?.isNone)).size = 5 := by
  rw [allZones_eq_ownedZonesLoop]
  have hp : ∀ (a : Array Zone) (z : Zone),
      ((a.push z).filter (fun z => z.owner?.isNone)).size =
        (a.filter (fun z => z.owner?.isNone)).size + (if z.owner?.isNone then 1 else 0) := by
    intro a z; rw [Array.filter_push]; split <;> simp
  rw [hp, hp, hp, hp, hp]
  rw [ownedZonesLoop_filter_size g.players.toList #[] (fun z => z.owner?.isNone) 0 (fun _ => rfl)]
  simp [Zone.owner?]

/-- CR 400.2: Exact count of public zones in `allZones g` is `g.players.size + 5`
(every player's graveyard plus the five shared public zones). -/
theorem allZones_public_count (g : Game) :
    ((allZones g).filter Zone.isPublic).size = g.players.size + 5 := by
  rw [allZones_eq_ownedZonesLoop]
  have hp : ∀ (a : Array Zone) (z : Zone),
      ((a.push z).filter Zone.isPublic).size = (a.filter Zone.isPublic).size + (if z.isPublic then 1 else 0) := by
    intro a z; rw [Array.filter_push]; split <;> simp
  rw [hp, hp, hp, hp, hp]
  rw [ownedZonesLoop_filter_size g.players.toList #[] Zone.isPublic 1 (fun _ => rfl)]
  simp [Zone.isPublic]

/-- CR 400.2: Exact count of hidden zones in `allZones g` is `2 * g.players.size`
(every player's library and hand). -/
theorem allZones_hidden_count (g : Game) :
    ((allZones g).filter Zone.isHidden).size = 2 * g.players.size := by
  rw [allZones_eq_ownedZonesLoop]
  have hp : ∀ (a : Array Zone) (z : Zone),
      ((a.push z).filter Zone.isHidden).size = (a.filter Zone.isHidden).size + (if z.isHidden then 1 else 0) := by
    intro a z; rw [Array.filter_push]; split <;> simp
  rw [hp, hp, hp, hp, hp]
  rw [ownedZonesLoop_filter_size g.players.toList #[] Zone.isHidden 2 (fun _ => rfl)]
  simp [Zone.isHidden, Zone.isPublic]

private theorem nodup_push_toList {α : Type} {a : Array α} {x : α}
    (hnd : a.toList.Nodup) (hnot : x ∉ a) :
    (a.push x).toList.Nodup := by
  rw [Array.toList_push, List.nodup_append]
  refine ⟨hnd, List.nodup_cons.mpr ⟨List.not_mem_nil, List.nodup_nil⟩, ?_⟩
  intro y hy z hz heq
  simp only [List.mem_singleton] at hz
  subst hz; subst heq
  exact hnot (Array.mem_toList_iff.mp hy)

private theorem ownedZonesLoop_nodup (pls : List Player) (acc : Array Zone)
    (hacc : acc.toList.Nodup)
    (hpids : (pls.map (·.id)).Nodup)
    (hdisj : ∀ pl ∈ pls, Zone.library pl.id ∉ acc ∧ Zone.hand pl.id ∉ acc ∧ Zone.graveyard pl.id ∉ acc) :
    (ownedZonesLoop pls acc).toList.Nodup := by
  induction pls generalizing acc with
  | nil => exact hacc
  | cons pl rest ih =>
    rw [List.map_cons, List.nodup_cons] at hpids
    simp only [ownedZonesLoop]
    have ⟨hL, hH, hG⟩ := hdisj pl List.mem_cons_self
    have hnd1 : (acc.push (.library pl.id)).toList.Nodup := nodup_push_toList hacc hL
    have hnd2 : ((acc.push (.library pl.id)).push (.hand pl.id)).toList.Nodup := by
      refine nodup_push_toList hnd1 ?_
      simp [Array.mem_push, hH]
    have hnd3 : (((acc.push (.library pl.id)).push (.hand pl.id)).push (.graveyard pl.id)).toList.Nodup := by
      refine nodup_push_toList hnd2 ?_
      simp [Array.mem_push, hG]
    refine ih _ hnd3 hpids.2 ?_
    intro q hq
    have hne : q.id ≠ pl.id := fun h => hpids.1 (List.mem_map.mpr ⟨q, hq, h⟩)
    have ⟨hLq, hHq, hGq⟩ := hdisj q (List.mem_cons_of_mem _ hq)
    refine ⟨?_, ?_, ?_⟩
    · simp [Array.mem_push, hLq, hne]
    · simp [Array.mem_push, hHq, hne]
    · simp [Array.mem_push, hGq, hne]

/-- CR 400.1: Under `PlayerSeatsAligned`, `Mtg.Demo.Render.allZones g` contains
no duplicate zones. -/
theorem allZones_nodup_of_seatsAligned {g : Game} (halign : Game.PlayerSeatsAligned g.players) :
    (allZones g).toList.Nodup := by
  rw [allZones_eq_ownedZonesLoop]
  have hpids : (g.players.toList.map (·.id)).Nodup := by
    rw [List.nodup_iff_pairwise_ne, List.pairwise_iff_getElem]
    intro i j hi hj hlt heq
    simp only [List.length_map, Array.length_toList] at hi hj
    simp only [List.getElem_map, Array.getElem_toList] at heq
    have hi' := halign i hi
    have hj' := halign j hj
    have hidx : g.players[i].id.idx = g.players[j].id.idx := congrArg PlayerId.idx heq
    omega
  have hownNd : (ownedZonesLoop g.players.toList #[]).toList.Nodup :=
    ownedZonesLoop_nodup g.players.toList #[] List.nodup_nil hpids (fun _ _ => by simp)
  have hnoShared : ∀ z : Zone, z.owner? = none → z ∉ ownedZonesLoop g.players.toList #[] := by
    intro z hsh hm
    rw [ownedZonesLoop_mem_iff] at hm
    rcases hm with h | ⟨_, _, rfl | rfl | rfl⟩
    · exact (Array.not_mem_empty _) h
    · cases hsh
    · cases hsh
    · cases hsh
  have h1 := nodup_push_toList hownNd (hnoShared .battlefield rfl)
  have h2 : (((ownedZonesLoop g.players.toList #[]).push .battlefield).push .stack).toList.Nodup := by
    refine nodup_push_toList h1 ?_
    simp [Array.mem_push, hnoShared .stack rfl]
  have h3 : ((((ownedZonesLoop g.players.toList #[]).push .battlefield).push .stack).push .exile).toList.Nodup := by
    refine nodup_push_toList h2 ?_
    simp [Array.mem_push, hnoShared .exile rfl]
  have h4 : (((((ownedZonesLoop g.players.toList #[]).push .battlefield).push .stack).push .exile).push .command).toList.Nodup := by
    refine nodup_push_toList h3 ?_
    simp [Array.mem_push, hnoShared .command rfl]
  refine nodup_push_toList h4 ?_
  simp [Array.mem_push, hnoShared .ante rfl]

/-- CR 400.1: `zoneObjectIds` maps per-player zones to the owning seat's
library/hand/graveyard arrays and shared zones to global game collections. -/
theorem zoneObjectIds_all_eq (g : Game) (p : PlayerId) :
    zoneObjectIds g (.library p) = ((g.findPlayer? p).map (·.library)).getD #[] ∧
    zoneObjectIds g (.hand p) = ((g.findPlayer? p).map (·.hand)).getD #[] ∧
    zoneObjectIds g (.graveyard p) = ((g.findPlayer? p).map (·.graveyard)).getD #[] ∧
    zoneObjectIds g .stack = g.stack.map (fun e => e.objectId) ∧
    zoneObjectIds g .battlefield = g.battlefield.map (·.id) ∧
    zoneObjectIds g .exile = (g.zoneObjects .exile).map (·.id) ∧
    zoneObjectIds g .command = (g.zoneObjects .command).map (·.id) ∧
    zoneObjectIds g .ante = (g.zoneObjects .ante).map (·.id) :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- CR 400.2: Every player (and omniscient view) can see card faces in every
public zone (`graveyard`, `battlefield`, `stack`, `exile`, `ante`, `command`). -/
theorem canSeeZoneFaces_of_isPublic (viewer : Option PlayerId) (z : Zone)
    (hpub : z.isPublic = true) :
    canSeeZoneFaces viewer z = true := by
  cases z <;> simp [Zone.isPublic, canSeeZoneFaces] at hpub ⊢

/-- CR 400.2 / 401.2: No viewer can see card faces in any library by default. -/
@[simp] theorem canSeeZoneFaces_library (viewer : Option PlayerId) (p : PlayerId) :
    canSeeZoneFaces viewer (.library p) = false := rfl

/-- CR 400.2: Omniscient view (`none`) can see any hand; a specific player
`some v` can see `p`'s hand faces by default if and only if `v = p`. -/
theorem canSeeZoneFaces_hand_some_iff (v p : PlayerId) :
    canSeeZoneFaces (some v) (.hand p) = true ↔ v = p := by
  simp [canSeeZoneFaces]

/-- CR 400.2: Any player `v ≠ p` cannot see `p`'s hand faces by default. -/
theorem canSeeZoneFaces_hand_other (v p : PlayerId) (hne : v ≠ p) :
    canSeeZoneFaces (some v) (.hand p) = false := by
  simp [canSeeZoneFaces, beq_false_of_ne hne]

/-- CR 400.2: Among in-game zones (`z.kind ≠ .outside`), a zone is public if
and only if EVERY viewer (omniscient or any player) can see its card faces. -/
theorem canSeeZoneFaces_forall_iff_isPublic (z : Zone) (hout : z.kind ≠ .outside) :
    (∀ viewer : Option PlayerId, canSeeZoneFaces viewer z = true) ↔ z.isPublic = true := by
  constructor
  · intro hall
    cases z with
    | library p =>
      have h := hall none
      cases h
    | hand p =>
      have h := hall (some ⟨p.idx + 1⟩)
      have hne : (⟨p.idx + 1⟩ : PlayerId) ≠ p := by
        intro heq
        have hidx : p.idx + 1 = p.idx := congrArg PlayerId.idx heq
        omega
      rw [canSeeZoneFaces_hand_other _ p hne] at h
      cases h
    | outside _ => exact absurd rfl hout
    | battlefield | graveyard _ | stack | exile | command | ante => rfl
  · intro hpub viewer
    exact canSeeZoneFaces_of_isPublic viewer z hpub

/-- CR 400.2: Quantifying strictly over player viewers (`some v`), an in-game
zone is public if and only if every player can see its card faces. -/
theorem canSeeZoneFaces_some_forall_iff_isPublic (z : Zone) (hout : z.kind ≠ .outside) :
    (∀ v : PlayerId, canSeeZoneFaces (some v) z = true) ↔ z.isPublic = true := by
  constructor
  · intro hall
    cases z with
    | library p =>
      have h := hall p
      cases h
    | hand p =>
      have h := hall ⟨p.idx + 1⟩
      have hne : (⟨p.idx + 1⟩ : PlayerId) ≠ p := by
        intro heq
        have hidx : p.idx + 1 = p.idx := congrArg PlayerId.idx heq
        omega
      rw [canSeeZoneFaces_hand_other _ p hne] at h
      cases h
    | outside _ => exact absurd rfl hout
    | battlefield | graveyard _ | stack | exile | command | ante => rfl
  · intro hpub v
    exact canSeeZoneFaces_of_isPublic (some v) z hpub

/-- CR 400.2: Every viewer can see a face-up card in the public exile zone. -/
theorem canSeeExiledObject_faceUp (g : Game) (o : GameObject) (viewer : Option PlayerId)
    (hfu : o.status.faceDown = false) :
    canSeeExiledObject g o viewer = true := by
  unfold canSeeExiledObject
  cases viewer <;> simp [hfu]

/-- CR 400.2 / 406.3: A face-down exiled card without foretell ownership,
look/face-down play permissions, or `PlayerEvent.lookedAt` authorization cannot
be seen by any player `some vp` (even its owner). -/
theorem canSeeExiledObject_faceDown_unauthorized (g : Game) (o : GameObject) (vp : PlayerId)
    (hfd : o.status.faceDown = true)
    (hft : o.status.foretoldBy = none)
    (hpermA : g.activePlayPermissions o = #[])
    (hpermE : g.playPermissionEntriesOf o.id = #[])
    (hlook : ∀ ev ∈ g.events, ∀ p ids,
      ev.change = .rules (.player (.lookedAt p ids)) → o.id ∉ ids) :
    canSeeExiledObject g o (some vp) = false := by
  unfold canSeeExiledObject
  simp only [hfd, Bool.not_true, Bool.false_eq_true, ↓reduceIte, hft, hpermA, hpermE,
    Array.any_empty, Bool.or_self, Bool.false_or]
  rw [Array.any_eq_false]
  intro i hi
  cases hc : (g.events[i]'hi).change with
  | engine _ => simp
  | rules r =>
    cases r with
    | player pe =>
      cases pe with
      | lookedAt p ids =>
        have hnot : o.id ∉ ids := hlook (g.events[i]'hi) (Array.getElem_mem hi) p ids hc
        simp only [Bool.and_eq_true, Array.contains_iff_mem, not_and]
        exact fun hm => absurd hm hnot
      | _ => simp
    | _ => simp

/-- CR 400.2: `zoneLine` renders the full printed face `exileLine g o` for a
face-up exiled card to every viewer. -/
theorem zoneLine_exile_faceUp (g : Game) (o : GameObject) (viewer : Option PlayerId)
    (hfind : g.findObject? o.id = some o) (hfu : o.status.faceDown = false) :
    zoneLine g .exile o.id viewer = exileLine g o := by
  unfold zoneLine
  simp [hfind, canSeeExiledObject_faceUp g o viewer hfu]

/-- CR 400.2 / 406.3: `zoneLine` hides the card face of an unauthorized
face-down exiled card behind a redacted placeholder. -/
theorem zoneLine_exile_faceDown_redacted (g : Game) (o : GameObject) (vp : PlayerId)
    (hfind : g.findObject? o.id = some o)
    (hcant : canSeeExiledObject g o (some vp) = false) :
    zoneLine g .exile o.id (some vp) =
      s!"{o.id} (face-down exiled card owned by {g.playerName o.owner})" := by
  unfold zoneLine
  simp [hfind, hcant]

/-- CR 400.2 / 401.2: With no active scry/look, `zoneBlock` shows only the
count for any library to every viewer (hiding all card faces). -/
theorem zoneBlock_library_noLook (g : Game) (owner : PlayerId) (viewer : Option PlayerId)
    (hlook : libraryLook? g = none) :
    zoneBlock g (.library owner) viewer =
      s!"zone {zoneLabel g (.library owner)} ({(zoneObjectIds g (.library owner)).size})" := by
  unfold zoneBlock
  simp [hlook]

/-- CR 400.2 / 402.1: For a non-owner viewer when the hand is not revealed and
no individual card in that hand is revealed (e.g. CR 702.57b Forecast),
`zoneBlock` shows only the card count for a hand (hiding all card faces). -/
theorem zoneBlock_hand_hidden (g : Game) (owner v : PlayerId)
    (hne : v ≠ owner) (hnoRev : g.handRevealedThisTurn owner = false)
    (hnoCardRev : ((zoneObjectIds g (.hand owner)).filter (g.isIndividuallyRevealedInHand ·)).isEmpty = true) :
    zoneBlock g (.hand owner) (some v) =
      s!"zone {zoneLabel g (.hand owner)} ({(zoneObjectIds g (.hand owner)).size})" := by
  unfold zoneBlock
  simp [canSeeZoneFaces_hand_other v owner hne, hnoRev, hnoCardRev]

/-- CR 400.2: In `canSeeObjectChoice`, candidates located in any non-exile
public zone (`.battlefield`, `.graveyard _`, `.stack`, `.command`, `.ante`) are
visible to every viewer. -/
theorem canSeeObjectChoice_public_nonExile (g : Game) (viewer : Option PlayerId)
    (chooser : PlayerId) (spec : ObjectChoiceSpec) (live : Array ObjectId)
    (hpub : ∀ id ∈ live, ∀ o, g.findObject? id = some o →
      o.zone.isPublic = true ∧ o.zone ≠ .exile) :
    canSeeObjectChoice g viewer chooser spec live = true := by
  unfold canSeeObjectChoice
  cases viewer with
  | none => rfl
  | some vp =>
    dsimp only
    split
    · rfl
    · split
      · rfl
      · split
        · rw [Array.all_eq_true]
          intro i hi
          cases hf : g.findObject? (live[i]'hi) with
          | none => rfl
          | some o =>
            have ⟨hp, _⟩ := hpub (live[i]'hi) (Array.getElem_mem hi) o hf
            cases hz : o.zone <;> simp [Zone.isPublic, hz] at hp ⊢
        · rw [Array.all_eq_true]
          intro i hi
          cases hf : g.findObject? (live[i]'hi) with
          | none => rfl
          | some o =>
            have ⟨hp, hne⟩ := hpub (live[i]'hi) (Array.getElem_mem hi) o hf
            dsimp only
            cases hz : o.zone with
            | exile => exact absurd hz hne
            | hand _ | library _ | outside _ =>
              simp [Zone.isPublic, hz] at hp
            | battlefield | graveyard _ | stack | command | ante =>
              rfl

/-- CR 400.2: In `canSeeOrderObjects`, candidates located in any non-exile
public zone (`.battlefield`, `.graveyard _`, `.stack`, `.command`, `.ante`) are
visible to every viewer. -/
theorem canSeeOrderObjects_public_nonExile (g : Game) (viewer : Option PlayerId)
    (chooser : PlayerId) (live : Array ObjectId)
    (hpub : ∀ id ∈ live, ∀ o, g.findObject? id = some o →
      o.zone.isPublic = true ∧ o.zone ≠ .exile) :
    canSeeOrderObjects g viewer chooser live = true := by
  unfold canSeeOrderObjects
  cases viewer with
  | none => rfl
  | some vp =>
    dsimp only
    split
    · rfl
    · rw [Array.all_eq_true]
      intro i hi
      cases hf : g.findObject? (live[i]'hi) with
      | none => rfl
      | some o =>
        have ⟨hp, hne⟩ := hpub (live[i]'hi) (Array.getElem_mem hi) o hf
        dsimp only
        cases hz : o.zone with
        | exile => exact absurd hz hne
        | hand _ | library _ | outside _ =>
          simp [Zone.isPublic, hz] at hp
        | battlefield | graveyard _ | stack | command | ante =>
          rfl

end Mtg.Demo.Render

/-! =========================================================================
    SECTION 7: Concrete End-to-End Non-Vacuity Witnesses (CR 400.1–400.2)
    ========================================================================= -/

namespace Mtg.Engine
namespace Game

private def witnessCard (nm : String) : CardDef :=
  { name := nm, types := #[.creature], power := some (.fixed 2), toughness := some (.fixed 2) }

private def witnessObj (id : Nat) (nm : String) (owner : PlayerId) (zone : Zone)
    (ctrl : Option PlayerId := none) (fd : Bool := false) : GameObject :=
  { id := ⟨id⟩
    printed := witnessCard nm
    owner := owner
    controller := ctrl
    defaultController := if zone == .battlefield then ctrl else none
    zone := zone
    status := { faceDown := fd }
    timestamp := id + 1 }

private def witnessThreePlayerAllZones : Game :=
  let objs : Array GameObject := #[
    witnessObj 0 "Alice Lib" ⟨0⟩ (.library ⟨0⟩),
    witnessObj 1 "Alice Hand" ⟨0⟩ (.hand ⟨0⟩),
    witnessObj 2 "Alice GY" ⟨0⟩ (.graveyard ⟨0⟩),
    witnessObj 3 "Bob Lib" ⟨1⟩ (.library ⟨1⟩),
    witnessObj 4 "Bob Hand" ⟨1⟩ (.hand ⟨1⟩),
    witnessObj 5 "Bob GY" ⟨1⟩ (.graveyard ⟨1⟩),
    witnessObj 6 "Carol Lib" ⟨2⟩ (.library ⟨2⟩),
    witnessObj 7 "Carol Hand" ⟨2⟩ (.hand ⟨2⟩),
    witnessObj 8 "Carol GY" ⟨2⟩ (.graveyard ⟨2⟩),
    witnessObj 9 "Shared Bf 0" ⟨0⟩ .battlefield (some ⟨0⟩),
    witnessObj 10 "Shared Bf 1" ⟨1⟩ .battlefield (some ⟨1⟩),
    witnessObj 11 "Shared Stack" ⟨2⟩ .stack (some ⟨2⟩),
    witnessObj 12 "Shared Exile" ⟨0⟩ .exile,
    witnessObj 13 "Shared Command" ⟨1⟩ .command,
    witnessObj 14 "Shared Ante" ⟨2⟩ .ante,
    witnessObj 15 "Alice Sideboard" ⟨0⟩ (.outside ⟨0⟩)
  ]
  let ix : StateIndex :=
    { objSlots := #[1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16]
      objCount := 16
      battlefieldIds := #[⟨9⟩, ⟨10⟩]
      stackIds := #[⟨11⟩]
      exileIds := #[⟨12⟩]
      commandIds := #[⟨13⟩]
      anteIds := #[⟨14⟩]
      outsideIds := #[⟨15⟩] }
  { players := #[
      { id := ⟨0⟩, name := "Alice", library := #[⟨0⟩], hand := #[⟨1⟩], graveyard := #[⟨2⟩] },
      { id := ⟨1⟩, name := "Bob", library := #[⟨3⟩], hand := #[⟨4⟩], graveyard := #[⟨5⟩] },
      { id := ⟨2⟩, name := "Carol", library := #[⟨6⟩], hand := #[⟨7⟩], graveyard := #[⟨8⟩] }
    ]
    objects := objs
    stateIndex := ix
    stack := #[{ objectId := ⟨11⟩, controller := ⟨2⟩, targets := #[] }]
    nextObjectId := 16
    timestamp := 16 }

/-- Concrete CR 400.1 non-vacuity witness: a 3-player game populated across all
seven normal zones, legacy ante, and outside-the-game confirms exact zone
counts (`3 * 3 + 5 = 14` in-game zones: 9 owned, 5 shared; 8 public, 6 hidden),
distinct per-player libraries/hands/graveyards, shared multi-owner zones, and
outside-the-game exclusion. -/
theorem concrete_cr400_1_three_player_all_zones_witness :
    let g := witnessThreePlayerAllZones
    g.players.size = 3 ∧
    (Mtg.Demo.Render.allZones g).size = 14 ∧
    ((Mtg.Demo.Render.allZones g).filter Zone.isOwned).size = 9 ∧
    ((Mtg.Demo.Render.allZones g).filter (fun z => z.owner?.isNone)).size = 5 ∧
    ((Mtg.Demo.Render.allZones g).filter Zone.isPublic).size = 8 ∧
    ((Mtg.Demo.Render.allZones g).filter Zone.isHidden).size = 6 ∧
    (Zone.outside ⟨0⟩ ∉ Mtg.Demo.Render.allZones g) ∧
    (g.zoneObjects .battlefield).size = 2 ∧
    (g.zoneObjects .stack).size = 1 ∧
    (g.zoneObjects .exile).size = 1 ∧
    (g.zoneObjects .command).size = 1 ∧
    (g.zoneObjects .ante).size = 1 ∧
    (g.zoneObjects .outside).size = 1 ∧
    (Mtg.Demo.Render.zoneObjectIds g (.library ⟨0⟩)).size = 1 ∧
    (Mtg.Demo.Render.zoneObjectIds g (.library ⟨1⟩)).size = 1 ∧
    (Mtg.Demo.Render.zoneObjectIds g (.library ⟨2⟩)).size = 1 ∧
    (Mtg.Demo.Render.zoneObjectIds g (.hand ⟨0⟩) != Mtg.Demo.Render.zoneObjectIds g (.hand ⟨1⟩)) = true ∧
    (Mtg.Demo.Render.zoneObjectIds g (.graveyard ⟨0⟩) != Mtg.Demo.Render.zoneObjectIds g (.graveyard ⟨2⟩)) = true := by
  refine ⟨rfl, rfl, rfl, rfl, rfl, rfl, Mtg.Demo.Render.allZones_excludes_outside _ ⟨0⟩,
    rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

private def witnessPublicHiddenGame : Game :=
  let objs : Array GameObject := #[
    witnessObj 0 "Secret Deck Card" ⟨0⟩ (.library ⟨0⟩),
    witnessObj 1 "Secret Hand Card" ⟨0⟩ (.hand ⟨0⟩),
    witnessObj 2 "Grizzly Bears" ⟨0⟩ .battlefield (some ⟨0⟩),
    witnessObj 3 "Hidden Morph" ⟨0⟩ .battlefield (some ⟨0⟩) (fd := true),
    witnessObj 4 "Visible Exile" ⟨0⟩ .exile,
    witnessObj 5 "Hidden Exile" ⟨0⟩ .exile (fd := true),
    witnessObj 6 "Public GY Card" ⟨0⟩ (.graveyard ⟨0⟩)
  ]
  let ix : StateIndex :=
    { objSlots := #[1, 2, 3, 4, 5, 6, 7]
      objCount := 7
      battlefieldIds := #[⟨2⟩, ⟨3⟩]
      exileIds := #[⟨4⟩, ⟨5⟩] }
  { players := #[
      { id := ⟨0⟩, name := "Alice", library := #[⟨0⟩], hand := #[⟨1⟩], graveyard := #[⟨6⟩] },
      { id := ⟨1⟩, name := "Bob" }
    ]
    objects := objs
    stateIndex := ix
    nextObjectId := 7
    timestamp := 7 }

/-- Concrete CR 400.2 non-vacuity witness: a 2-player game exercising public
zone visibility (including opponent's graveyard), hidden library/hand
redaction, face-down masking on battlefield and in exile, and persistence of
hidden-zone status even after revealing every card in a player's hand via both
`PlayerEvent.revealed` (including `Game.replayEvents`) and an active
`PlayerRule.handRevealed` effect. -/
theorem concrete_cr400_2_public_hidden_facedown_reveal_witness :
    let g := witnessPublicHiddenGame
    let handIds := Mtg.Demo.Render.zoneObjectIds g (.hand ⟨0⟩)
    let revEv : GameEvent := .rules 1 (.player (.revealed ⟨0⟩ handIds)) (.gameRule .spellCast) none
    let gRev1 := Game.replayEvents #[revEv] g
    let gRev2 := gRev1.applyContinuousEffectEvent (.created ⟨1⟩ (.playerRule ⟨0⟩ .handRevealed .untilEndOfTurn))
    -- Public zones visible to both Alice (0) and Bob (1)
    Mtg.Demo.Render.canSeeZoneFaces (some ⟨1⟩) (.graveyard ⟨0⟩) = true ∧
    Mtg.Demo.Render.canSeeZoneFaces (some ⟨1⟩) .battlefield = true ∧
    Mtg.Demo.Render.canSeeZoneFaces (some ⟨1⟩) .stack = true ∧
    Mtg.Demo.Render.canSeeZoneFaces (some ⟨1⟩) .exile = true ∧
    Mtg.Demo.Render.canSeeZoneFaces (some ⟨1⟩) .command = true ∧
    Mtg.Demo.Render.canSeeZoneFaces (some ⟨1⟩) .ante = true ∧
    -- Hidden zones: Bob cannot see Alice's hand; neither player sees Alice's library
    Mtg.Demo.Render.canSeeZoneFaces (some ⟨1⟩) (.hand ⟨0⟩) = false ∧
    Mtg.Demo.Render.canSeeZoneFaces (some ⟨0⟩) (.library ⟨0⟩) = false ∧
    Mtg.Demo.Render.zoneBlock g (.library ⟨0⟩) (some ⟨0⟩) = "zone Alice's library (1)" ∧
    Mtg.Demo.Render.zoneBlock g (.hand ⟨0⟩) (some ⟨1⟩) = "zone Alice's hand (1)" ∧
    -- Face-up vs face-down on public battlefield
    (g.findObject? ⟨2⟩).map (g.name ·) = some "Grizzly Bears" ∧
    (g.findObject? ⟨3⟩).map (g.name ·) = some "" ∧
    -- Face-up vs unauthorized face-down in public exile
    (g.findObject? ⟨4⟩).map (fun o => Mtg.Demo.Render.canSeeExiledObject g o (some ⟨1⟩)) = some true ∧
    (g.findObject? ⟨5⟩).map (fun o => Mtg.Demo.Render.canSeeExiledObject g o (some ⟨0⟩)) = some false ∧
    (g.findObject? ⟨5⟩).map (fun o => Mtg.Demo.Render.canSeeExiledObject g o (some ⟨1⟩)) = some false ∧
    (g.findObject? ⟨5⟩).map (g.name ·) = some "" ∧
    Mtg.Demo.Render.zoneLine g .exile ⟨5⟩ (some ⟨1⟩) = "#5 (face-down exiled card owned by Alice)" ∧
    -- Revealing all cards in Alice's hand (via replayEvents + handRevealed effect) keeps it hidden
    handIds = #[⟨1⟩] ∧
    gRev1.objects.map (fun o => (o.id, o.owner, o.zone, o.status.faceDown)) =
      g.objects.map (fun o => (o.id, o.owner, o.zone, o.status.faceDown)) ∧
    gRev2.handRevealedThisTurn ⟨0⟩ = true ∧
    (gRev2.findObject? ⟨1⟩).map (fun o => (o.zone, o.zone.isHidden, o.zone.isPublic)) =
      some (.hand ⟨0⟩, true, false) ∧
    Mtg.Demo.Render.canSeeZoneFaces (some ⟨1⟩) (.hand ⟨0⟩) = false := by
  intro g handIds revEv gRev1 gRev2
  let o5 := witnessObj 5 "Hidden Exile" ⟨0⟩ .exile (fd := true)
  have hnoSee : ∀ vp : PlayerId, Mtg.Demo.Render.canSeeExiledObject g o5 (some vp) = false := by
    intro vp
    exact Mtg.Demo.Render.canSeeExiledObject_faceDown_unauthorized g o5 vp rfl rfl rfl rfl
      (by intro ev hev; simp [g, witnessPublicHiddenGame] at hev)
  have hf5 : g.findObject? ⟨5⟩ = some o5 := rfl
  have hnoRev : g.handRevealedThisTurn ⟨0⟩ = false := by
    unfold handRevealedThisTurn
    simp [g, witnessPublicHiddenGame]
  have hlibBlk : Mtg.Demo.Render.zoneBlock g (.library ⟨0⟩) (some ⟨0⟩) = "zone Alice's library (1)" := by
    rw [Mtg.Demo.Render.zoneBlock_library_noLook g ⟨0⟩ (some ⟨0⟩) rfl]
    have hlbl : Mtg.Demo.Render.zoneLabel g (.library ⟨0⟩) = "Alice's library" := rfl
    have hsz : (Mtg.Demo.Render.zoneObjectIds g (.library ⟨0⟩)).size = 1 := rfl
    rw [hlbl, hsz]; decide
  have hnoCardRev : ((Mtg.Demo.Render.zoneObjectIds g (.hand ⟨0⟩)).filter (g.isIndividuallyRevealedInHand ·)).isEmpty = true := by
    have h1 : Mtg.Demo.Render.zoneObjectIds g (.hand ⟨0⟩) = #[⟨1⟩] := rfl
    have h2 : g.isIndividuallyRevealedInHand ⟨1⟩ = false := by
      unfold isIndividuallyRevealedInHand
      have hact : g.activeEffects = #[] := rfl
      rw [hact]
      cases g.findObject? ⟨1⟩ <;> simp
    rw [h1]
    simp [h2]
  have hhandBlk : Mtg.Demo.Render.zoneBlock g (.hand ⟨0⟩) (some ⟨1⟩) = "zone Alice's hand (1)" := by
    rw [Mtg.Demo.Render.zoneBlock_hand_hidden g ⟨0⟩ ⟨1⟩ (by decide) hnoRev hnoCardRev]
    have hlbl : Mtg.Demo.Render.zoneLabel g (.hand ⟨0⟩) = "Alice's hand" := rfl
    have hsz : (Mtg.Demo.Render.zoneObjectIds g (.hand ⟨0⟩)).size = 1 := rfl
    rw [hlbl, hsz]; decide
  have hexLine : Mtg.Demo.Render.zoneLine g .exile ⟨5⟩ (some ⟨1⟩) = "#5 (face-down exiled card owned by Alice)" := by
    have h1 := Mtg.Demo.Render.zoneLine_exile_faceDown_redacted g o5 ⟨1⟩ hf5 (hnoSee ⟨1⟩)
    change Mtg.Demo.Render.zoneLine g .exile o5.id (some ⟨1⟩) = _
    rw [h1]
    have hpn : g.playerName o5.owner = "Alice" := rfl
    have hid : o5.id = ⟨5⟩ := rfl
    rw [hpn, hid]; decide
  refine ⟨rfl, rfl, rfl, rfl, rfl, rfl,
    rfl, rfl,
    hlibBlk,
    hhandBlk,
    by
      let o2 := witnessObj 2 "Grizzly Bears" ⟨0⟩ .battlefield (some ⟨0⟩)
      have hf2 : g.findObject? ⟨2⟩ = some o2 := rfl
      have hbf2 : g.battlefield = #[o2, witnessObj 3 "Hidden Morph" ⟨0⟩ .battlefield (some ⟨0⟩) (fd := true)] := rfl
      rw [hf2]; dsimp only [Option.map]
      rw [Game.name_eq_baseCard_name_noL3 g o2 rfl rfl (by
        intro att hatt _
        rw [hbf2] at hatt
        simp only [List.mem_toArray, List.mem_cons, List.not_mem_nil, or_false] at hatt
        rcases hatt with rfl | rfl <;> decide)]
      rfl,
    rfl,
    rfl,
    by rw [hf5]; simp [hnoSee ⟨0⟩],
    by rw [hf5]; simp [hnoSee ⟨1⟩],
    rfl,
    hexLine,
    rfl, rfl,
    (applyContinuousEffectEvent_handRevealed_sets_flag _ ⟨1⟩ ⟨0⟩).1,
    rfl, rfl⟩

end Game

end Mtg.Engine
