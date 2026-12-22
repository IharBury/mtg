import Mtg.Engine.Game.Costs
import Mtg.Engine.Proofs.LayersEvalExprCore
import Mtg.Engine.Proofs.LayersLayer6Clean
import Mtg.Engine.Proofs.ManaCost
import Mtg.Engine.Proofs.RulesUndauntedLayer6

/-!
# CR 702.125 Undaunted Cost-Reduction, Opponent-Count & Stack-Scope Proofs (`Mtg.Engine.Proofs.RulesUndaunted`)

Re-exports `Mtg.Engine.Proofs.RulesUndauntedLayer6` (CR 702.125a AST/parsing/tag-matching/
expansion/Layer-3 invariance, CR 702.125c cumulative keyword multiplicity, CR 122.1b absence of
undaunted counters, and CR 613.1f Layer-6 / LKI / snapshot consistency) and proves the full
CR 702.125a–c runtime spell-cost-reduction semantics (`Game/Costs.lean`,
`Game/Layers/EvalExprCore.lean`, `Game/State/Core.lean`, `Game/Timing.lean`, `Mana.lean`):

- **CR 702.125b / CR 102.2–102.3 / CR 104.5 / CR 806.1 / CR 810.1 (Living opponent counting &
  departed-player exclusion)**:
  - Exact membership characterization of `Game.livingPlayers` and `Game.livingOpponents`.
  - Players who have lost (`pl.lost = true`, CR 104.5 / 702.125b) or left the game
    (`pl.leftTheGame = true`, CR 702.125b) are never counted in `Game.livingOpponents`; the
    caster themselves (CR 102.2) and any teammate (`areTeammates = true`, CR 102.3) are never
    counted.
  - Exact opponent counts for 2-player (`1`, CR 102.2), 4-player free-for-all (`3`, CR 806.1;
    dropping to `2` when an opponent loses or leaves, CR 702.125b / 104.5 / 806.1), and
    4-player Two-Headed Giant (`2`, CR 102.3 / 810.1), plus general departure theorems showing
    that marking any living opponent as lost or departed decreases
    `(g.livingOpponents caster).size` by `1`.
  - Exact evaluation of `EvalExpr.evalValue g env (.playerMetric .opponentsCount .you)` to
    `Int.ofNat (g.livingOpponents env.controller).size` when `g.stillInGame env.controller = true`.
- **CR 702.125a & CR 702.125c (`foldSelfSpellCostMods`, `KeywordAbility.expandAll`, and
  `Game.evalSpellCostMods`)**:
  - Exact additivity of `foldSelfSpellCostMods` across static-ability arrays and expanded
    keyword arrays.
  - Each `KeywordAbility.undauntedCostMod` (and each `Keyword.undaunted` instance in
    `faceKws`) adds `(g.livingOpponents caster).size` to the spell's generic cost reduction
    while leaving cost increases and colored mana reductions untouched.
  - General lower bound: for any spell and board state with a living caster,
    `(g.evalSpellCostMods ...).reduction ≥ undauntedCount faceKws * (g.livingOpponents caster).size`,
    summing printed/Layer-6 instances on `spellObj` with static (`staticSpellKeywordGrants`)
    and next-spell (`matchingNextSpellKeywords`) grants cumulatively (CR 702.125c).
  - Exact CR 702.125a explicit static-wording equivalence: replacing `Keyword.undaunted` on a
    spell with its explicit static ability `KeywordAbility.undauntedCostMod`
    (`"This spell costs {1} less to cast for each opponent you have."`) produces the exact
    same `foldSelfSpellCostMods` result (and identical `evalSpellCostMods` and `playManaCost`
    when no external predicate distinguishes the keyword from the static ability).
  - Stack-only / peer-battlefield independence, CR 708.2 / 708.4 face-down cost masking, and
    face-up exile casting: `undauntedCostMod` (`.thisSpell`) on a battlefield permanent or
    command-zone object has zero effect on other spells' costs in `evalSpellCostMods`'s peer
    loop; casting a card face down (`face.name = ""`) sets `isFaceDownMasked = true` and yields
    empty `currentKeywords`/`staticAbilities` and `reduction = 0` on a clean board
    (CR 708.2 / 708.4); casting a face-down exiled card face up (`card.zone = .exile`,
    `face.name ≠ ""`) sets `isFaceDownMasked = false`, evaluates printed `undauntedCount` in
    `currentKeywords` (CR 613.1a,c,f), and contributes at least
    `undauntedCount face.keywords * (g.livingOpponents caster).size` generic reduction on a
    clean board (CR 702.125a–c).
- **CR 601.2f / CR 118.7a / CR 118.9d / CR 107.3 / CR 107.4b,d / CR 118.5 / CR 202.1b,3–4
  (`ManaCost`, `Game.applyCastCostReductions`, `Game.playManaCost`, and mana value invariance)**:
  - `ManaCost.reduceGeneric` reduces only numeric `.generic` mana (`genericCount_reduceGeneric`),
    preserves every modeled non-numeric-`.generic` `ManaSymbol` in exact order—colored,
    colorless `{C}`, hybrid, twobrid, Phyrexian, and unsubstituted `.x`
    (`symbols_filter_notNumericGeneric_reduceGeneric`, `coloredCount_reduceGeneric`; note that
    CR 107.4b classifies `{X}` as generic mana, the cast path substitutes `card.chosenX` before
    reducing so chosen `{X}` is reduced per `substituteX_x_reduceGeneric`, and snow `{S}` per
    CR 107.4h is outside `ManaSymbol`)—composes additively (`reduceGeneric_add`), and leaves a
    zero reduction unchanged (`reduceGeneric_zero`).
  - `ManaCost.afterReduction` maps a non-empty purely generic cost reduced to zero into
    payable `ManaCost.zero` (`{0}`, CR 107.4d / 118.5 / 202.1b).
  - Exact `applyCastCostReductions` and `playManaCost` characterizations showing cost
    increases (additional costs, taxes, commander tax) and `{X}` substitution apply before
    Undaunted's generic reduction (CR 601.2f), and alternative costs still receive Undaunted's
    generic reduction (CR 118.9d).
  - `CardDef.manaValue` and `Game.actualCastManaValue` are independent of `Keyword.undaunted`
    (CR 202.3 / 202.4 / 118.7).
-/

namespace Mtg.Engine

/-! ### Private `PlayerId` & List Helpers -/

private theorem playerId_beq_iff_und (a b : PlayerId) :
    (a == b) = true ↔ a = b := by
  cases a; cases b
  rename_i i j
  change (i == j) = true ↔ PlayerId.mk i = PlayerId.mk j
  rw [beq_iff_eq]
  exact ⟨fun h => congrArg PlayerId.mk h, fun h => PlayerId.mk.inj h⟩

private theorem playerId_bne_iff_und (a b : PlayerId) :
    (a != b) = true ↔ a ≠ b := by
  simp only [bne, Bool.not_eq_true', Bool.eq_false_iff]
  exact not_congr (playerId_beq_iff_und a b)

private theorem list_filter_size_set_false {α : Type} (p : α → Bool) (xs : List α)
    (i : Nat) (hi : i < xs.length) (v : α)
    (hbefore : p (xs[i]'hi) = true) (hafter : p v = false) :
    ((xs.set i v).filter p).length + 1 = (xs.filter p).length := by
  induction xs generalizing i with
  | nil => simp at hi
  | cons x rest ih =>
    cases i with
    | zero =>
      simp only [List.set_cons_zero, List.getElem_cons_zero] at hbefore ⊢
      simp [hbefore, hafter]
    | succ i' =>
      have hi' : i' < rest.length := by simp at hi; omega
      simp only [List.set_cons_succ, List.getElem_cons_succ] at hbefore ⊢
      simp only [List.filter_cons]
      have hsub := ih i' hi' hbefore
      cases p x <;> simp [hsub] <;> omega

private theorem list_countSimple_undaunted_foldl_r (xs : List KeywordAbility) (init : Nat) :
    xs.foldl (fun n k =>
      if (k == KeywordAbility.simple (.mechanic .undaunted)) = true then n + 1 else n) init =
      init + xs.foldl (fun n k =>
        if (k == KeywordAbility.simple (.mechanic .undaunted)) = true then n + 1 else n) 0 := by
  induction xs generalizing init with
  | nil => simp
  | cons k rest ih =>
    simp only [List.foldl_cons]
    by_cases hk : (k == KeywordAbility.simple (.mechanic .undaunted)) = true
    · simp only [hk, ↓reduceIte]
      rw [ih (init + 1), ih 1]
      omega
    · simp only [hk, Bool.false_eq_true, ↓reduceIte]
      exact ih init

private theorem undauntedCount_append_r (a b : Array KeywordAbility) :
    KeywordAbility.undauntedCount (a ++ b) =
      KeywordAbility.undauntedCount a + KeywordAbility.undauntedCount b := by
  unfold KeywordAbility.undauntedCount KeywordAbility.countSimple
  rw [← Array.foldl_toList, ← Array.foldl_toList, ← Array.foldl_toList,
    Array.toList_append, List.foldl_append]
  exact list_countSimple_undaunted_foldl_r b.toList _

/-! ### 5. CR 702.125b / CR 102.2–102.3 / CR 104.5 / CR 806.1 / CR 810.1 — Living Opponents & Departed-Player Exclusion -/

namespace Game

/-- Exact membership characterization of `Game.livingPlayers`: a player is living iff they
appear in `g.players` and have neither lost (`pl.lost = false`) nor left the game
(`pl.leftTheGame = false`). -/
theorem mem_livingPlayers_iff (g : Game) (pl : Player) :
    pl ∈ g.livingPlayers ↔ pl ∈ g.players ∧ pl.lost = false ∧ pl.leftTheGame = false := by
  unfold livingPlayers
  rw [Array.mem_filter]
  simp only [Bool.and_eq_true, Bool.not_eq_true']

/-- CR 702.125b / CR 102.2–102.3 / CR 104.5: Exact membership characterization of
`Game.livingOpponents g p`: a player `pl` is counted as an opponent of `p` iff `pl ∈ g.players`,
`pl` has neither lost nor left the game, `pl.id ≠ p`, and `pl` is not a teammate of `p`. -/
theorem mem_livingOpponents_iff (g : Game) (p : PlayerId) (pl : Player) :
    pl ∈ g.livingOpponents p ↔
      pl ∈ g.players ∧ pl.lost = false ∧ pl.leftTheGame = false ∧
        pl.id ≠ p ∧ g.areTeammates p pl.id = false := by
  unfold livingOpponents
  rw [Array.mem_filter, mem_livingPlayers_iff]
  simp only [Bool.and_eq_true, playerId_bne_iff_und, Bool.not_eq_true']
  exact ⟨fun ⟨⟨h1, h2, h3⟩, h4, h5⟩ => ⟨h1, h2, h3, h4, h5⟩,
    fun ⟨h1, h2, h3, h4, h5⟩ => ⟨⟨h1, h2, h3⟩, h4, h5⟩⟩

/-- CR 702.125b / CR 104.5: A player who has lost the game (`pl.lost = true`, and therefore leaves
the game per CR 104.5) is never counted in `Game.livingOpponents`, even before `leftTheGame` is
set. -/
theorem not_mem_livingOpponents_of_lost (g : Game) (p : PlayerId) (pl : Player)
    (hlost : pl.lost = true) :
    pl ∉ g.livingOpponents p := by
  intro hmem
  have h := (mem_livingOpponents_iff g p pl).mp hmem
  rw [hlost] at h
  exact Bool.noConfusion h.2.1

/-- CR 702.125b: A player who has left the game (`pl.leftTheGame = true`) is never counted in
`Game.livingOpponents`. -/
theorem not_mem_livingOpponents_of_leftTheGame (g : Game) (p : PlayerId) (pl : Player)
    (hleft : pl.leftTheGame = true) :
    pl ∉ g.livingOpponents p := by
  intro hmem
  have h := (mem_livingOpponents_iff g p pl).mp hmem
  rw [hleft] at h
  exact Bool.noConfusion h.2.2.1

/-- CR 102.2: A player is never counted as their own opponent in `Game.livingOpponents`. -/
theorem not_mem_livingOpponents_self (g : Game) (p : PlayerId) (pl : Player)
    (hself : pl.id = p) :
    pl ∉ g.livingOpponents p := by
  intro hmem
  exact ((mem_livingOpponents_iff g p pl).mp hmem).2.2.2.1 hself

/-- CR 102.3: A teammate (`g.areTeammates p pl.id = true`) is never counted as an opponent in
`Game.livingOpponents`. -/
theorem not_mem_livingOpponents_of_teammate (g : Game) (p : PlayerId) (pl : Player)
    (htm : g.areTeammates p pl.id = true) :
    pl ∉ g.livingOpponents p := by
  intro hmem
  have h := (mem_livingOpponents_iff g p pl).mp hmem
  rw [htm] at h
  exact Bool.noConfusion h.2.2.2.2

/-- CR 702.125b / CR 104.5: Marking a previously living opponent `g.players[i]` as having lost
or left the game (while preserving `areTeammates caster`) strictly decreases
`(g.livingOpponents caster).size` by `1`. -/
theorem livingOpponents_size_drop_of_departed (g : Game) (caster : PlayerId)
    (i : Nat) (hi : i < g.players.size) (pl' : Player)
    (hlost0 : (g.players[i]'hi).lost = false)
    (hleft0 : (g.players[i]'hi).leftTheGame = false)
    (hne0 : (g.players[i]'hi).id ≠ caster)
    (hntm0 : g.areTeammates caster (g.players[i]'hi).id = false)
    (htmEq : ∀ b, ({ g with players := g.players.set i pl' hi }).areTeammates caster b =
      g.areTeammates caster b)
    (hdep : pl'.lost = true ∨ pl'.leftTheGame = true) :
    (({ g with players := g.players.set i pl' hi }).livingOpponents caster).size + 1 =
      (g.livingOpponents caster).size := by
  let g' : Game := { g with players := g.players.set i pl' hi }
  let pred : Player → Bool := fun pl =>
    (!pl.lost && !pl.leftTheGame) && (pl.id != caster && !g.areTeammates caster pl.id)
  have hpred_eq : ∀ (xs : Array Player),
      ((xs.filter (fun pl => !pl.lost && !pl.leftTheGame)).filter
        (fun pl => pl.id != caster && !g.areTeammates caster pl.id)).size =
      (xs.toList.filter pred).length := by
    intro xs
    rw [← Array.length_toList, Array.toList_filter, Array.toList_filter, List.filter_filter]
    congr 1
    apply List.filter_congr
    intro x _
    simp [pred, Bool.and_comm]
  have h1 : (g'.livingOpponents caster).size = (g'.players.toList.filter pred).length := by
    unfold livingOpponents livingPlayers
    have hfun : (fun pl : Player => pl.id != caster && !g'.areTeammates caster pl.id) =
        (fun pl : Player => pl.id != caster && !g.areTeammates caster pl.id) := by
      funext pl; rw [htmEq pl.id]
    rw [hfun]
    exact hpred_eq g'.players
  have h2 : (g.livingOpponents caster).size = (g.players.toList.filter pred).length := by
    unfold livingOpponents livingPlayers
    exact hpred_eq g.players
  rw [h1, h2]
  have hlist : g'.players.toList = g.players.toList.set i pl' := by
    simp [g', Array.toList_set]
  rw [hlist]
  have hiList : i < g.players.toList.length := by simpa using hi
  have hbefore : pred (g.players.toList[i]'hiList) = true := by
    have hget : g.players.toList[i]'hiList = g.players[i]'hi := by simp
    rw [hget]
    simp only [pred, hlost0, hleft0, hntm0, Bool.not_false, Bool.and_true, Bool.true_and,
      playerId_bne_iff_und]
    exact hne0
  have hafter : pred pl' = false := by
    rcases hdep with hl | hl <;> simp [pred, hl]
  exact list_filter_size_set_false pred g.players.toList i hiList pl' hbefore hafter

private theorem areTeammates_false_of_noTeammates (g : Game)
    (hnoTm : ∀ pl ∈ g.players, pl.teammate = none) (a b : PlayerId) :
    g.areTeammates a b = false := by
  have hany : g.players.any (·.teammate.isSome) = false := by
    apply Bool.eq_false_iff.mpr
    intro h
    rw [← Array.any_toList, List.any_eq_true] at h
    rcases h with ⟨pl, hmem, hsome⟩
    have hnone := hnoTm pl (Array.mem_toList_iff.mp hmem)
    simp [hnone] at hsome
  unfold areTeammates
  simp [hany]

/-- CR 702.125b / CR 104.5: In any non-team game (`∀ pl ∈ g.players, pl.teammate = none`),
marking a previously living opponent `g.players[i]` as having lost or left the game
unconditionally decreases `(g.livingOpponents caster).size` by `1`. -/
theorem livingOpponents_size_drop_of_departed_ffa (g : Game) (caster : PlayerId)
    (i : Nat) (hi : i < g.players.size) (pl' : Player)
    (hnoTm : ∀ pl ∈ g.players, pl.teammate = none)
    (hnoTm' : pl'.teammate = none)
    (hlost0 : (g.players[i]'hi).lost = false)
    (hleft0 : (g.players[i]'hi).leftTheGame = false)
    (hne0 : (g.players[i]'hi).id ≠ caster)
    (hdep : pl'.lost = true ∨ pl'.leftTheGame = true) :
    (({ g with players := g.players.set i pl' hi }).livingOpponents caster).size + 1 =
      (g.livingOpponents caster).size := by
  have hnoTmSet : ∀ pl ∈ g.players.set i pl' hi, pl.teammate = none := by
    intro pl hmem
    rcases Array.mem_iff_getElem.mp hmem with ⟨k, hk, rfl⟩
    simp only [Array.getElem_set]
    split
    · exact hnoTm'
    · exact hnoTm (g.players[k]'(by simpa using hk)) (Array.getElem_mem _)
  exact livingOpponents_size_drop_of_departed g caster i hi pl' hlost0 hleft0 hne0
    (areTeammates_false_of_noTeammates g hnoTm caster _)
    (fun b => by
      rw [areTeammates_false_of_noTeammates { g with players := g.players.set i pl' hi } hnoTmSet,
        areTeammates_false_of_noTeammates g hnoTm])
    hdep

private theorem livingOpponents_noTeammates (g : Game) (p : PlayerId)
    (hnoTm : ∀ pl ∈ g.players, pl.teammate = none) :
    g.livingOpponents p =
      (g.players.filter (fun pl => !pl.lost && !pl.leftTheGame)).filter (fun pl => pl.id != p) := by
  unfold livingOpponents livingPlayers
  have hfun : (fun pl : Player => pl.id != p && !g.areTeammates p pl.id) =
      (fun pl : Player => pl.id != p) := by
    funext pl
    rw [areTeammates_false_of_noTeammates g hnoTm p pl.id]
    simp
  rw [hfun]

/-- CR 102.2: In a standard two-player game with both players living and no teammates,
player `p0` has exactly `1` living opponent (`(g.livingOpponents p0.id).size = 1`). -/
theorem livingOpponents_size_two_player (g : Game) (p0 p1 : Player)
    (hpl : g.players = #[p0, p1])
    (hne : p1.id ≠ p0.id)
    (hl0 : p0.lost = false) (hg0 : p0.leftTheGame = false) (ht0 : p0.teammate = none)
    (hl1 : p1.lost = false) (hg1 : p1.leftTheGame = false) (ht1 : p1.teammate = none) :
    (g.livingOpponents p0.id).size = 1 := by
  have hnoTm : ∀ pl ∈ g.players, pl.teammate = none := by
    intro pl hmem; rw [hpl] at hmem
    have hmemL : pl ∈ [p0, p1] := Array.mem_toList_iff.mpr hmem
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hmemL
    rcases hmemL with rfl | rfl <;> assumption
  rw [livingOpponents_noTeammates g p0.id hnoTm, hpl]
  have hself : (p0.id != p0.id) = false :=
    Bool.eq_false_iff.mpr (fun h => ((playerId_bne_iff_und _ _).mp h) rfl)
  have hother : (p1.id != p0.id) = true := (playerId_bne_iff_und p1.id p0.id).mpr hne
  simp [hl0, hg0, hl1, hg1, hself, hother]

/-- CR 806.1: In a 4-player free-for-all game (players compete as individuals, no teammates)
with all four players living, player `p0` has exactly `3` living opponents. -/
theorem livingOpponents_size_four_player_ffa (g : Game) (p0 p1 p2 p3 : Player)
    (hpl : g.players = #[p0, p1, p2, p3])
    (hne1 : p1.id ≠ p0.id) (hne2 : p2.id ≠ p0.id) (hne3 : p3.id ≠ p0.id)
    (hl0 : p0.lost = false) (hg0 : p0.leftTheGame = false) (ht0 : p0.teammate = none)
    (hl1 : p1.lost = false) (hg1 : p1.leftTheGame = false) (ht1 : p1.teammate = none)
    (hl2 : p2.lost = false) (hg2 : p2.leftTheGame = false) (ht2 : p2.teammate = none)
    (hl3 : p3.lost = false) (hg3 : p3.leftTheGame = false) (ht3 : p3.teammate = none) :
    (g.livingOpponents p0.id).size = 3 := by
  have hnoTm : ∀ pl ∈ g.players, pl.teammate = none := by
    intro pl hmem; rw [hpl] at hmem
    have hmemL : pl ∈ [p0, p1, p2, p3] := Array.mem_toList_iff.mpr hmem
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hmemL
    rcases hmemL with rfl | rfl | rfl | rfl <;> assumption
  rw [livingOpponents_noTeammates g p0.id hnoTm, hpl]
  have hself : (p0.id != p0.id) = false :=
    Bool.eq_false_iff.mpr (fun h => ((playerId_bne_iff_und _ _).mp h) rfl)
  have h1 : (p1.id != p0.id) = true := (playerId_bne_iff_und p1.id p0.id).mpr hne1
  have h2 : (p2.id != p0.id) = true := (playerId_bne_iff_und p2.id p0.id).mpr hne2
  have h3 : (p3.id != p0.id) = true := (playerId_bne_iff_und p3.id p0.id).mpr hne3
  simp [hl0, hg0, hl1, hg1, hl2, hg2, hl3, hg3, hself, h1, h2, h3]

/-- CR 702.125b / CR 104.5 / CR 806.1: In a 4-player free-for-all game where one opponent (`p3`)
has lost or left the game, player `p0` has exactly `2` living opponents (the departed player is
not counted). -/
theorem livingOpponents_size_four_player_ffa_one_left (g : Game) (p0 p1 p2 p3 : Player)
    (hpl : g.players = #[p0, p1, p2, p3])
    (hne1 : p1.id ≠ p0.id) (hne2 : p2.id ≠ p0.id)
    (hl0 : p0.lost = false) (hg0 : p0.leftTheGame = false) (ht0 : p0.teammate = none)
    (hl1 : p1.lost = false) (hg1 : p1.leftTheGame = false) (ht1 : p1.teammate = none)
    (hl2 : p2.lost = false) (hg2 : p2.leftTheGame = false) (ht2 : p2.teammate = none)
    (hdep3 : p3.lost = true ∨ p3.leftTheGame = true) (ht3 : p3.teammate = none) :
    (g.livingOpponents p0.id).size = 2 := by
  have hnoTm : ∀ pl ∈ g.players, pl.teammate = none := by
    intro pl hmem; rw [hpl] at hmem
    have hmemL : pl ∈ [p0, p1, p2, p3] := Array.mem_toList_iff.mpr hmem
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hmemL
    rcases hmemL with rfl | rfl | rfl | rfl <;> assumption
  rw [livingOpponents_noTeammates g p0.id hnoTm, hpl]
  have hself : (p0.id != p0.id) = false :=
    Bool.eq_false_iff.mpr (fun h => ((playerId_bne_iff_und _ _).mp h) rfl)
  have h1 : (p1.id != p0.id) = true := (playerId_bne_iff_und p1.id p0.id).mpr hne1
  have h2 : (p2.id != p0.id) = true := (playerId_bne_iff_und p2.id p0.id).mpr hne2
  rcases hdep3 with hl3 | hg3
  · simp [hl0, hg0, hl1, hg1, hl2, hg2, hself, h1, h2, hl3]
  · simp [hl0, hg0, hl1, hg1, hl2, hg2, hself, h1, h2, hg3]

/-- CR 102.3 / CR 810.1: In a 4-player Two-Headed Giant game where `⟨0⟩` and `⟨1⟩` are teammates
and `⟨2⟩`, `⟨3⟩` are not teammates of `⟨0⟩`, all four players living gives `⟨0⟩` exactly `2`
living opponents (excluding both `⟨0⟩` and teammate `⟨1⟩`). -/
theorem livingOpponents_size_two_headed_giant (g : Game) (p0 p1 p2 p3 : Player)
    (hpl : g.players = #[p0, p1, p2, p3])
    (hid0 : p0.id = ⟨0⟩) (hid1 : p1.id = ⟨1⟩) (hid2 : p2.id = ⟨2⟩) (hid3 : p3.id = ⟨3⟩)
    (htm1 : g.areTeammates ⟨0⟩ ⟨1⟩ = true)
    (htm2 : g.areTeammates ⟨0⟩ ⟨2⟩ = false)
    (htm3 : g.areTeammates ⟨0⟩ ⟨3⟩ = false)
    (hl0 : p0.lost = false) (hg0 : p0.leftTheGame = false)
    (hl1 : p1.lost = false) (hg1 : p1.leftTheGame = false)
    (hl2 : p2.lost = false) (hg2 : p2.leftTheGame = false)
    (hl3 : p3.lost = false) (hg3 : p3.leftTheGame = false) :
    (g.livingOpponents ⟨0⟩).size = 2 := by
  unfold livingOpponents livingPlayers
  have hne0 : ((⟨0⟩ : PlayerId) != ⟨0⟩) = false := rfl
  have hne1 : ((⟨1⟩ : PlayerId) != ⟨0⟩) = true := rfl
  have hne2 : ((⟨2⟩ : PlayerId) != ⟨0⟩) = true := rfl
  have hne3 : ((⟨3⟩ : PlayerId) != ⟨0⟩) = true := rfl
  simp [hpl, hid0, hid1, hid2, hid3, hl0, hg0, hl1, hg1, hl2, hg2, hl3, hg3,
    htm1, htm2, htm3, hne0, hne1, hne2, hne3]

end Game

namespace EvalExpr

/-- CR 702.125a–b / CR 102.2–102.3: Evaluating `ValueExpr.playerMetric .opponentsCount .you`
without a look-back state override returns `Int.ofNat (g.livingOpponents env.controller).size`
when `env.controller` is still in the game, and `0` otherwise. -/
theorem evalValue_playerMetric_opponentsCount_you (g : Game) (env : EvalEnv)
    (hlb : env.lookBackState? = none) :
    EvalExpr.evalValue g env (.playerMetric .opponentsCount .you) =
      if g.stillInGame env.controller then Int.ofNat (g.livingOpponents env.controller).size
      else 0 :=
  evalValueWith_playerMetric_opponentsCount_you fullOps g env hlb

/-- CR 702.125a–b: For a living caster (`g.stillInGame env.controller = true`) with no look-back
state override, `(EvalExpr.evalValue g env (.playerMetric .opponentsCount .you)).toNat` equals
`(g.livingOpponents env.controller).size`. -/
theorem evalValue_playerMetric_opponentsCount_you_toNat (g : Game) (env : EvalEnv)
    (hlb : env.lookBackState? = none) (hlive : g.stillInGame env.controller = true) :
    (EvalExpr.evalValue g env (.playerMetric .opponentsCount .you)).toNat =
      (g.livingOpponents env.controller).size := by
  rw [evalValue_playerMetric_opponentsCount_you g env hlb, hlive]
  rfl

end EvalExpr

/-! ### 6. CR 702.125a & CR 702.125c — Self-Spell Cost Reduction Accumulation & Expansion Algebra -/

namespace Game

private def selfCostModStep (g : Game) (selfEnv : EvalEnv)
    (acc : Nat × Nat × Array ManaCost × Array ManaCost) (ab : StaticAbility) :
    Nat × Nat × Array ManaCost × Array ManaCost :=
  let (inc, red, mreds, cmreds) := acc
  match ab with
  | .costModifier cond? .thisSpell mod =>
    if !cond?.any Condition.mentionsTarget && cond?.all (EvalExpr.evalCondition g selfEnv) then
      match mod with
      | .increaseGeneric amt =>
        if !amt.mentionsTarget then (inc + (EvalExpr.evalValue g selfEnv amt).toNat, red, mreds, cmreds)
        else (inc, red, mreds, cmreds)
      | .reduceGeneric amt | .reduceGenericMin amt _ =>
        if !amt.mentionsTarget then (inc, red + (EvalExpr.evalValue g selfEnv amt).toNat, mreds, cmreds)
        else (inc, red, mreds, cmreds)
      | .reduceMana mc false => (inc, red, mreds.push mc, cmreds)
      | .reduceMana mc true => (inc, red, mreds, cmreds.push mc)
      | .reduceColorOrGeneric col amt =>
        if !amt.mentionsTarget then
          let n := (EvalExpr.evalValue g selfEnv amt).toNat
          if n > 0 then (inc, red, mreds.push { symbols := Array.replicate n (.colored col) }, cmreds)
          else (inc, red, mreds, cmreds)
        else (inc, red, mreds, cmreds)
      | .alternativeFree | .alternativeCost _ _ | .increaseManaPerExtraTarget _ | .increaseLife _ => (inc, red, mreds, cmreds)
    else (inc, red, mreds, cmreds)
  | _ => (inc, red, mreds, cmreds)

private theorem selfCostModStep_shift (g : Game) (selfEnv : EvalEnv)
    (i0 r0 : Nat) (m0 cm0 : Array ManaCost)
    (acc : Nat × Nat × Array ManaCost × Array ManaCost) (ab : StaticAbility) :
    selfCostModStep g selfEnv (i0 + acc.1, r0 + acc.2.1, m0 ++ acc.2.2.1, cm0 ++ acc.2.2.2) ab =
      let res := selfCostModStep g selfEnv acc ab
      (i0 + res.1, r0 + res.2.1, m0 ++ res.2.2.1, cm0 ++ res.2.2.2) := by
  rcases acc with ⟨inc, red, mreds, cmreds⟩
  unfold selfCostModStep
  cases ab with
  | costModifier cond? scope mod =>
    cases scope with
    | thisSpell =>
      dsimp only
      split
      · cases mod with
        | increaseGeneric amt =>
          dsimp only; split <;> simp [Nat.add_assoc]
        | reduceGeneric amt =>
          dsimp only; split <;> simp [Nat.add_assoc]
        | reduceGenericMin amt _ =>
          dsimp only; split <;> simp [Nat.add_assoc]
        | reduceMana mc colOnly =>
          cases colOnly <;> simp [Array.push_append]
        | reduceColorOrGeneric col amt =>
          dsimp only; split
          · split <;> simp [Array.push_append]
          · rfl
        | alternativeFree => rfl
        | alternativeCost _ _ => rfl
        | increaseManaPerExtraTarget _ => rfl
        | increaseLife _ => rfl
      · rfl
    | spells _ _ _ _ _ _ _ _ _ => rfl
    | abilities _ _ _ _ _ _ => rfl
    | unlockDoors _ => rfl
    | plotFromHand _ => rfl
    | thisDisguise => rfl
  | characteristicDefining _ => rfl
  | continuous _ _ _ => rfl
  | ruleModifying _ _ => rfl
  | replacement _ _ => rfl
  | enchantRestriction _ => rfl
  | playtest _ => rfl

private theorem list_foldl_selfCostModStep_shift (g : Game) (selfEnv : EvalEnv)
    (xs : List StaticAbility) (i0 r0 : Nat) (m0 cm0 : Array ManaCost)
    (acc : Nat × Nat × Array ManaCost × Array ManaCost) :
    xs.foldl (selfCostModStep g selfEnv) (i0 + acc.1, r0 + acc.2.1, m0 ++ acc.2.2.1, cm0 ++ acc.2.2.2) =
      let res := xs.foldl (selfCostModStep g selfEnv) acc
      (i0 + res.1, r0 + res.2.1, m0 ++ res.2.2.1, cm0 ++ res.2.2.2) := by
  induction xs generalizing acc with
  | nil => rfl
  | cons ab rest ih =>
    simp only [List.foldl_cons]
    rw [selfCostModStep_shift g selfEnv i0 r0 m0 cm0 acc ab]
    exact ih (selfCostModStep g selfEnv acc ab)

/-- `foldSelfSpellCostMods` is strictly additive across concatenated static-ability arrays. -/
theorem foldSelfSpellCostMods_append (g : Game) (selfEnv : EvalEnv)
    (a b : Array StaticAbility) :
    foldSelfSpellCostMods g selfEnv (a ++ b) =
      let ra := foldSelfSpellCostMods g selfEnv a
      let rb := foldSelfSpellCostMods g selfEnv b
      (ra.1 + rb.1, ra.2.1 + rb.2.1, ra.2.2.1 ++ rb.2.2.1, ra.2.2.2 ++ rb.2.2.2) := by
  have hdef : ∀ xs, foldSelfSpellCostMods g selfEnv xs =
      xs.toList.foldl (selfCostModStep g selfEnv) (0, 0, #[], #[]) := by
    intro xs
    unfold foldSelfSpellCostMods
    rw [← Array.foldl_toList]
    rfl
  rw [hdef (a ++ b), hdef a, hdef b, Array.toList_append, List.foldl_append]
  have hstep := list_foldl_selfCostModStep_shift g selfEnv b.toList
    (a.toList.foldl (selfCostModStep g selfEnv) (0, 0, #[], #[])).1
    (a.toList.foldl (selfCostModStep g selfEnv) (0, 0, #[], #[])).2.1
    (a.toList.foldl (selfCostModStep g selfEnv) (0, 0, #[], #[])).2.2.1
    (a.toList.foldl (selfCostModStep g selfEnv) (0, 0, #[], #[])).2.2.2
    (0, 0, #[], #[])
  simpa using hstep

private theorem opponentsCount_mentionsTarget_false :
    (ValueExpr.playerMetric .opponentsCount .you).mentionsTarget = false :=
  ValueExpr.mentionsTarget_playerMetric_you .opponentsCount

/-- CR 702.125a–b: Evaluating the single Undaunted static ability `KeywordAbility.undauntedCostMod`
adds `0` cost increase, `(g.livingOpponents selfEnv.controller).size` generic cost reduction
when `g.stillInGame selfEnv.controller = true` (and `0` otherwise), and `#[]` colored mana
reductions. -/
theorem foldSelfSpellCostMods_undauntedCostMod (g : Game) (selfEnv : EvalEnv)
    (hlb : selfEnv.lookBackState? = none) :
    foldSelfSpellCostMods g selfEnv #[KeywordAbility.undauntedCostMod] =
      (0, if g.stillInGame selfEnv.controller then (g.livingOpponents selfEnv.controller).size else 0, #[], #[]) := by
  have hsingle : foldSelfSpellCostMods g selfEnv #[KeywordAbility.undauntedCostMod] =
      selfCostModStep g selfEnv (0, 0, #[], #[]) KeywordAbility.undauntedCostMod := by
    unfold foldSelfSpellCostMods
    rw [← Array.foldl_toList]
    rfl
  rw [hsingle]
  unfold selfCostModStep KeywordAbility.undauntedCostMod
  dsimp only [Option.any_none, Option.all_none]
  rw [opponentsCount_mentionsTarget_false,
    EvalExpr.evalValue_playerMetric_opponentsCount_you g selfEnv hlb]
  cases g.stillInGame selfEnv.controller <;> simp

/-- CR 702.125a–c: Appending `KeywordAbility.undauntedCostMod` to `statics` increases generic
reduction by `(g.livingOpponents selfEnv.controller).size` (for a living caster) while leaving
cost increases and colored mana reductions unchanged. -/
theorem foldSelfSpellCostMods_push_undauntedCostMod (g : Game) (selfEnv : EvalEnv)
    (hlb : selfEnv.lookBackState? = none) (statics : Array StaticAbility) :
    foldSelfSpellCostMods g selfEnv (statics.push KeywordAbility.undauntedCostMod) =
      let r := foldSelfSpellCostMods g selfEnv statics
      (r.1,
       r.2.1 + (if g.stillInGame selfEnv.controller then (g.livingOpponents selfEnv.controller).size else 0),
       r.2.2.1, r.2.2.2) := by
  have hpush : statics.push KeywordAbility.undauntedCostMod =
      statics ++ #[KeywordAbility.undauntedCostMod] := by simp
  rw [hpush, foldSelfSpellCostMods_append, foldSelfSpellCostMods_undauntedCostMod g selfEnv hlb]
  simp

/-- CR 702.125a,c: `k` copies of `KeywordAbility.undauntedCostMod` contribute exactly
`k * (g.livingOpponents selfEnv.controller).size` generic cost reduction (for a living caster),
`0` increase, and `#[]` colored mana reductions. -/
theorem foldSelfSpellCostMods_replicate_undauntedCostMod (g : Game) (selfEnv : EvalEnv)
    (hlb : selfEnv.lookBackState? = none) (k : Nat) :
    foldSelfSpellCostMods g selfEnv (Array.replicate k KeywordAbility.undauntedCostMod) =
      (0,
       k * (if g.stillInGame selfEnv.controller then (g.livingOpponents selfEnv.controller).size else 0),
       #[], #[]) := by
  induction k with
  | zero =>
    simp [foldSelfSpellCostMods]
  | succ m ih =>
    rw [Array.replicate_succ, foldSelfSpellCostMods_push_undauntedCostMod g selfEnv hlb, ih]
    simp only [Nat.succ_mul]

/-- CR 702.125a,c: Expanding `Array.replicate k Keyword.undaunted` and folding self-spell
cost modifiers contributes exactly `k * (g.livingOpponents selfEnv.controller).size` generic
reduction (for a living caster), `0` increase, and `#[]` colored mana reductions. -/
theorem foldSelfSpellCostMods_expandAll_replicate_undaunted (g : Game) (selfEnv : EvalEnv)
    (hlb : selfEnv.lookBackState? = none) (k : Nat) :
    foldSelfSpellCostMods g selfEnv
        (KeywordAbility.expandAll (Array.replicate k Keyword.undaunted)).staticAbilities =
      (0,
       k * (if g.stillInGame selfEnv.controller then (g.livingOpponents selfEnv.controller).size else 0),
       #[], #[]) := by
  rw [KeywordAbility.expandAll_replicate_undaunted_staticAbilities]
  exact foldSelfSpellCostMods_replicate_undauntedCostMod g selfEnv hlb k

/-- CR 702.125a,c: Pushing one `Keyword.undaunted` onto `ks` increases the generic reduction
of `(KeywordAbility.expandAll ks).staticAbilities` by `(g.livingOpponents selfEnv.controller).size`
(for a living caster) while preserving increases and colored mana reductions. -/
theorem foldSelfSpellCostMods_expandAll_push_undaunted (g : Game) (selfEnv : EvalEnv)
    (hlb : selfEnv.lookBackState? = none) (ks : Array KeywordAbility) :
    foldSelfSpellCostMods g selfEnv
        (KeywordAbility.expandAll (ks.push Keyword.undaunted)).staticAbilities =
      let r := foldSelfSpellCostMods g selfEnv (KeywordAbility.expandAll ks).staticAbilities
      (r.1,
       r.2.1 + (if g.stillInGame selfEnv.controller then (g.livingOpponents selfEnv.controller).size else 0),
       r.2.2.1, r.2.2.2) := by
  rw [KeywordAbility.expandAll_push_undaunted_staticAbilities]
  exact foldSelfSpellCostMods_push_undauntedCostMod g selfEnv hlb _

/-- CR 702.125c: Adding `Keyword.undaunted` via `KeywordAbility.add` increases the generic
reduction of `(KeywordAbility.expandAll ks).staticAbilities` by
`(g.livingOpponents selfEnv.controller).size` (for a living caster). -/
theorem foldSelfSpellCostMods_expandAll_add_undaunted (g : Game) (selfEnv : EvalEnv)
    (hlb : selfEnv.lookBackState? = none) (ks : Array KeywordAbility) :
    foldSelfSpellCostMods g selfEnv
        (KeywordAbility.expandAll (KeywordAbility.add ks Keyword.undaunted)).staticAbilities =
      let r := foldSelfSpellCostMods g selfEnv (KeywordAbility.expandAll ks).staticAbilities
      (r.1,
       r.2.1 + (if g.stillInGame selfEnv.controller then (g.livingOpponents selfEnv.controller).size else 0),
       r.2.2.1, r.2.2.2) := by
  rw [KeywordAbility.add_undaunted]
  exact foldSelfSpellCostMods_expandAll_push_undaunted g selfEnv hlb ks

/-- CR 702.125a (Explicit static-wording equivalence): Replacing one `Keyword.undaunted`
on a spell's keyword array with the explicit static ability `KeywordAbility.undauntedCostMod`
(`"This spell costs {1} less to cast for each opponent you have."`) in `baseStatics` yields
the exact same `(increase, reduction, manaReds)` triple in `foldSelfSpellCostMods`. -/
theorem foldSelfSpellCostMods_undaunted_eq_explicit_static (g : Game) (selfEnv : EvalEnv)
    (hlb : selfEnv.lookBackState? = none)
    (baseStatics : Array StaticAbility) (ks : Array KeywordAbility) :
    foldSelfSpellCostMods g selfEnv
        (baseStatics ++ (KeywordAbility.expandAll (ks.push Keyword.undaunted)).staticAbilities) =
      foldSelfSpellCostMods g selfEnv
        ((baseStatics.push KeywordAbility.undauntedCostMod) ++
          (KeywordAbility.expandAll ks).staticAbilities) := by
  rw [foldSelfSpellCostMods_append, foldSelfSpellCostMods_append,
    foldSelfSpellCostMods_expandAll_push_undaunted g selfEnv hlb ks,
    foldSelfSpellCostMods_push_undauntedCostMod g selfEnv hlb baseStatics]
  dsimp only
  simp [Nat.add_assoc, Nat.add_comm]

/-- CR 702.125a–c (General lower bound across arbitrary keyword arrays): Every instance of
`Keyword.undaunted` in `ks` contributes `(g.livingOpponents selfEnv.controller).size` generic
reduction (when `g.stillInGame selfEnv.controller = true`) in `foldSelfSpellCostMods`. -/
theorem foldSelfSpellCostMods_expandAll_reduction_ge_undaunted (g : Game) (selfEnv : EvalEnv)
    (hlb : selfEnv.lookBackState? = none) (hlive : g.stillInGame selfEnv.controller = true)
    (ks : Array KeywordAbility) :
    KeywordAbility.undauntedCount ks * (g.livingOpponents selfEnv.controller).size ≤
      (foldSelfSpellCostMods g selfEnv (KeywordAbility.expandAll ks).staticAbilities).2.1 := by
  suffices ∀ (xs : List KeywordAbility),
      KeywordAbility.undauntedCount xs.toArray * (g.livingOpponents selfEnv.controller).size ≤
        (foldSelfSpellCostMods g selfEnv (KeywordAbility.expandAll xs.toArray).staticAbilities).2.1 by
    simpa using this ks.toList
  intro xs
  induction xs with
  | nil =>
    simp [KeywordAbility.undauntedCount, KeywordAbility.countSimple]
  | cons k rest ih =>
    have hsplit : (k :: rest).toArray = #[k] ++ rest.toArray := by simp
    have hcnt : KeywordAbility.undauntedCount (k :: rest).toArray =
        (if k == Keyword.undaunted then 1 else 0) + KeywordAbility.undauntedCount rest.toArray := by
      rw [hsplit, undauntedCount_append_r]
      congr 1
    rw [hcnt, hsplit, KeywordAbility.expandAll_append_staticAbilities, foldSelfSpellCostMods_append]
    dsimp only
    by_cases hk : (k == Keyword.undaunted) = true
    · have heq : k = Keyword.undaunted := (keyword_beq_simple_iff k (.mechanic .undaunted)).mp hk
      subst heq
      simp only [hk, ↓reduceIte]
      have hsingle : (KeywordAbility.expandAll #[Keyword.undaunted]).staticAbilities =
          #[KeywordAbility.undauntedCostMod] := by
        simpa using KeywordAbility.expandAll_replicate_undaunted_staticAbilities 1
      rw [hsingle, foldSelfSpellCostMods_undauntedCostMod g selfEnv hlb, hlive]
      simp only [↓reduceIte, Nat.add_mul, Nat.one_mul]
      omega
    · simp only [hk, Bool.false_eq_true, ↓reduceIte, Nat.zero_add]
      omega

/-! ### 7. CR 702.125a–c — Full `evalSpellCostMods`, Stack Scope, Grants, Face-Down Masking & Peer Independence -/

/-- Canonical stack `GameObject` constructed by `Game.evalSpellCostMods` when computing cast
costs for `(card, face, caster)` (CR 702.125a / 601.2f / 708.2a). -/
def evalSpellCostModsObj (card : GameObject) (face : CardDef) (caster : PlayerId) : GameObject :=
  let isFaceDown := face.name == "" || (card.zone != .exile && card.status.faceDown)
  { card with
    printed := face
    zone := .stack
    controller := some caster
    status := { card.status with faceDown := isFaceDown } }

/-- CR 702.125a: `evalSpellCostModsObj` places the spell on `.stack` under `caster`'s control. -/
theorem evalSpellCostModsObj_zone_ctrl (card : GameObject) (face : CardDef) (caster : PlayerId) :
    (evalSpellCostModsObj card face caster).zone = .stack ∧
    (evalSpellCostModsObj card face caster).controller = some caster :=
  ⟨rfl, rfl⟩

/-- CR 708.2 / CR 708.4: Casting a card face down (`face.name = ""`) sets `isFaceDownMasked = true`
on `evalSpellCostModsObj`. -/
theorem evalSpellCostModsObj_faceDown_masked (card : GameObject) (face : CardDef)
    (caster : PlayerId) (hname : face.name = "") :
    isFaceDownMasked (evalSpellCostModsObj card face caster) = true := by
  unfold isFaceDownMasked evalSpellCostModsObj
  have hst : (Zone.stack == Zone.stack) = true := rfl
  simp [hname, hst]

/-- CR 708.2 / CR 708.4 / CR 702.125a: When casting a card face down (`face.name = ""`) on a clean
board (empty battlefield, command zone, and active continuous effects; no counters on `card`),
the synthetic stack object `evalSpellCostModsObj` has no Undaunted keyword (`hasUndaunted = false`
and `undauntedCount = 0`) and empty `staticAbilities`, regardless of any printed `Keyword.undaunted`
on `face` (and regardless of Morph vs. Disguise `ward {2}`). -/
theorem evalSpellCostModsObj_faceDown_no_undaunted (g : Game) (card : GameObject) (face : CardDef)
    (caster : PlayerId) (hname : face.name = "")
    (hlki : card.isLkiSnapshot = false) (hcnts : card.status.counters = #[])
    (hnoWard : card.status.faceDownWard = false)
    (hbf : g.battlefield = #[]) (hcmd : g.zoneObjects .command = #[])
    (heff : g.activeEffects = #[]) :
    g.currentKeywords (evalSpellCostModsObj card face caster) = #[] ∧
    g.hasUndaunted (evalSpellCostModsObj card face caster) = false ∧
    g.undauntedCount (evalSpellCostModsObj card face caster) = 0 ∧
    g.staticAbilities (evalSpellCostModsObj card face caster) = #[] := by
  have hmask := evalSpellCostModsObj_faceDown_masked card face caster hname
  have hnonBf : (evalSpellCostModsObj card face caster).isOnBattlefield = false := rfl
  have hlkiObj : (evalSpellCostModsObj card face caster).isLkiSnapshot = false := hlki
  have hcntsObj : (evalSpellCostModsObj card face caster).status.counters = #[] := hcnts
  have hnoWardObj : (evalSpellCostModsObj card face caster).status.faceDownWard = false := hnoWard
  have hkw : g.currentKeywords (evalSpellCostModsObj card face caster) = #[] :=
    (evalLayer6Aux_nonBattlefield_clean_faceDown g false .keywords 2
      (evalSpellCostModsObj card face caster) hlkiObj hnonBf hcntsObj hmask hnoWardObj
      hbf hcmd heff).1
  have hst : g.staticAbilities (evalSpellCostModsObj card face caster) = #[] := by
    unfold staticAbilities
    rw [(evalLayer6Aux_nonBattlefield_clean_faceDown g false .statics 2
      (evalSpellCostModsObj card face caster) hlkiObj hnonBf hcntsObj hmask hnoWardObj
      hbf hcmd heff).2]
    simp
  refine ⟨hkw, ?_, ?_, hst⟩
  · unfold hasUndaunted hasSimpleKeyword
    rw [hkw]
    simp [KeywordAbility.hasSimple]
  · unfold undauntedCount
    rw [hkw]
    rfl

/-- Casting a face-down exiled card face up (`card.zone = .exile`, `face.name ≠ ""`) sets
`isFaceDownMasked = false` on `evalSpellCostModsObj` (the spell is cast face up, not face down). -/
theorem evalSpellCostModsObj_exile_faceUp_unmasked (card : GameObject) (face : CardDef)
    (caster : PlayerId) (hex : card.zone = .exile) (hname : face.name ≠ "") :
    isFaceDownMasked (evalSpellCostModsObj card face caster) = false := by
  unfold isFaceDownMasked evalSpellCostModsObj
  have hnb : (face.name == "") = false := beq_false_of_ne hname
  have hzx : (Zone.exile != Zone.exile) = false := rfl
  simp [hex, hnb, hzx]

/-- CR 613.1a,c,f: When casting a face-down exiled card face up (`card.zone = .exile`,
`face.name ≠ ""`) on a clean board (empty battlefield, command zone, active continuous effects,
and no copy effects; no counters on `card` and `face.staticAbilities = #[]`), Layer-6 evaluation
of `evalSpellCostModsObj` yields the exact printed `undauntedCount` of `face.keywords`. -/
theorem evalSpellCostModsObj_exile_faceUp_undauntedCount (g : Game) (card : GameObject)
    (face : CardDef) (caster : PlayerId)
    (hex : card.zone = .exile) (hname : face.name ≠ "")
    (hlki : card.isLkiSnapshot = false) (hcnts : card.status.counters = #[])
    (hfaceStat : face.staticAbilities = #[])
    (hnoCopy : g.layerSummary.hasCopy = false)
    (hbf : g.battlefield = #[]) (hcmd : g.zoneObjects .command = #[])
    (heff : g.activeEffects = #[]) :
    g.undauntedCount (evalSpellCostModsObj card face caster) =
      KeywordAbility.undauntedCount face.keywords := by
  have hmask := evalSpellCostModsObj_exile_faceUp_unmasked card face caster hex hname
  have hnonBf : (evalSpellCostModsObj card face caster).isOnBattlefield = false := rfl
  have hlkiObj : (evalSpellCostModsObj card face caster).isLkiSnapshot = false := hlki
  have hcntsObj : (evalSpellCostModsObj card face caster).status.counters = #[] := hcnts
  have hbc : g.baseCard (evalSpellCostModsObj card face caster) = face := by
    unfold baseCard copiableValues unmaskedCopiableValues
    have hnotFdEx : isFaceDownExiled (evalSpellCostModsObj card face caster) = false := by
      unfold isFaceDownExiled evalSpellCostModsObj
      simp
      intro _
      rfl
    simp only [hmask, hnotFdEx, hnoCopy, Bool.false_eq_true, Bool.not_false, Bool.or_true, ↓reduceIte]
    split <;> rfl
  have hbcStat : (g.baseCard (evalSpellCostModsObj card face caster)).staticAbilities = #[] := by
    rw [hbc]; exact hfaceStat
  unfold undauntedCount currentKeywords
  rw [evalLayer6Aux_nonBattlefield_clean_faceUp_keywords g 2 (evalSpellCostModsObj card face caster)
    hlkiObj hnonBf hcntsObj hmask hbcStat hbf hcmd heff, resolveProtectionKeywords_undauntedCount, hbc]
  split
  · rfl
  · exact KeywordAbility.undauntedCount_applyTextChanges _ face.keywords

/-- CR 702.125a–c (End-to-end `evalSpellCostMods` lower bound): Whenever `g.stillInGame caster = true`,
`(g.evalSpellCostMods card face caster checkFreeAlt checkOmni).reduction` includes at least
`(g.undauntedCount spellObj + undauntedCount (g.staticSpellKeywordGrants caster spellObj) +
  undauntedCount (g.matchingNextSpellKeywords caster spellObj)) * (g.livingOpponents caster).size`,
combining printed/Layer-6, static-granted, and next-spell-granted instances cumulatively. -/
theorem evalSpellCostMods_reduction_ge_undaunted (g : Game) (card : GameObject) (face : CardDef)
    (caster : PlayerId) (checkFreeAlt checkOmni : Bool)
    (hlive : g.stillInGame caster = true) :
    let spellObj := evalSpellCostModsObj card face caster
    (g.undauntedCount spellObj +
      KeywordAbility.undauntedCount (g.staticSpellKeywordGrants caster spellObj) +
      KeywordAbility.undauntedCount (g.matchingNextSpellKeywords caster spellObj)) *
        (g.livingOpponents caster).size ≤
      (g.evalSpellCostMods card face caster checkFreeAlt checkOmni).reduction := by
  unfold evalSpellCostMods
  dsimp only
  let spellObj : GameObject := evalSpellCostModsObj card face caster
  let grantedKws := g.staticSpellKeywordGrants caster spellObj ++
    g.matchingNextSpellKeywords caster spellObj
  let faceKws := KeywordAbility.merge (g.currentKeywords spellObj) grantedKws
  let selfEnv : EvalEnv :=
    { controller := caster
      sourceId := some card.id
      chosenX := card.chosenX.getD 0
      costPaidObjects :=
        match g.proposedSpell with
        | some prop =>
          if prop.spellId == card.id || prop.original.id == card.id then prop.additionalSacrificeIds
          else #[]
        | none => #[] }
  have hcnt : KeywordAbility.undauntedCount faceKws =
      g.undauntedCount spellObj +
        KeywordAbility.undauntedCount (g.staticSpellKeywordGrants caster spellObj) +
        KeywordAbility.undauntedCount (g.matchingNextSpellKeywords caster spellObj) := by
    change KeywordAbility.undauntedCount (KeywordAbility.merge (g.currentKeywords spellObj) grantedKws) = _
    rw [KeywordAbility.undauntedCount_merge, undauntedCount_append_r]
    unfold undauntedCount
    omega
  have hge := foldSelfSpellCostMods_expandAll_reduction_ge_undaunted g selfEnv rfl hlive faceKws
  have happ := foldSelfSpellCostMods_append g selfEnv (g.staticAbilities spellObj)
    (KeywordAbility.expandAll faceKws).staticAbilities
  change (g.undauntedCount spellObj +
      KeywordAbility.undauntedCount (g.staticSpellKeywordGrants caster spellObj) +
      KeywordAbility.undauntedCount (g.matchingNextSpellKeywords caster spellObj)) *
        (g.livingOpponents caster).size ≤
    (foldSelfSpellCostMods g selfEnv
      (g.staticAbilities spellObj ++ (KeywordAbility.expandAll faceKws).staticAbilities)).2.1 + _
  rw [← hcnt, happ]
  dsimp only [selfEnv] at hge ⊢
  omega

private theorem array_foldl_const {α β : Type} (xs : Array α) (f : β → α → β) (init : β)
    (hstep : ∀ x ∈ xs, f init x = init) :
    xs.foldl f init = init := by
  rw [← Array.foldl_toList]
  suffices ∀ (l : List α), (∀ x ∈ l, f init x = init) → l.foldl f init = init by
    exact this xs.toList (fun x hx => hstep x (Array.mem_toList_iff.mp hx))
  intro l
  induction l with
  | nil => intro _; rfl
  | cons x rest ih =>
    intro h
    simp only [List.foldl_cons, h x List.mem_cons_self]
    exact ih (fun y hy => h y (List.mem_cons_of_mem _ hy))

/-- CR 702.125a: In `evalSpellCostMods`'s peer loop over `g.battlefield ++ g.zoneObjects .command`,
a permanent or command-zone object carrying only `KeywordAbility.undauntedCostMod` (`.thisSpell`)
contributes `0` increase, `0` reduction, `#[]` mana reductions, and `false` Omnipresence to
any other spell being cast (Undaunted functions only for the spell with undaunted on the stack). -/
theorem evalSpellCostMods_peer_ignores_undauntedCostMod (g : Game) (card : GameObject)
    (face : CardDef) (caster : PlayerId) (checkFreeAlt checkOmni : Bool)
    (hpeers : ∀ o ∈ g.battlefield ++ g.zoneObjects .command,
      ∀ ab ∈ g.staticAbilities o, ab = KeywordAbility.undauntedCostMod) :
    let spellObj := evalSpellCostModsObj card face caster
    let grantedKws := g.staticSpellKeywordGrants caster spellObj ++
      g.matchingNextSpellKeywords caster spellObj
    let faceKws := KeywordAbility.merge (g.currentKeywords spellObj) grantedKws
    let selfEnv : EvalEnv :=
      { controller := caster
        sourceId := some card.id
        chosenX := card.chosenX.getD 0
        costPaidObjects :=
          match g.proposedSpell with
          | some prop =>
            if prop.spellId == card.id || prop.original.id == card.id then prop.additionalSacrificeIds
            else #[]
          | none => #[] }
    let selfMods := foldSelfSpellCostMods g selfEnv
      (g.staticAbilities spellObj ++ (KeywordAbility.expandAll faceKws).staticAbilities)
    (g.evalSpellCostMods card face caster checkFreeAlt checkOmni).increase = selfMods.1 ∧
    (g.evalSpellCostMods card face caster checkFreeAlt checkOmni).reduction = selfMods.2.1 ∧
    (g.evalSpellCostMods card face caster checkFreeAlt checkOmni).manaReds = selfMods.2.2.1 ∧
    (g.evalSpellCostMods card face caster checkFreeAlt checkOmni).coloredOnlyManaReds = selfMods.2.2.2 ∧
    (g.evalSpellCostMods card face caster checkFreeAlt checkOmni).omnipresent = false := by
  unfold evalSpellCostMods
  dsimp only
  rw [array_foldl_const (g.battlefield ++ g.zoneObjects .command) _ (0, 0, (#[] : Array ManaCost), (#[] : Array ManaCost), false)]
  · cases g.proposedSpell <;> simp [evalSpellCostModsObj]
  · intro o ho
    dsimp only
    apply array_foldl_const (g.staticAbilities o) _ (0, 0, (#[] : Array ManaCost), (#[] : Array ManaCost), false)
    intro ab hab
    have heq := hpeers o ho ab hab
    subst heq
    dsimp only [KeywordAbility.undauntedCostMod]
    split <;> rfl

/-- CR 702.125a–c (Exact `evalSpellCostMods` for a spell with `k` Undaunted instances):
When no peer battlefield/command objects carry non-undaunted static abilities, `spellObj` has
no other static abilities (`g.staticAbilities spellObj = #[]`), and the spell's merged keywords
on the stack (`faceKws`) equal `Array.replicate k Keyword.undaunted`, `evalSpellCostMods`
computes `increase = 0`, `reduction = k * (g.livingOpponents caster).size` (for a living
caster), `manaReds = #[]`, `coloredOnlyManaReds = #[]`, `freeSelf = false`, and `omnipresent = false`. -/
theorem evalSpellCostMods_undaunted_exact (g : Game) (card : GameObject) (face : CardDef)
    (caster : PlayerId) (checkFreeAlt checkOmni : Bool) (k : Nat)
    (hpeers : ∀ o ∈ g.battlefield ++ g.zoneObjects .command,
      ∀ ab ∈ g.staticAbilities o, ab = KeywordAbility.undauntedCostMod)
    (hstat : g.staticAbilities (evalSpellCostModsObj card face caster) = #[])
    (hkw : KeywordAbility.merge (g.currentKeywords (evalSpellCostModsObj card face caster))
      (g.staticSpellKeywordGrants caster (evalSpellCostModsObj card face caster) ++
        g.matchingNextSpellKeywords caster (evalSpellCostModsObj card face caster)) =
      Array.replicate k Keyword.undaunted) :
    g.evalSpellCostMods card face caster checkFreeAlt checkOmni =
      { increase := 0
        reduction := if g.stillInGame caster then k * (g.livingOpponents caster).size else 0
        manaReds := #[]
        coloredOnlyManaReds := #[]
        freeSelf := false
        omnipresent := false } := by
  have hp := evalSpellCostMods_peer_ignores_undauntedCostMod g card face caster checkFreeAlt checkOmni hpeers
  rcases hp with ⟨hinc, hred, hmreds, hcmreds, homni⟩
  have hfree : (g.evalSpellCostMods card face caster checkFreeAlt checkOmni).freeSelf = false := by
    unfold evalSpellCostMods
    change (checkFreeAlt && (g.staticAbilities (evalSpellCostModsObj card face caster)).any _) = false
    rw [hstat]
    simp
  have hself : foldSelfSpellCostMods g
      { controller := caster
        sourceId := some card.id
        chosenX := card.chosenX.getD 0
        costPaidObjects :=
          match g.proposedSpell with
          | some prop =>
            if prop.spellId == card.id || prop.original.id == card.id then prop.additionalSacrificeIds
            else #[]
          | none => #[] }
      (g.staticAbilities (evalSpellCostModsObj card face caster) ++
        (KeywordAbility.expandAll
          (KeywordAbility.merge (g.currentKeywords (evalSpellCostModsObj card face caster))
            (g.staticSpellKeywordGrants caster (evalSpellCostModsObj card face caster) ++
              g.matchingNextSpellKeywords caster (evalSpellCostModsObj card face caster)))).staticAbilities) =
      (0, if g.stillInGame caster then k * (g.livingOpponents caster).size else 0, #[], #[]) := by
    rw [hstat, hkw, Array.empty_append,
      foldSelfSpellCostMods_expandAll_replicate_undaunted g _ rfl k]
    cases g.stillInGame caster <;> simp
  cases hmod : g.evalSpellCostMods card face caster checkFreeAlt checkOmni with
  | mk inc red mr cmr fs om =>
    rw [hmod] at hinc hred hmreds hcmreds homni hfree
    dsimp only at hinc hred hmreds hcmreds homni hfree
    rw [hself] at hinc hred hmreds hcmreds
    subst hinc hred hmreds hcmreds homni hfree
    rfl

/-- CR 702.125a (Explicit wording equivalence at `evalSpellCostMods`): On a board with no
peer static abilities beyond `undauntedCostMod`, replacing one `Keyword.undaunted` on a spell's
merged stack keywords with `KeywordAbility.undauntedCostMod` in its stack static abilities
yields the exact same `SpellCostMods`. -/
theorem evalSpellCostMods_undaunted_eq_explicit_static (g : Game) (card : GameObject)
    (face1 face2 : CardDef) (caster : PlayerId) (checkFreeAlt checkOmni : Bool)
    (baseStatics : Array StaticAbility) (baseKws : Array KeywordAbility)
    (hpeers : ∀ o ∈ g.battlefield ++ g.zoneObjects .command,
      ∀ ab ∈ g.staticAbilities o, ab = KeywordAbility.undauntedCostMod)
    (hs1 : g.staticAbilities (evalSpellCostModsObj card face1 caster) = baseStatics)
    (hs2 : g.staticAbilities (evalSpellCostModsObj card face2 caster) =
      baseStatics.push KeywordAbility.undauntedCostMod)
    (hk1 : KeywordAbility.merge (g.currentKeywords (evalSpellCostModsObj card face1 caster))
      (g.staticSpellKeywordGrants caster (evalSpellCostModsObj card face1 caster) ++
        g.matchingNextSpellKeywords caster (evalSpellCostModsObj card face1 caster)) =
      baseKws.push Keyword.undaunted)
    (hk2 : KeywordAbility.merge (g.currentKeywords (evalSpellCostModsObj card face2 caster))
      (g.staticSpellKeywordGrants caster (evalSpellCostModsObj card face2 caster) ++
        g.matchingNextSpellKeywords caster (evalSpellCostModsObj card face2 caster)) =
      baseKws) :
    g.evalSpellCostMods card face1 caster checkFreeAlt checkOmni =
      g.evalSpellCostMods card face2 caster checkFreeAlt checkOmni := by
  have hp1 := evalSpellCostMods_peer_ignores_undauntedCostMod g card face1 caster checkFreeAlt checkOmni hpeers
  have hp2 := evalSpellCostMods_peer_ignores_undauntedCostMod g card face2 caster checkFreeAlt checkOmni hpeers
  rcases hp1 with ⟨hi1, hr1, hm1, hcm1, ho1⟩
  rcases hp2 with ⟨hi2, hr2, hm2, hcm2, ho2⟩
  let selfEnv : EvalEnv :=
    { controller := caster
      sourceId := some card.id
      chosenX := card.chosenX.getD 0
      costPaidObjects :=
        match g.proposedSpell with
        | some prop =>
          if prop.spellId == card.id || prop.original.id == card.id then prop.additionalSacrificeIds
          else #[]
        | none => #[] }
  have hfoldEq :
      foldSelfSpellCostMods g selfEnv
        (g.staticAbilities (evalSpellCostModsObj card face1 caster) ++
          (KeywordAbility.expandAll
            (KeywordAbility.merge (g.currentKeywords (evalSpellCostModsObj card face1 caster))
              (g.staticSpellKeywordGrants caster (evalSpellCostModsObj card face1 caster) ++
                g.matchingNextSpellKeywords caster (evalSpellCostModsObj card face1 caster)))).staticAbilities) =
      foldSelfSpellCostMods g selfEnv
        (g.staticAbilities (evalSpellCostModsObj card face2 caster) ++
          (KeywordAbility.expandAll
            (KeywordAbility.merge (g.currentKeywords (evalSpellCostModsObj card face2 caster))
              (g.staticSpellKeywordGrants caster (evalSpellCostModsObj card face2 caster) ++
                g.matchingNextSpellKeywords caster (evalSpellCostModsObj card face2 caster)))).staticAbilities) := by
    rw [hs1, hs2, hk1, hk2]
    exact foldSelfSpellCostMods_undaunted_eq_explicit_static g selfEnv rfl baseStatics baseKws
  have hfsEq :
      (g.evalSpellCostMods card face1 caster checkFreeAlt checkOmni).freeSelf =
      (g.evalSpellCostMods card face2 caster checkFreeAlt checkOmni).freeSelf := by
    unfold evalSpellCostMods
    let isFreeAlt : StaticAbility → Bool := fun ab =>
      match ab with
      | .costModifier cond? .thisSpell .alternativeFree =>
        !cond?.any Condition.mentionsTarget && cond?.all (EvalExpr.evalCondition g selfEnv)
      | _ => false
    change (checkFreeAlt && (g.staticAbilities (evalSpellCostModsObj card face1 caster)).any isFreeAlt) =
      (checkFreeAlt && (g.staticAbilities (evalSpellCostModsObj card face2 caster)).any isFreeAlt)
    rw [hs1, hs2, ← Array.any_toList, ← Array.any_toList, Array.toList_push, List.any_append,
      List.any_cons, List.any_nil]
    have hnotFree : isFreeAlt KeywordAbility.undauntedCostMod = false := rfl
    simp [hnotFree]
  cases hm1e : g.evalSpellCostMods card face1 caster checkFreeAlt checkOmni
  cases hm2e : g.evalSpellCostMods card face2 caster checkFreeAlt checkOmni
  rw [hm1e] at hi1 hr1 hm1 hcm1 ho1 hfsEq
  rw [hm2e] at hi2 hr2 hm2 hcm2 ho2 hfsEq
  dsimp only at hi1 hr1 hm1 hcm1 ho1 hi2 hr2 hm2 hcm2 ho2 hfsEq
  rw [hfoldEq] at hi1 hr1 hm1 hcm1
  rw [hi1.trans hi2.symm, hr1.trans hr2.symm, hm1.trans hm2.symm, hcm1.trans hcm2.symm, hfsEq, ho1.trans ho2.symm]

/-- CR 708.2 / CR 708.4 / CR 702.125a (Face-down cast receives zero printed Undaunted reduction):
On a clean board (empty battlefield, command zone, and active continuous effects; no counters
on `card`), casting a card face down (`face.name = ""`) yields `(g.evalSpellCostMods ...).reduction = 0`,
even if `face.keywords` contains any number of `Keyword.undaunted` instances. -/
theorem evalSpellCostMods_faceDown_reduction_zero (g : Game) (card : GameObject) (face : CardDef)
    (caster : PlayerId) (checkFreeAlt checkOmni : Bool) (hname : face.name = "")
    (hlki : card.isLkiSnapshot = false) (hcnts : card.status.counters = #[])
    (hnoWard : card.status.faceDownWard = false)
    (hbf : g.battlefield = #[]) (hcmd : g.zoneObjects .command = #[])
    (heff : g.activeEffects = #[]) :
    (g.evalSpellCostMods card face caster checkFreeAlt checkOmni).reduction = 0 := by
  have hpeers : ∀ o ∈ g.battlefield ++ g.zoneObjects .command,
      ∀ ab ∈ g.staticAbilities o, ab = KeywordAbility.undauntedCostMod := by
    intro o ho; simp [hbf, hcmd] at ho
  have hfd := evalSpellCostModsObj_faceDown_no_undaunted g card face caster hname hlki hcnts hnoWard
    hbf hcmd heff
  rcases hfd with ⟨hkw, _, _, hstat⟩
  have hsg : g.staticSpellKeywordGrants caster (evalSpellCostModsObj card face caster) = #[] := by
    simp [staticSpellKeywordGrants, battlefieldAndEmblems, hbf, hcmd]
  have hng : g.matchingNextSpellKeywords caster (evalSpellCostModsObj card face caster) = #[] := by
    unfold matchingNextSpellKeywords nextSpellKeywordGrants
    rw [heff]
    simp
  have hmerged : KeywordAbility.merge (g.currentKeywords (evalSpellCostModsObj card face caster))
      (g.staticSpellKeywordGrants caster (evalSpellCostModsObj card face caster) ++
        g.matchingNextSpellKeywords caster (evalSpellCostModsObj card face caster)) =
      Array.replicate 0 Keyword.undaunted := by
    rw [hkw, hsg, hng]
    rfl
  rw [evalSpellCostMods_undaunted_exact g card face caster checkFreeAlt checkOmni 0 hpeers hstat
    hmerged]
  simp

/-- CR 702.125a–c (Face-up cast of a face-down exiled card retains printed Undaunted reduction):
On a clean board (empty battlefield, command zone, active continuous effects, and no copy
effects; no counters on `card` and `face.staticAbilities = #[]`), casting a face-down exiled
card face up (`card.zone = .exile`, `face.name ≠ ""`) contributes at least
`KeywordAbility.undauntedCount face.keywords * (g.livingOpponents caster).size` generic
reduction in `evalSpellCostMods` for a living caster. -/
theorem evalSpellCostMods_exile_faceUp_reduction_ge_undaunted (g : Game) (card : GameObject)
    (face : CardDef) (caster : PlayerId) (checkFreeAlt checkOmni : Bool)
    (hex : card.zone = .exile) (hname : face.name ≠ "")
    (hlki : card.isLkiSnapshot = false) (hcnts : card.status.counters = #[])
    (hfaceStat : face.staticAbilities = #[])
    (hnoCopy : g.layerSummary.hasCopy = false)
    (hbf : g.battlefield = #[]) (hcmd : g.zoneObjects .command = #[])
    (heff : g.activeEffects = #[])
    (hlive : g.stillInGame caster = true) :
    KeywordAbility.undauntedCount face.keywords * (g.livingOpponents caster).size ≤
      (g.evalSpellCostMods card face caster checkFreeAlt checkOmni).reduction := by
  have hge := evalSpellCostMods_reduction_ge_undaunted g card face caster checkFreeAlt checkOmni hlive
  have hcnt := evalSpellCostModsObj_exile_faceUp_undauntedCount g card face caster hex hname hlki
    hcnts hfaceStat hnoCopy hbf hcmd heff
  dsimp only at hge
  rw [hcnt] at hge
  have hle : KeywordAbility.undauntedCount face.keywords * (g.livingOpponents caster).size ≤
      (KeywordAbility.undauntedCount face.keywords +
        KeywordAbility.undauntedCount (g.staticSpellKeywordGrants caster (evalSpellCostModsObj card face caster)) +
        KeywordAbility.undauntedCount (g.matchingNextSpellKeywords caster (evalSpellCostModsObj card face caster))) *
          (g.livingOpponents caster).size :=
    Nat.mul_le_mul_right _ (by omega)
  exact Nat.le_trans hle hge

end Game

/-! ### 8. CR 601.2f / CR 118.7a / CR 118.9d / CR 107.3 / CR 107.4b,d / CR 118.5 / CR 202.1b,3–4 — `ManaCost`, `applyCastCostReductions`, `playManaCost` & Mana Value Invariance -/

namespace ManaCost

private theorem reduceGeneric_go_zero (syms : List ManaSymbol) :
    reduceGeneric.go syms 0 = syms := by
  induction syms with
  | nil => rfl
  | cons s rest ih =>
    cases s with
    | generic g =>
      unfold reduceGeneric.go
      simp [ih]
    | colored _ | colorless | hybrid _ _ | colorlessHybrid _ | twobrid _ | phyrexian _
    | phyrexianColorless | snow | landDrop | legendary | x =>
      unfold reduceGeneric.go
      simp [ih]

/-- CR 118.7a / CR 702.125a: Reducing generic mana by `0` (for example, when you have `0`
living opponents) leaves any `ManaCost` unchanged. -/
theorem reduceGeneric_zero (cost : ManaCost) :
    cost.reduceGeneric 0 = cost := by
  unfold reduceGeneric
  rw [reduceGeneric_go_zero]

private theorem reduceGeneric_go_add (syms : List ManaSymbol) (a b : Nat) :
    reduceGeneric.go (reduceGeneric.go syms a) b = reduceGeneric.go syms (a + b) := by
  induction syms generalizing a b with
  | nil => rfl
  | cons s rest ih =>
    cases s with
    | generic g =>
      by_cases ha0 : a = 0
      · subst ha0
        rw [reduceGeneric_go_zero, Nat.zero_add]
      · have ha0b : (a == 0) = false := beq_false_of_ne ha0
        have hab0b : (a + b == 0) = false := beq_false_of_ne (by omega)
        by_cases hga : a ≥ g
        · have hgab : a + b ≥ g := by omega
          have hsub : a - g + b = a + b - g := by omega
          have h1 : reduceGeneric.go (.generic g :: rest) a = reduceGeneric.go rest (a - g) := by
            conv => lhs; rw [reduceGeneric.go]
            simp only [ha0b, Bool.false_eq_true, ↓reduceIte, hga]
          have h2 : reduceGeneric.go (.generic g :: rest) (a + b) =
              reduceGeneric.go rest (a + b - g) := by
            conv => lhs; rw [reduceGeneric.go]
            simp only [hab0b, Bool.false_eq_true, ↓reduceIte, hgab]
          rw [h1, h2, ih (a - g) b, hsub]
        · by_cases hb0 : b = 0
          · subst hb0
            rw [reduceGeneric_go_zero, Nat.add_zero]
          · have hb0b : (b == 0) = false := beq_false_of_ne hb0
            have hremNe0 : (g - a == 0) = false := beq_false_of_ne (by omega)
            have hstep1 : reduceGeneric.go (.generic g :: rest) a =
                .generic (g - a) :: rest := by
              conv => lhs; rw [reduceGeneric.go]
              simp only [ha0b, Bool.false_eq_true, ↓reduceIte, hga, hremNe0,
                List.singleton_append, reduceGeneric_go_zero]
            rw [hstep1]
            by_cases hgb : b ≥ g - a
            · have hgab : a + b ≥ g := by omega
              have hsub : b - (g - a) = a + b - g := by omega
              have h1 : reduceGeneric.go (.generic (g - a) :: rest) b =
                  reduceGeneric.go rest (b - (g - a)) := by
                conv => lhs; rw [reduceGeneric.go]
                simp only [hb0b, Bool.false_eq_true, ↓reduceIte, hgb]
              have h2 : reduceGeneric.go (.generic g :: rest) (a + b) =
                  reduceGeneric.go rest (a + b - g) := by
                conv => lhs; rw [reduceGeneric.go]
                simp only [hab0b, Bool.false_eq_true, ↓reduceIte, hgab]
              rw [h1, h2, hsub]
            · have hgab : ¬(a + b ≥ g) := by omega
              have hrem2Ne0 : (g - a - b == 0) = false := beq_false_of_ne (by omega)
              have hrem3Ne0 : (g - (a + b) == 0) = false := beq_false_of_ne (by omega)
              have hdiff : g - a - b = g - (a + b) := by omega
              have h1 : reduceGeneric.go (.generic (g - a) :: rest) b =
                  .generic (g - a - b) :: rest := by
                conv => lhs; rw [reduceGeneric.go]
                simp only [hb0b, Bool.false_eq_true, ↓reduceIte, hgb, hrem2Ne0,
                  List.singleton_append, reduceGeneric_go_zero]
              have h2 : reduceGeneric.go (.generic g :: rest) (a + b) =
                  .generic (g - (a + b)) :: rest := by
                conv => lhs; rw [reduceGeneric.go]
                simp only [hab0b, Bool.false_eq_true, ↓reduceIte, hgab, hrem3Ne0,
                  List.singleton_append, reduceGeneric_go_zero]
              rw [h1, h2, hdiff]
    | colored _ | colorless | hybrid _ _ | colorlessHybrid _ | twobrid _ | phyrexian _
    | phyrexianColorless | snow | landDrop | legendary | x =>
      simp only [reduceGeneric.go, ih]

/-- CR 702.125c / CR 118.7a: Generic cost reductions compose additively — reducing by `a` and
then by `b` (for example, applying multiple Undaunted instances one by one) equals reducing
once by `a + b`. -/
theorem reduceGeneric_add (cost : ManaCost) (a b : Nat) :
    (cost.reduceGeneric a).reduceGeneric b = cost.reduceGeneric (a + b) := by
  unfold reduceGeneric
  simp [reduceGeneric_go_add]

private def listGenericCount : List ManaSymbol → Nat
  | [] => 0
  | .generic g :: rest => g + listGenericCount rest
  | _ :: rest => listGenericCount rest

private theorem genericCount_eq_list (cost : ManaCost) :
    cost.genericCount = listGenericCount cost.symbols.toList := by
  unfold genericCount
  rw [← Array.foldl_toList]
  suffices ∀ (xs : List ManaSymbol) (init : Nat),
      xs.foldl (fun acc s => match s with | .generic n => acc + n | _ => acc) init =
        init + listGenericCount xs by
    have h := this cost.symbols.toList 0
    rw [Nat.zero_add] at h
    exact h
  intro xs
  induction xs with
  | nil => intro init; simp [listGenericCount]
  | cons s rest ih =>
    intro init
    cases s with
    | generic g =>
      simp only [List.foldl_cons, listGenericCount]
      rw [ih (init + g)]; omega
    | colored _ | colorless | hybrid _ _ | colorlessHybrid _ | twobrid _ | phyrexian _
    | phyrexianColorless | snow | landDrop | legendary | x =>
      simp only [List.foldl_cons, listGenericCount]
      exact ih init

private theorem listGenericCount_reduceGeneric_go (syms : List ManaSymbol) (left : Nat) :
    listGenericCount (reduceGeneric.go syms left) = listGenericCount syms - left := by
  induction syms generalizing left with
  | nil => simp [reduceGeneric.go, listGenericCount]
  | cons s rest ih =>
    cases s with
    | generic g =>
      unfold reduceGeneric.go
      by_cases h0 : left = 0
      · subst h0
        simp only [beq_self_eq_true, ↓reduceIte, listGenericCount, Nat.sub_zero]
        have h := ih 0
        omega
      · have h0b : (left == 0) = false := beq_false_of_ne h0
        simp only [h0b, Bool.false_eq_true, ↓reduceIte]
        by_cases hge : left ≥ g
        · simp only [hge, ↓reduceIte, listGenericCount]
          rw [ih (left - g)]
          omega
        · have hne : (g - left == 0) = false := beq_false_of_ne (by omega)
          simp only [hge, ↓reduceIte, hne, Bool.false_eq_true, List.singleton_append,
            listGenericCount]
          have h := ih 0
          omega
    | colored _ | colorless | hybrid _ _ | colorlessHybrid _ | twobrid _ | phyrexian _
    | phyrexianColorless | snow | landDrop | legendary | x =>
      simp only [reduceGeneric.go, listGenericCount]
      exact ih left

/-- CR 118.7a / CR 702.125a: `ManaCost.reduceGeneric cost n` decreases total generic mana
by `n`, clamping cleanly at `0` (`cost.genericCount - n`). -/
theorem genericCount_reduceGeneric (cost : ManaCost) (n : Nat) :
    (cost.reduceGeneric n).genericCount = cost.genericCount - n := by
  rw [genericCount_eq_list, genericCount_eq_list]
  unfold reduceGeneric
  simp [listGenericCount_reduceGeneric_go]

private def listColoredCount (c : Color) : List ManaSymbol → Nat
  | [] => 0
  | .colored d :: rest => (if d == c then 1 else 0) + listColoredCount c rest
  | _ :: rest => listColoredCount c rest

private theorem coloredCount_eq_list (cost : ManaCost) (c : Color) :
    cost.coloredCount c = listColoredCount c cost.symbols.toList := by
  unfold coloredCount
  rw [← Array.foldl_toList]
  have h : ∀ (xs : List ManaSymbol) (init : Nat),
      xs.foldl (fun n s => match s with | .colored d => if d == c then n + 1 else n | _ => n) init =
        init + listColoredCount c xs := by
    intro xs
    induction xs with
    | nil => intro init; simp [listColoredCount]
    | cons s rest ih =>
      intro init
      cases s with
      | colored d =>
        simp only [List.foldl_cons, listColoredCount]
        by_cases hd : (d == c) = true
        · simp only [hd, ↓reduceIte]; rw [ih (init + 1)]; omega
        · simp only [hd, Bool.false_eq_true, ↓reduceIte, Nat.zero_add]; exact ih init
      | generic _ | colorless | hybrid _ _ | colorlessHybrid _ | twobrid _ | phyrexian _
      | phyrexianColorless | snow | landDrop | legendary | x =>
        simp only [List.foldl_cons, listColoredCount]
        exact ih init
  have h0 := h cost.symbols.toList 0
  rw [Nat.zero_add] at h0
  rw [← h0]
  congr 1
  funext n s
  cases s <;> rfl

private theorem listColoredCount_reduceGeneric_go (c : Color) (syms : List ManaSymbol) (left : Nat) :
    listColoredCount c (reduceGeneric.go syms left) = listColoredCount c syms := by
  induction syms generalizing left with
  | nil => rfl
  | cons s rest ih =>
    cases s with
    | generic g =>
      unfold reduceGeneric.go
      split
      · simp only [listColoredCount]; exact ih 0
      · split
        · simp only [listColoredCount]; exact ih (left - g)
        · dsimp only; split <;> simp [listColoredCount, ih 0]
    | colored d =>
      simp only [reduceGeneric.go, listColoredCount, ih left]
    | colorless | hybrid _ _ | colorlessHybrid _ | twobrid _ | phyrexian _
    | phyrexianColorless | snow | landDrop | legendary | x =>
      simp only [reduceGeneric.go, listColoredCount, ih left]

/-- CR 118.7a / CR 702.125a: Generic cost reduction (including Undaunted) never reduces colored
mana symbols in a spell's cost. -/
theorem coloredCount_reduceGeneric (cost : ManaCost) (c : Color) (n : Nat) :
    (cost.reduceGeneric n).coloredCount c = cost.coloredCount c := by
  rw [coloredCount_eq_list, coloredCount_eq_list]
  unfold reduceGeneric
  simp [listColoredCount_reduceGeneric_go]

/-- True when `s` is not a numeric `.generic _` symbol (i.e., modeled colored
`{W}`/`{U}`/`{B}`/`{R}`/`{G}`, colorless `{C}`, hybrid, twobrid, Phyrexian, or unsubstituted `.x`).
Note that CR 107.4b classifies `{X}` as generic mana; the cast path substitutes `card.chosenX`
into numeric `.generic` mana before `reduceGeneric` runs (CR 601.2f / 107.3 / 118.7a), while
snow `{S}` (CR 107.4h) is outside `ManaSymbol`. -/
def isNotNumericGeneric : ManaSymbol → Bool
  | .generic _ => false
  | _ => true

private theorem list_filter_notNumericGeneric_reduceGeneric_go (syms : List ManaSymbol) (left : Nat) :
    (reduceGeneric.go syms left).filter isNotNumericGeneric =
      syms.filter isNotNumericGeneric := by
  induction syms generalizing left with
  | nil => rfl
  | cons s rest ih =>
    cases s with
    | generic g =>
      unfold reduceGeneric.go
      split
      · simp only [List.filter_cons, isNotNumericGeneric]; exact ih 0
      · split
        · simp only [List.filter_cons, isNotNumericGeneric]; exact ih (left - g)
        · dsimp only; split <;> simp [isNotNumericGeneric, ih 0]
    | colored _ | colorless | hybrid _ _ | colorlessHybrid _ | twobrid _ | phyrexian _
    | phyrexianColorless | snow | landDrop | legendary | x =>
      simp only [reduceGeneric.go, List.filter_cons, isNotNumericGeneric, ih left]

/-- CR 118.7a / CR 702.125a: `ManaCost.reduceGeneric` preserves every non-numeric-`.generic`
`ManaSymbol` in exact order (every modeled non-generic symbol — `colored`, `{C}` `colorless`,
`hybrid`, `twobrid`, and `phyrexian` — plus any unsubstituted `.x` constructor; cast paths
substitute `card.chosenX` into numeric generic mana before calling `reduceGeneric` per
CR 601.2f / 107.3 / 107.4b, and snow `{S}` per CR 107.4h is outside `ManaSymbol`). -/
theorem symbols_filter_notNumericGeneric_reduceGeneric (cost : ManaCost) (n : Nat) :
    (cost.reduceGeneric n).symbols.filter isNotNumericGeneric =
      cost.symbols.filter isNotNumericGeneric := by
  apply Array.ext'
  rw [Array.toList_filter, Array.toList_filter]
  unfold reduceGeneric
  simp [list_filter_notNumericGeneric_reduceGeneric_go]

/-- CR 107.3 / CR 107.4b / CR 601.2f / CR 118.7a / CR 702.125a: Substituting a chosen value `x`
for `{X}` turns `{X}` into numeric generic mana, so applying `reduceGeneric n` reduces its
generic mana to `x - n`. -/
theorem genericCount_substituteX_x_reduceGeneric (x n : Nat) :
    ((({ symbols := #[.x] } : ManaCost).substituteX x).reduceGeneric n).genericCount = x - n := by
  rw [genericCount_reduceGeneric]
  unfold substituteX genericCount
  rw [← Array.foldl_toList, ← Array.foldl_toList]
  by_cases hx : x = 0
  · subst hx; rfl
  · have hxb : (x == 0) = false := beq_false_of_ne hx
    simp [hxb]

/-- CR 107.4d / CR 118.5 / CR 202.1b / CR 702.125a: When a non-empty purely generic mana cost
`{g}` is reduced by `n ≥ g`, `ManaCost.afterReduction` yields payable `ManaCost.zero` (`{0}`),
not an unpayable empty mana cost. -/
theorem afterReduction_ofGeneric_ge_eq_zero (g n : Nat) (hg : 0 < g) (hle : g ≤ n) :
    ManaCost.afterReduction (ManaCost.ofGeneric g) ((ManaCost.ofGeneric g).reduceGeneric n) =
      ManaCost.zero := by
  have hgne : (g == 0) = false := beq_false_of_ne (by omega)
  have hnne : (n == 0) = false := beq_false_of_ne (by omega)
  unfold ManaCost.ofGeneric ManaCost.afterReduction ManaCost.reduceGeneric
  simp [hgne, hnne, reduceGeneric.go, hle]

end ManaCost

namespace CardDef

/-- CR 202.3 / CR 202.4 / CR 702.125a: Adding or modifying `keywords` (including adding any
number of `Keyword.undaunted` instances) never changes a card's `manaValue`. -/
theorem manaValue_with_keywords (c : CardDef) (ks : Array KeywordAbility) :
    ({ c with keywords := ks }).manaValue = c.manaValue := rfl

end CardDef

namespace Game

/-- CR 202.3 / CR 202.4 / CR 118.7 / CR 702.125a: Adding or modifying `face.keywords`
(including `Keyword.undaunted`) never changes `Game.actualCastManaValue g card face`. -/
theorem actualCastManaValue_with_keywords (g : Game) (card : GameObject) (face : CardDef)
    (ks : Array KeywordAbility) :
    g.actualCastManaValue card { face with keywords := ks } =
      g.actualCastManaValue card face := rfl

/-- CR 702.125a–c / CR 601.2f: Exact closed-form `Game.applyCastCostReductions` for a spell
with `k` Undaunted instances (and no other peer/self/this-turn cost reductions): substitutes
`card.chosenX` first and then reduces generic mana by `k * (g.livingOpponents caster).size`
(for a living caster). -/
theorem applyCastCostReductions_undaunted_exact (g : Game) (card : GameObject) (face : CardDef)
    (start : ManaCost) (caster : PlayerId) (k : Nat)
    (hpeers : ∀ o ∈ g.battlefield ++ g.zoneObjects .command,
      ∀ ab ∈ g.staticAbilities o, ab = KeywordAbility.undauntedCostMod)
    (hstat : g.staticAbilities (evalSpellCostModsObj
      (if card.controller.isSome then card else { card with controller := some caster })
      face caster) = #[])
    (hkw : KeywordAbility.merge
      (g.currentKeywords (evalSpellCostModsObj
        (if card.controller.isSome then card else { card with controller := some caster })
        face caster))
      (g.staticSpellKeywordGrants caster (evalSpellCostModsObj
        (if card.controller.isSome then card else { card with controller := some caster })
        face caster) ++
        g.matchingNextSpellKeywords caster (evalSpellCostModsObj
          (if card.controller.isSome then card else { card with controller := some caster })
          face caster)) =
      Array.replicate k Keyword.undaunted)
    (hnoTurn :
      let cardForCaster :=
        if card.controller.isSome then card else { card with controller := some caster }
      let cda := g.faceCdaCharacteristics cardForCaster face
      thisTurnSpellCostReduction g caster cda.1 cda.2.1 (some cardForCaster) = 0) :
    g.applyCastCostReductions card face start (some caster) =
      (match card.chosenX with | none => start | some x => start.substituteX x).reduceGeneric
        (if g.stillInGame caster then k * (g.livingOpponents caster).size else 0) := by
  unfold applyCastCostReductions
  dsimp only [Option.getD_some]
  rw [evalSpellCostMods_undaunted_exact g _ face caster false false k hpeers hstat hkw]
  dsimp only
  rw [hnoTurn, Nat.add_zero]
  rfl

/-- Direct closed-form decomposition of `Game.playManaCost` when called with no implicit or
explicit `PlayPermission`, `flashback := some false`, `harmonize := some false`,
`card.controller = some caster`, `face.manaCost` non-empty, and `pendingFreeRGCreature = none`. -/
private theorem playManaCost_direct_eq (g : Game) (card : GameObject) (face : CardDef)
    (caster : PlayerId) (increase : ManaCost) (explicitAltCost : Bool)
    (hctrl : card.controller = some caster)
    (hnonEmpty : face.manaCost.symbols.isEmpty = false)
    (hnoFreeRG : g.pendingFreeRGCreature = none)
    (hnoFreeNext : g.nextSpellFreeThisTurn caster = #[])
    (hnoAnyType : g.playerCanSpendAnyTypeManaForSpell caster card face = false) :
    let printedMc? := g.actualPrintedManaCost? card face
    let usedAltCost := explicitAltCost || printedMc?.isNone || printedMc?.any (fun mc => mc != face.manaCost)
    let checkFreeAlt := !usedAltCost
    let checkOmni := checkFreeAlt && card.zone == .hand caster && printedMc?.any (fun mc => !mc.containsX)
    let mods := g.evalSpellCostMods card face caster checkFreeAlt checkOmni
    let (faceTypes, faceSups, _) := g.faceCdaCharacteristics card face
    let cmdTax :=
      if card.zone == .command && card.isCommander then
        2 * GameEvent.commanderCastCountFromCommandFor g.events caster card.printed
      else 0
    let tax := mods.increase + cmdTax + g.spellCostIncreaseByRule caster
    let effInc := if tax == 0 then increase else increase.addCost (ManaCost.ofGeneric tax)
    let totalRed := mods.reduction + thisTurnSpellCostReduction g caster faceTypes faceSups (some card)
    let omnipresent := checkOmni && mods.omnipresent
    let freeSelf := checkFreeAlt && !omnipresent && mods.freeSelf
    let baseStart := if omnipresent || freeSelf then ManaCost.empty else face.manaCost
    let withInc := baseStart.addCost effInc
    let withX := match card.chosenX with | none => withInc | some x => withInc.substituteX x
    let afterColOnly := mods.coloredOnlyManaReds.foldl (fun acc r => acc.reduceColoredOnly r) withX
    let afterManaReds := mods.manaReds.foldl (fun acc r => acc.reduceByCost r) afterColOnly
    g.playManaCost card face increase none (some false) explicitAltCost false (some false) =
      ManaCost.afterReduction face.manaCost (afterManaReds.reduceGeneric totalRed) := by
  have hstart : g.playCostStart card face (some false) (some false) = face.manaCost := rfl
  have hor : ((none : Option PlayPermission) <|> none) = none := rfl
  unfold playManaCost
  simp only [Bool.not_false, Bool.false_eq_true, ↓reduceIte, hor, hctrl, Option.getD_some,
    Option.isSome_some, Bool.false_and, Bool.and_false, Bool.and_true,
    Bool.or_false, Bool.false_or, Option.map_none, Option.bind_none, Option.any_none,
    Option.getD_none, Option.isSome_none, hnoFreeRG, hnoFreeNext, Array.any_empty, hnoAnyType, hstart, Nat.add_zero, hnonEmpty]
  rfl

/-- CR 702.125a–c / CR 601.2f / CR 118.7a / CR 118.9d: Exact closed-form `Game.playManaCost`
for a spell with a non-empty `face.manaCost` cast directly (normal cast or explicit alternative
cost, including any additional cost / tax `increase` and `{X}` choice `card.chosenX`) with `k`
Undaunted instances and no other cost modifiers: additional costs, commander tax, and `{X}`
substitution are applied BEFORE reducing generic mana by `k * (g.livingOpponents caster).size`
(for a living caster), and the final cost is normalized by `ManaCost.afterReduction`. -/
theorem playManaCost_undaunted_exact (g : Game) (card : GameObject) (face : CardDef)
    (caster : PlayerId) (increase : ManaCost) (explicitAltCost : Bool) (k : Nat)
    (hctrl : card.controller = some caster)
    (hnonEmpty : face.manaCost.symbols.isEmpty = false)
    (hnoFreeRG : g.pendingFreeRGCreature = none)
    (hnoFreeNext : g.nextSpellFreeThisTurn caster = #[])
    (hnoAnyType : g.playerCanSpendAnyTypeManaForSpell caster card face = false)
    (hpeers : ∀ o ∈ g.battlefield ++ g.zoneObjects .command,
      ∀ ab ∈ g.staticAbilities o, ab = KeywordAbility.undauntedCostMod)
    (hstat : g.staticAbilities (evalSpellCostModsObj card face caster) = #[])
    (hkw : KeywordAbility.merge (g.currentKeywords (evalSpellCostModsObj card face caster))
      (g.staticSpellKeywordGrants caster (evalSpellCostModsObj card face caster) ++
        g.matchingNextSpellKeywords caster (evalSpellCostModsObj card face caster)) =
      Array.replicate k Keyword.undaunted)
    (hnoTurn : let (ft, fs, _) := g.faceCdaCharacteristics card face
      thisTurnSpellCostReduction g caster ft fs (some card) = 0)
    (hnoTax : g.spellCostIncreaseByRule caster = 0) :
    let cmdTax :=
      if card.zone == .command && card.isCommander then
        2 * GameEvent.commanderCastCountFromCommandFor g.events caster card.printed
      else 0
    let totInc := if cmdTax == 0 then increase else increase.addCost (ManaCost.ofGeneric cmdTax)
    let withInc := face.manaCost.addCost totInc
    let withX := match card.chosenX with | none => withInc | some x => withInc.substituteX x
    let red := if g.stillInGame caster then k * (g.livingOpponents caster).size else 0
    g.playManaCost card face increase none (some false) explicitAltCost false (some false) =
      ManaCost.afterReduction face.manaCost (withX.reduceGeneric red) := by
  rw [playManaCost_direct_eq g card face caster increase explicitAltCost hctrl hnonEmpty hnoFreeRG hnoFreeNext hnoAnyType]
  dsimp only
  rw [evalSpellCostMods_undaunted_exact g card face caster _ _ k hpeers hstat hkw]
  dsimp only
  rw [hnoTurn, hnoTax]
  simp only [Nat.zero_add, Nat.add_zero, Bool.and_false, Bool.or_false, Bool.false_eq_true,
    ↓reduceIte]
  rfl

/-- CR 702.125a / CR 118.9d (Alternative cost compatibility): Under an explicit alternative
cost (`explicitAltCost := true`, e.g., Foretell, Overload, Evoke, Dash, Warp, Blitz, Bestow,
Spectacle, Sneak, or Web-slinging, passed via `altFace.manaCost`), `playManaCost_undaunted_exact`
still applies Undaunted's full `k * (g.livingOpponents caster).size` generic cost reduction to
that alternative cost (after any additional costs/taxes and `{X}` substitution). -/
theorem playManaCost_undaunted_altCost (g : Game) (card : GameObject) (altFace : CardDef)
    (caster : PlayerId) (increase : ManaCost) (k : Nat)
    (hctrl : card.controller = some caster)
    (hnonEmpty : altFace.manaCost.symbols.isEmpty = false)
    (hnoFreeRG : g.pendingFreeRGCreature = none)
    (hnoFreeNext : g.nextSpellFreeThisTurn caster = #[])
    (hnoAnyType : g.playerCanSpendAnyTypeManaForSpell caster card altFace = false)
    (hpeers : ∀ o ∈ g.battlefield ++ g.zoneObjects .command,
      ∀ ab ∈ g.staticAbilities o, ab = KeywordAbility.undauntedCostMod)
    (hstat : g.staticAbilities (evalSpellCostModsObj card altFace caster) = #[])
    (hkw : KeywordAbility.merge (g.currentKeywords (evalSpellCostModsObj card altFace caster))
      (g.staticSpellKeywordGrants caster (evalSpellCostModsObj card altFace caster) ++
        g.matchingNextSpellKeywords caster (evalSpellCostModsObj card altFace caster)) =
      Array.replicate k Keyword.undaunted)
    (hnoTurn : let (ft, fs, _) := g.faceCdaCharacteristics card altFace
      thisTurnSpellCostReduction g caster ft fs (some card) = 0)
    (hnoTax : g.spellCostIncreaseByRule caster = 0) :
    let cmdTax :=
      if card.zone == .command && card.isCommander then
        2 * GameEvent.commanderCastCountFromCommandFor g.events caster card.printed
      else 0
    let totInc := if cmdTax == 0 then increase else increase.addCost (ManaCost.ofGeneric cmdTax)
    let withInc := altFace.manaCost.addCost totInc
    let withX := match card.chosenX with | none => withInc | some x => withInc.substituteX x
    let red := if g.stillInGame caster then k * (g.livingOpponents caster).size else 0
    g.playManaCost card altFace increase none (some false) true false (some false) =
      ManaCost.afterReduction altFace.manaCost (withX.reduceGeneric red) :=
  playManaCost_undaunted_exact g card altFace caster increase true k
    hctrl hnonEmpty hnoFreeRG hnoFreeNext hnoAnyType hpeers hstat hkw hnoTurn hnoTax

/-- CR 702.125a (Explicit static-wording equivalence at `playManaCost`): Replacing one
`Keyword.undaunted` on a spell with `KeywordAbility.undauntedCostMod` in its static abilities
(keeping the same `manaCost`, `name`, and CDA characteristics) produces the exact same
`Game.playManaCost` under direct normal or explicit-alternative casting. -/
theorem playManaCost_undaunted_eq_explicit_static (g : Game) (card : GameObject)
    (face1 face2 : CardDef) (caster : PlayerId) (increase : ManaCost) (explicitAltCost : Bool)
    (baseStatics : Array StaticAbility) (baseKws : Array KeywordAbility)
    (hctrl : card.controller = some caster)
    (hnonEmpty : face1.manaCost.symbols.isEmpty = false)
    (hnoFreeRG : g.pendingFreeRGCreature = none)
    (hnoFreeNext : g.nextSpellFreeThisTurn caster = #[])
    (hnoAnyType1 : g.playerCanSpendAnyTypeManaForSpell caster card face1 = false)
    (hnoAnyType2 : g.playerCanSpendAnyTypeManaForSpell caster card face2 = false)
    (hmc : face1.manaCost = face2.manaCost)
    (hname : face1.name = face2.name)
    (hcda : g.faceCdaCharacteristics card face1 = g.faceCdaCharacteristics card face2)
    (hpeers : ∀ o ∈ g.battlefield ++ g.zoneObjects .command,
      ∀ ab ∈ g.staticAbilities o, ab = KeywordAbility.undauntedCostMod)
    (hs1 : g.staticAbilities (evalSpellCostModsObj card face1 caster) = baseStatics)
    (hs2 : g.staticAbilities (evalSpellCostModsObj card face2 caster) =
      baseStatics.push KeywordAbility.undauntedCostMod)
    (hk1 : KeywordAbility.merge (g.currentKeywords (evalSpellCostModsObj card face1 caster))
      (g.staticSpellKeywordGrants caster (evalSpellCostModsObj card face1 caster) ++
        g.matchingNextSpellKeywords caster (evalSpellCostModsObj card face1 caster)) =
      baseKws.push Keyword.undaunted)
    (hk2 : KeywordAbility.merge (g.currentKeywords (evalSpellCostModsObj card face2 caster))
      (g.staticSpellKeywordGrants caster (evalSpellCostModsObj card face2 caster) ++
        g.matchingNextSpellKeywords caster (evalSpellCostModsObj card face2 caster)) =
      baseKws) :
    g.playManaCost card face1 increase none (some false) explicitAltCost false (some false) =
      g.playManaCost card face2 increase none (some false) explicitAltCost false (some false) := by
  have hnonEmpty2 : face2.manaCost.symbols.isEmpty = false := hmc ▸ hnonEmpty
  have hprinted : g.actualPrintedManaCost? card face1 = g.actualPrintedManaCost? card face2 := by
    unfold actualPrintedManaCost?
    simp only [hname]
  have ht : (g.faceCdaBase card face1).types = (g.faceCdaBase card face2).types :=
    congrArg Prod.fst hcda
  have hs : (g.faceCdaBase card face1).supertypes = (g.faceCdaBase card face2).supertypes :=
    congrArg (fun x => x.2.1) hcda
  rw [playManaCost_direct_eq g card face1 caster increase explicitAltCost hctrl hnonEmpty hnoFreeRG hnoFreeNext hnoAnyType1,
    playManaCost_direct_eq g card face2 caster increase explicitAltCost hctrl hnonEmpty2 hnoFreeRG hnoFreeNext hnoAnyType2]
  rw [hprinted, hmc, ht, hs]
  rw [evalSpellCostMods_undaunted_eq_explicit_static g card face1 face2 caster _ _
    baseStatics baseKws hpeers hs1 hs2 hk1 hk2]

end Game
end Mtg.Engine
