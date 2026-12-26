import Mtg.Engine.Game.StateBasedActions
import Mtg.Engine.Game.Damage
import Mtg.Engine.Game.Combat
import Mtg.Engine.Proofs.RulesCombat
import Mtg.Engine.Proofs.RulesIndestructible
import Mtg.Engine.Proofs.RulesDeathtouchLayer6

/-!
# CR 702.2 Deathtouch Damage, SBA & Combat-Assignment Proofs (`Mtg.Engine.Proofs.RulesDeathtouch`)

Re-exports `Mtg.Engine.Proofs.RulesDeathtouchLayer6` (AST, redundancy, keyword counters,
zone scope, LKI, face-down masking, and CR 613.1f Layer 6 proofs) and proves multi-zone/LKI
damage-source tracking, CR 704.5h SBA lethal damage, and combat/trample assignment
(`Game/StateBasedActions.lean`, `Game/Damage.lean`, `Game/Combat.lean`, `Proofs/RulesCombat.lean`,
`Proofs/RulesIndestructible.lean`).
-/

namespace Mtg.Engine
namespace Game

private theorem objectId_beq_iff_deathtouch (a b : ObjectId) :
    (a == b) = true ↔ a = b := by
  cases a; cases b
  rename_i r1 r2
  change (r1 == r2) = true ↔ ObjectId.mk r1 = ObjectId.mk r2
  rw [beq_iff_eq]
  exact ⟨fun h => congrArg ObjectId.mk h, fun h => ObjectId.mk.inj h⟩

private theorem objectId_beq_self_deathtouch (a : ObjectId) : (a == a) = true :=
  (objectId_beq_iff_deathtouch a a).mpr rfl

private theorem range_forIn'_zero_done_dt {β : Type} (n : Nat) (init : β)
    (f : (i : Nat) → i ∈ [:n] → β → Id (ForInStep β))
    (hpos : 0 < n) (r : β)
    (h0 : ∀ hmem : 0 ∈ [:n], f 0 hmem init = pure (.done r)) :
    forIn' [:n] init f = pure r := by
  rw [Std.Legacy.Range.forIn'_eq_forIn'_range']
  cases n with
  | zero => omega
  | succ m =>
    have hsz : ([:(m + 1)] : Std.Legacy.Range).size = m + 1 := by simp [Std.Legacy.Range.size]
    simp only [hsz, List.range'_succ, List.forIn'_cons]
    rw [h0 _]
    rfl

private theorem list_forIn'_range'_shift_dt {β : Type} (s m : Nat) (init : β)
    (f : (i : Nat) → i ∈ List.range' (s + 1) m 1 → β → Id (ForInStep β))
    (f' : (i : Nat) → i ∈ List.range' s m 1 → β → Id (ForInStep β))
    (hshift : ∀ (j : Nat) (h1 : j + 1 ∈ List.range' (s + 1) m 1) (h2 : j ∈ List.range' s m 1)
      (b : β), f (j + 1) h1 b = f' j h2 b) :
    forIn' (List.range' (s + 1) m 1) init f = forIn' (List.range' s m 1) init f' := by
  induction m generalizing s init with
  | zero => rfl
  | succ m' ih =>
    simp only [List.range'_succ, List.forIn'_cons]
    have hs1 : s + 1 ∈ List.range' (s + 1) (m' + 1) 1 := by simp [List.range'_succ]
    have hs0 : s ∈ List.range' s (m' + 1) 1 := by simp [List.range'_succ]
    rw [hshift s hs1 hs0 init]
    cases f' s hs0 init with
    | done b => rfl
    | yield b =>
      exact ih (s + 1) b _ _ fun j h1 h2 b' =>
        hshift j (List.mem_cons_of_mem _ h1) (List.mem_cons_of_mem _ h2) b'

private theorem range_forIn'_succ_yield_dt {β : Type} (m : Nat) (init : β)
    (f : (i : Nat) → i ∈ [:(m + 1)] → β → Id (ForInStep β))
    (f' : (i : Nat) → i ∈ [:m] → β → Id (ForInStep β))
    (h0 : ∀ hmem : 0 ∈ [:(m + 1)], f 0 hmem init = pure (.yield init))
    (hshift : ∀ (j : Nat) (h1 : j + 1 ∈ [:(m + 1)]) (h2 : j ∈ [:m]) (b : β),
      f (j + 1) h1 b = f' j h2 b) :
    forIn' [:(m + 1)] init f = forIn' [:m] init f' := by
  rw [Std.Legacy.Range.forIn'_eq_forIn'_range', Std.Legacy.Range.forIn'_eq_forIn'_range']
  have hsz1 : ([:(m + 1)] : Std.Legacy.Range).size = m + 1 := by simp [Std.Legacy.Range.size]
  have hsz0 : ([:m] : Std.Legacy.Range).size = m := by simp [Std.Legacy.Range.size]
  simp only [hsz1, hsz0, List.range'_succ, List.forIn'_cons]
  rw [h0 _]
  exact list_forIn'_range'_shift_dt 0 m init _ _ fun j _ _ b => hshift j _ _ b

/-! ### 5. CR 702.2d–e / CR 113.7a / CR 608.2h / CR 702.26b — Multi-Zone & LKI Damage Sources -/

/-- CR 113.7a / 613.1f / 702.2e: `Game.snapshot g o` records the exact Layer-6 deathtouch
status of `o` (`(g.evalLayer6Fast o).kw`). -/
theorem snapshot_hasDeathtouch_eq_evalLayer6Fast (g : Game) (o : GameObject) :
    (g.snapshot o).hasDeathtouch = KeywordAbility.hasDeathtouch (g.evalLayer6Fast o).kw := rfl

/-- CR 113.7a / 613.1f / 702.2e: `Game.snapshot g o` agrees with full Layer-6 evaluation
`g.evalLayer6 o` on deathtouch. -/
theorem snapshot_hasDeathtouch_eq_evalLayer6 (g : Game) (o : GameObject) :
    (g.snapshot o).hasDeathtouch = KeywordAbility.hasDeathtouch (g.evalLayer6 o).kw :=
  evalLayer6Fast_hasDeathtouch_eq_evalLayer6 g o

/-- CR 702.2e / 113.7a / 608.2h: Reconstructing an LKI `GameObject` from an `EventObject`
snapshot via `lkiEventObjectAsGameObject` preserves its exact `hasDeathtouch` status
(neither changeling merging nor toxic injection alters deathtouch). -/
theorem hasDeathtouch_lkiEventObjectAsGameObject (g : Game) (eo : EventObject)
    (prepared : Option Bool := none) :
    g.hasDeathtouch (lkiEventObjectAsGameObject eo prepared) = eo.hasDeathtouch := by
  have hlki : (lkiEventObjectAsGameObject eo prepared).isLkiSnapshot = true := rfl
  rw [hasDeathtouch_lkiSnapshot g _ hlki]
  change KeywordAbility.hasDeathtouch
      (let kws := if eo.changeling then KeywordAbility.merge eo.keywords #[Keyword.changeling]
                  else eo.keywords
       if eo.toxic > 0 && KeywordAbility.toxicTotal kws == 0 then kws.push (.toxic eo.toxic)
       else kws) =
    KeywordAbility.hasDeathtouch eo.keywords
  have hchg : KeywordAbility.hasDeathtouch
      (if eo.changeling then KeywordAbility.merge eo.keywords #[Keyword.changeling]
       else eo.keywords) = KeywordAbility.hasDeathtouch eo.keywords := by
    cases eo.changeling with
    | false => rfl
    | true =>
      simp only [↓reduceIte]
      apply Bool.eq_iff_iff.mpr
      rw [KeywordAbility.merge_hasDeathtouch_iff]
      have hno : KeywordAbility.hasDeathtouch #[Keyword.changeling] = false := by
        rw [hasDeathtouch_eq_any_list]
        rfl
      simp [hno]
  generalize hkws :
      (if eo.changeling then KeywordAbility.merge eo.keywords #[Keyword.changeling]
       else eo.keywords) = kws at hchg ⊢
  dsimp only
  split
  · rw [hasDeathtouch_push]
    have htox : (KeywordAbility.toxic eo.toxic == Keyword.deathtouch) = false := rfl
    rw [htox, Bool.or_false]
    exact hchg
  · exact hchg

/-- CR 702.2e / 113.7a / 608.2h: `damageSourceObjectFromLki` preserves `eo.hasDeathtouch`. -/
theorem hasDeathtouch_damageSourceObjectFromLki (g : Game) (eo : EventObject)
    (prepared : Option Bool := none) :
    g.hasDeathtouch (damageSourceObjectFromLki eo prepared) = eo.hasDeathtouch :=
  hasDeathtouch_lkiEventObjectAsGameObject g eo prepared

/-- CR 702.2d: Any non-battlefield object present at `sid` (on the stack, in a graveyard, in
exile, in hand, in command zone, etc.) is resolved live by `Game.findLiveSourceObject?`. -/
theorem findLiveSourceObject?_some_of_nonBattlefield (g : Game) (sid : ObjectId)
    (o : GameObject) (hfind : g.findObject? sid = some o)
    (hnonBf : o.zone ≠ .battlefield) :
    g.findLiveSourceObject? sid = some o := by
  unfold findLiveSourceObject?
  rw [hfind]
  have hne : (o.zone == .battlefield) = false := by
    cases h : o.zone with
    | battlefield => exact absurd h hnonBf
    | _ => rfl
  simp [Option.filter, hne]

/-- CR 702.26b / 702.2e: A phased-out battlefield permanent is treated as absent by
`Game.findLiveSourceObject?` so callers fall back to its pre-departure LKI snapshot. -/
theorem findLiveSourceObject?_none_of_phasedOut (g : Game) (sid : ObjectId)
    (o : GameObject) (hfind : g.findObject? sid = some o)
    (hbf : o.zone = .battlefield) (hph : o.status.phasedOut = true) :
    g.findLiveSourceObject? sid = none := by
  unfold findLiveSourceObject?
  rw [hfind]
  have hzb : (Zone.battlefield == Zone.battlefield) = true := rfl
  simp [Option.filter, hbf, hph, hzb]

/-- CR 702.2e / 113.7a / 608.2h: When the damage source recorded in `eo` is no longer live
(having changed zones or phased out), `Game.damageSourceFromSnapshot` reconstructs an LKI
`GameObject` whose `hasDeathtouch` equals `eo.hasDeathtouch`. -/
theorem hasDeathtouch_damageSourceFromSnapshot_departed (g : Game) (eo : EventObject)
    (hdep : eo.id.bind g.findLiveSourceObject? = none) :
    g.hasDeathtouch (g.damageSourceFromSnapshot eo) = eo.hasDeathtouch := by
  unfold damageSourceFromSnapshot
  rw [hdep]
  exact hasDeathtouch_damageSourceObjectFromLki g eo _

/-- When the damage source recorded in `eo` is still live, `Game.damageSourceFromSnapshot`
returns that live `GameObject`. -/
theorem damageSourceFromSnapshot_live (g : Game) (eo : EventObject) (live : GameObject)
    (hlive : eo.id.bind g.findLiveSourceObject? = some live) :
    g.damageSourceFromSnapshot eo = live := by
  unfold damageSourceFromSnapshot
  rw [hlive]

/-- CR 702.2e / 113.7a / 608.2h: When `sid` is no longer live and has LKI snapshot `eo`,
`Game.damageSourceById? sid` returns an LKI object with `hasDeathtouch = eo.hasDeathtouch`. -/
theorem hasDeathtouch_damageSourceById?_departed (g : Game) (sid : ObjectId)
    (eo : EventObject) (hdep : g.findLiveSourceObject? sid = none)
    (hlki : g.lastKnownBefore? sid = some eo) :
    ∃ lki : GameObject,
      g.damageSourceById? sid = some lki ∧ g.hasDeathtouch lki = eo.hasDeathtouch := by
  unfold damageSourceById?
  rw [hdep]
  dsimp only [Option.orElse]
  rw [hlki]
  exact ⟨_, rfl, hasDeathtouch_damageSourceObjectFromLki g eo _⟩

/-- CR 702.2e / 113.7a / 608.2h: When `src` is no longer live and has LKI snapshot `eo`,
`Game.snapshotDamageSource` uses `eo`, preserving `eo.hasDeathtouch`. -/
theorem snapshotDamageSource_departed_hasDeathtouch (g : Game) (src : GameObject)
    (eo : EventObject) (hdep : g.findLiveSourceObject? src.id = none)
    (hlki : g.lastKnownBefore? src.id = some eo) :
    (g.snapshotDamageSource src).hasDeathtouch = eo.hasDeathtouch := by
  unfold snapshotDamageSource
  simp [hdep, hlki]

/-- CR 702.2e / 113.7a / 608.2h: When `sid` is no longer live, `Game.damageSourceEventById?`
falls back directly to `g.lastKnownBefore? sid`. -/
theorem damageSourceEventById?_departed (g : Game) (sid : ObjectId)
    (hdep : g.findLiveSourceObject? sid = none) :
    g.damageSourceEventById? sid = g.lastKnownBefore? sid := by
  unfold damageSourceEventById?
  rw [hdep]

/-- CR 702.2e / 113.7a / 608.2h: When the source in `eo` is no longer live,
`Game.refreshOrKeepDamageSnapshot` preserves `eo` unchanged (including `eo.hasDeathtouch`). -/
theorem refreshOrKeepDamageSnapshot_departed (g : Game) (eo : EventObject)
    (hdep : eo.id.bind g.findLiveSourceObject? = none) :
    g.refreshOrKeepDamageSnapshot eo = eo := by
  unfold refreshOrKeepDamageSnapshot
  rw [hdep]

/-! ### 6. CR 702.2b,d / CR 120.8 / CR 704.3 / CR 704.5f–h / CR 702.12b — Event Tracking & SBA Destruction -/

/-- Base case: with an empty event journal, no permanent has been dealt deathtouch damage
since the last SBA check. -/
theorem deathtouchDealtSinceLastSba_empty_events (g : Game) (id : ObjectId)
    (hemp : g.events = #[]) :
    g.deathtouchDealtSinceLastSba id = false := by
  unfold deathtouchDealtSinceLastSba
  simp only [hemp, Array.size_empty, Std.Legacy.Range.forIn'_eq_forIn'_range']
  rfl

/-- CR 702.2b / 704.5h: Once `.engine .sbaChecked` is appended as the latest event in
`g.events`, `Game.deathtouchDealtSinceLastSba` resets to `false` for every permanent. -/
theorem deathtouchDealtSinceLastSba_of_last_sbaChecked (g : Game) (id : ObjectId)
    (prev : Array GameEvent) (ev : GameEvent)
    (hevs : g.events = prev.push ev)
    (hch : ev.change = .engine .sbaChecked) :
    g.deathtouchDealtSinceLastSba id = false := by
  unfold deathtouchDealtSinceLastSba
  have hsz : g.events.size = prev.size + 1 := by rw [hevs, Array.size_push]
  have hlast : g.events[g.events.size - 1]'(by omega) = ev := by simp [hevs]
  rw [range_forIn'_zero_done_dt g.events.size (none, ()) _ (by omega) (some false, ())]
  · rfl
  · intro _
    have h0 : g.events[g.events.size - 1 - 0]'(by omega) = ev := hlast
    dsimp only
    rw [h0, hch]

/-- CR 702.2b,d / 704.5h: Whenever the latest event in `g.events` is a damage-dealt batch
containing a packet `pkt` with `pkt.amount > 0`, `pkt.source.hasDeathtouch = true`, and
`pkt.recipient = .permanent c` with `c.id = some id`—regardless of `pkt.source.zone`
(CR 702.2d) or `pkt.combat`—`Game.deathtouchDealtSinceLastSba g id = true`. -/
theorem deathtouchDealtSinceLastSba_of_last_dealt_pos (g : Game) (id : ObjectId)
    (prev : Array GameEvent) (ev : GameEvent) (pkts : Array DamagePacket)
    (pkt : DamagePacket) (c : EventObject)
    (hevs : g.events = prev.push ev)
    (hch : ev.change = .rules (.damage (.dealt pkts)))
    (hpkt : pkt ∈ pkts)
    (hamt : pkt.amount > 0)
    (hdt : pkt.source.hasDeathtouch = true)
    (hrec : pkt.recipient = .permanent c)
    (hid : c.id = some id) :
    g.deathtouchDealtSinceLastSba id = true := by
  unfold deathtouchDealtSinceLastSba
  have hsz : g.events.size = prev.size + 1 := by rw [hevs, Array.size_push]
  have hlast : g.events[g.events.size - 1]'(by omega) = ev := by simp [hevs]
  rw [range_forIn'_zero_done_dt g.events.size (none, ()) _ (by omega) (some true, ())]
  · rfl
  · intro _
    have h0 : g.events[g.events.size - 1 - 0]'(by omega) = ev := hlast
    dsimp only
    rw [h0, hch]
    dsimp only
    split
    · rfl
    · rename_i hnot
      exfalso
      apply hnot
      rw [← Array.any_toList, List.any_eq_true]
      refine ⟨pkt, Array.mem_toList_iff.mpr hpkt, ?_⟩
      simp only [hamt, decide_true, hdt, hrec, hid, Bool.and_self, Bool.true_and]
      change (id == id) = true
      exact objectId_beq_self_deathtouch id

/-- CR 702.2b,d / 704.5h: Appending `GameEvent.damaged turn src target amt combat cause` with
`amt > 0`, `src.hasDeathtouch = true`, and `target.id = some id` sets
`Game.deathtouchDealtSinceLastSba g id = true` (for any `src.zone` and either combat or
noncombat damage). -/
theorem deathtouchDealtSinceLastSba_of_last_damaged_pos (g : Game) (id : ObjectId)
    (prev : Array GameEvent) (turn amt : Nat) (src target : EventObject)
    (combat : Bool) (cause : EventCause)
    (hevs : g.events = prev.push (GameEvent.damaged turn src target amt combat cause))
    (hamt : amt > 0)
    (hdt : src.hasDeathtouch = true)
    (hid : target.id = some id) :
    g.deathtouchDealtSinceLastSba id = true :=
  deathtouchDealtSinceLastSba_of_last_dealt_pos g id prev _
    #[{ source := src, recipient := .permanent target, amount := amt, combat := combat }]
    { source := src, recipient := .permanent target, amount := amt, combat := combat }
    target hevs rfl (by simp) hamt hdt rfl hid

private theorem deathtouchDealtSinceLastSba_push_skip (g g' : Game) (id : ObjectId)
    (ev : GameEvent) (hevs : g'.events = g.events.push ev)
    (hskip :
      match ev.change with
      | .engine .sbaChecked => False
      | .rules (.damage (.dealt pkts)) =>
        ∀ pkt ∈ pkts,
          pkt.amount > 0 → pkt.source.hasDeathtouch = true →
            ∀ c, pkt.recipient = .permanent c → c.id ≠ some id
      | _ => True) :
    g'.deathtouchDealtSinceLastSba id = g.deathtouchDealtSinceLastSba id := by
  unfold deathtouchDealtSinceLastSba
  have hsz : g'.events.size = g.events.size + 1 := by rw [hevs, Array.size_push]
  have hrew : ∀ (n : Nat) (hn : n = g.events.size + 1)
      (f : (i : Nat) → i ∈ [:n] → Option Bool × Unit → Id (ForInStep (Option Bool × Unit)))
      (f' : (i : Nat) → i ∈ [:g.events.size] → Option Bool × Unit →
        Id (ForInStep (Option Bool × Unit))),
      (∀ hmem : 0 ∈ [:n], f 0 hmem (none, ()) = pure (.yield (none, ()))) →
      (∀ (j : Nat) (h1 : j + 1 ∈ [:n]) (h2 : j ∈ [:g.events.size]) (b : Option Bool × Unit),
        f (j + 1) h1 b = f' j h2 b) →
      forIn' [:n] (none, ()) f = forIn' [:g.events.size] (none, ()) f' := by
    intro n hn f f' h0 hsh
    subst hn
    exact range_forIn'_succ_yield_dt g.events.size (none, ()) f f' h0 hsh
  rw [hrew g'.events.size hsz]
  · intro _
    dsimp only
    have h0 : g'.events[g'.events.size - 1 - 0]'(by omega) = ev := by simp [hevs]
    rw [h0]
    cases hch : ev.change with
    | engine ec =>
      cases ec with
      | sbaChecked => rw [hch] at hskip; exact False.elim hskip
      | _ => rfl
    | rules rc =>
      cases rc with
      | damage dc =>
        cases dc with
        | dealt pkts =>
          rw [hch] at hskip
          dsimp only at hskip ⊢
          split
          · rename_i hany
            exfalso
            rw [← Array.any_toList, List.any_eq_true] at hany
            rcases hany with ⟨pkt, hpktMem, hcond⟩
            simp only [Bool.and_eq_true, decide_eq_true_eq] at hcond
            rcases hcond with ⟨⟨hamt, hdt⟩, hrec⟩
            cases hr : pkt.recipient with
            | permanent c =>
              rw [hr] at hrec
              dsimp only at hrec
              have hcid : c.id = some id := by
                cases hco : c.id with
                | none => rw [hco] at hrec; exact Bool.noConfusion hrec
                | some cid =>
                  rw [hco] at hrec
                  exact congrArg some ((objectId_beq_iff_deathtouch cid id).mp hrec)
              exact hskip pkt (Array.mem_toList_iff.mp hpktMem) hamt hdt c hr hcid
            | player _ => rw [hr] at hrec; exact Bool.noConfusion hrec
            | battle _ => rw [hr] at hrec; exact Bool.noConfusion hrec
          · rfl
        | _ => rfl
      | _ => rfl
  · intro j h1 h2 _
    dsimp only
    have hj : j < g.events.size := h2.upper
    have hget : g'.events[g'.events.size - 1 - (j + 1)]'(by omega) =
        g.events[g.events.size - 1 - j]'(by omega) := by
      have hidx : g'.events.size - 1 - (j + 1) = g.events.size - 1 - j := by omega
      have hlt : g.events.size - 1 - j < g.events.size := by omega
      calc g'.events[g'.events.size - 1 - (j + 1)]'(by omega)
          = g'.events[g.events.size - 1 - j]'(by omega) := by simp only [hidx]
        _ = (g.events.push ev)[g.events.size - 1 - j]'(by rw [Array.size_push]; omega) := by
            simp only [hevs]
        _ = g.events[g.events.size - 1 - j]'hlt := Array.getElem_push_lt hlt
    rw [hget]

/-- CR 120.8 / 702.2b: Recording `0` damage from any source (even one with deathtouch) leaves
`Game.deathtouchDealtSinceLastSba` unchanged. -/
theorem deathtouchDealtSinceLastSba_push_zero_damage_eq (g g' : Game) (id : ObjectId)
    (turn : Nat) (src target : EventObject) (combat : Bool) (cause : EventCause)
    (hevs : g'.events = g.events.push (GameEvent.damaged turn src target 0 combat cause)) :
    g'.deathtouchDealtSinceLastSba id = g.deathtouchDealtSinceLastSba id := by
  apply deathtouchDealtSinceLastSba_push_skip g g' id _ hevs
  intro pkt hpkt hamt
  rw [← Array.mem_toList_iff] at hpkt
  change pkt ∈ [{ source := src, recipient := .permanent target, amount := 0, combat := combat }] at hpkt
  rw [List.mem_singleton] at hpkt
  subst hpkt
  dsimp only at hamt
  omega

/-- CR 702.2b: Recording a damage-dealt batch where every packet's source lacks deathtouch leaves
`Game.deathtouchDealtSinceLastSba` unchanged. -/
theorem deathtouchDealtSinceLastSba_push_non_deathtouch_eq (g g' : Game) (id : ObjectId)
    (ev : GameEvent) (pkts : Array DamagePacket)
    (hevs : g'.events = g.events.push ev)
    (hch : ev.change = .rules (.damage (.dealt pkts)))
    (hnoDt : ∀ pkt ∈ pkts, pkt.source.hasDeathtouch = false) :
    g'.deathtouchDealtSinceLastSba id = g.deathtouchDealtSinceLastSba id := by
  apply deathtouchDealtSinceLastSba_push_skip g g' id ev hevs
  rw [hch]
  intro pkt hpkt _ hdt
  exact absurd (hdt.symm.trans (hnoDt pkt hpkt)) (by decide)

/-- CR 702.2b: Recording damage dealt to a player (`GameEvent.damagedPlayer`) leaves
`Game.deathtouchDealtSinceLastSba` unchanged for every permanent. -/
theorem deathtouchDealtSinceLastSba_push_damagedPlayer_eq (g g' : Game) (id : ObjectId)
    (turn amt : Nat) (src : EventObject) (p : PlayerId) (combat : Bool) (cause : EventCause)
    (hevs : g'.events = g.events.push (GameEvent.damagedPlayer turn src p amt combat cause)) :
    g'.deathtouchDealtSinceLastSba id = g.deathtouchDealtSinceLastSba id := by
  apply deathtouchDealtSinceLastSba_push_skip g g' id _ hevs
  intro pkt hpkt _ _ c hrec
  rw [← Array.mem_toList_iff] at hpkt
  change pkt ∈ [{ source := src, recipient := .player p, amount := amt, combat := combat }] at hpkt
  rw [List.mem_singleton] at hpkt
  subst hpkt
  exact DamageRecipient.noConfusion hrec

/-- CR 702.2b: Recording damage dealt to a different permanent (`target.id ≠ some id`) leaves
`Game.deathtouchDealtSinceLastSba g id` unchanged. -/
theorem deathtouchDealtSinceLastSba_push_other_permanent_eq (g g' : Game) (id : ObjectId)
    (turn amt : Nat) (src target : EventObject) (combat : Bool) (cause : EventCause)
    (hevs : g'.events = g.events.push (GameEvent.damaged turn src target amt combat cause))
    (hne : target.id ≠ some id) :
    g'.deathtouchDealtSinceLastSba id = g.deathtouchDealtSinceLastSba id := by
  apply deathtouchDealtSinceLastSba_push_skip g g' id _ hevs
  intro pkt hpkt _ _ c hrec
  rw [← Array.mem_toList_iff] at hpkt
  change pkt ∈ [{ source := src, recipient := .permanent target, amount := amt, combat := combat }] at hpkt
  rw [List.mem_singleton] at hpkt
  subst hpkt
  cases hrec
  exact hne

/-- Appending any event that is neither `.engine .sbaChecked` nor `.rules (.damage (.dealt _))`
(such as `GameEvent.damageMarked`, `GameEvent.putCounters`, or `.logMsg`) preserves
`Game.deathtouchDealtSinceLastSba`. -/
theorem deathtouchDealtSinceLastSba_push_other_event_eq (g g' : Game) (id : ObjectId)
    (ev : GameEvent) (hevs : g'.events = g.events.push ev)
    (hnotSba : ev.change ≠ .engine .sbaChecked)
    (hnotDealt : ∀ pkts, ev.change ≠ .rules (.damage (.dealt pkts))) :
    g'.deathtouchDealtSinceLastSba id = g.deathtouchDealtSinceLastSba id := by
  apply deathtouchDealtSinceLastSba_push_skip g g' id ev hevs
  cases hch : ev.change with
  | engine ec =>
    cases ec with
    | sbaChecked => exact absurd hch hnotSba
    | _ => trivial
  | rules rc =>
    cases rc with
    | damage dc =>
      cases dc with
      | dealt pkts => exact absurd hch (hnotDealt pkts)
      | _ => trivial
    | _ => trivial

/-- CR 702.2b / 704.5g–h: Every non-indestructible battlefield creature with positive toughness
that has been dealt damage by a source with deathtouch since the last SBA check is scheduled
for destruction (`verb = some .destroy`) in `SbaCreatureVictimsSpec`—as `.deathtouchDamage`
when marked damage is below toughness, or as `.lethalDamage` when marked damage already meets
or exceeds toughness. -/
theorem SbaCreatureVictimsSpec.deathtouch_destroys_non_indestructible_creature {g : Game}
    {victims : Array SbaGraveyardMove} (hspec : SbaCreatureVictimsSpec g victims)
    (o : GameObject) (hbf : o ∈ g.battlefield)
    (hcr : g.isCreature o = true) (htpos : 0 < g.toughness o)
    (hdt : g.deathtouchDealtSinceLastSba o.id = true)
    (hnoInd : g.hasIndestructible o = false) :
    ∃ m ∈ victims,
      m.objectId = o.id ∧
      (m.sba = .deathtouchDamage ∨ m.sba = .lethalDamage) ∧
      m.verb = some .destroy := by
  by_cases hdmg : o.status.damage > 0 ∧ o.status.damage ≥ g.lethalDamageStat o
  · rcases hspec.lethalDamage_included o hbf hcr htpos hdmg.1 hdmg.2 hnoInd with ⟨m, hm, hid, hsba, hverb⟩
    exact ⟨m, hm, hid, Or.inr hsba, hverb⟩
  · rcases hspec.deathtouchDamage_included o hbf hcr htpos hdmg hdt hnoInd with
      ⟨m, hm, hid, hsba, hverb⟩
    exact ⟨m, hm, hid, Or.inl hsba, hverb⟩

/-- CR 702.2b / 704.5h / 702.12b: Every `.deathtouchDamage` move in a valid SBA creature-victim
list is backed by a non-indestructible positive-toughness battlefield creature `o` with
`g.deathtouchDealtSinceLastSba o.id = true`, non-lethal marked damage, and
`m.verb = some .destroy`. -/
theorem SbaCreatureVictimsSpec.deathtouch_sba_requires_witness {g : Game}
    {victims : Array SbaGraveyardMove} (hspec : SbaCreatureVictimsSpec g victims)
    {m : SbaGraveyardMove} (hm : m ∈ victims) (hsba : m.sba = .deathtouchDamage) :
    ∃ o ∈ g.battlefield,
      o.id = m.objectId ∧ g.isCreature o = true ∧ 0 < g.toughness o ∧
      ¬(o.status.damage > 0 ∧ o.status.damage ≥ g.lethalDamageStat o) ∧
      g.deathtouchDealtSinceLastSba o.id = true ∧
      g.hasIndestructible o = false ∧
      m.verb = some .destroy := by
  rcases hspec.sound m hm with ⟨o, hbf, hid, hcr, hcase⟩
  rcases hcase with ⟨_, hz, _⟩ | ⟨_, _, _, _, hl, _⟩ | ⟨ht, hnodmg, hdt, hind, _, hverb⟩
  · rw [hz] at hsba; exact StateBasedAction.noConfusion hsba
  · rw [hl] at hsba; exact StateBasedAction.noConfusion hsba
  · exact ⟨o, hbf, hid, hcr, ht, hnodmg, hdt, hind, hverb⟩

/-- CR 702.2b / 702.12b / 704.5h (under `Game.DistinctObjectIds`): An indestructible battlefield
creature `o` with positive toughness is exempt from CR 704.5h deathtouch SBA destruction even
when `g.deathtouchDealtSinceLastSba o.id = true`. -/
theorem SbaCreatureVictimsSpec.deathtouch_exempt_of_indestructible {g : Game}
    {victims : Array SbaGraveyardMove} (hspec : SbaCreatureVictimsSpec g victims)
    (hdist : DistinctObjectIds g.objects)
    (o : GameObject) (hbf : o ∈ g.battlefield)
    (htpos : 0 < g.toughness o) (hind : g.hasIndestructible o = true)
    (_hdt : g.deathtouchDealtSinceLastSba o.id = true)
    (hbfSub : ∀ x ∈ g.battlefield, x ∈ g.objects) :
    ∀ m ∈ victims, m.objectId ≠ o.id :=
  hspec.indestructible_creature_excluded_of_distinctIds hdist o hbf htpos hind hbfSub

/-- CR 702.2b / 704.5f: A battlefield creature with toughness `≤ 0` (even if dealt deathtouch
damage) dies via CR 704.5f (`sba = .zeroOrLessToughness`, `verb = some .put`) rather than
CR 704.5h deathtouch destruction (matching CR 702.2b's "toughness greater than 0" clause). -/
theorem SbaCreatureVictimsSpec.deathtouch_zero_toughness_uses_zeroOrLessToughness {g : Game}
    {victims : Array SbaGraveyardMove} (hspec : SbaCreatureVictimsSpec g victims)
    (o : GameObject) (hbf : o ∈ g.battlefield)
    (hcr : g.isCreature o = true) (htle : g.toughness o ≤ 0)
    (_hdt : g.deathtouchDealtSinceLastSba o.id = true) :
    ∃ m ∈ victims,
      m.objectId = o.id ∧ m.sba = .zeroOrLessToughness ∧ m.verb = some .put :=
  hspec.zeroToughness_included o hbf hcr htle

/-- CR 704.5f–h / 702.2b (under `Game.DistinctObjectIds`): A battlefield creature with positive
toughness, marked damage strictly less than toughness, and
`g.deathtouchDealtSinceLastSba o.id = false` is NOT scheduled in SBA `victims`. -/
theorem SbaCreatureVictimsSpec.not_mem_of_no_deathtouch_and_nonlethal {g : Game}
    {victims : Array SbaGraveyardMove} (hspec : SbaCreatureVictimsSpec g victims)
    (hdist : DistinctObjectIds g.objects)
    (o : GameObject) (hbf : o ∈ g.battlefield)
    (htpos : 0 < g.toughness o)
    (hnodmg : ¬(o.status.damage > 0 ∧ o.status.damage ≥ g.lethalDamageStat o))
    (hnoDt : g.deathtouchDealtSinceLastSba o.id = false)
    (hbfSub : ∀ x ∈ g.battlefield, x ∈ g.objects) :
    ∀ m ∈ victims, m.objectId ≠ o.id := by
  intro m hm heq
  rcases hspec.sound m hm with ⟨x, hxbf, hxid, _, hcase⟩
  have hxeq : x = o := by
    rcases Array.mem_iff_getElem.mp (hbfSub x hxbf) with ⟨i, hi, rfl⟩
    rcases Array.mem_iff_getElem.mp (hbfSub o hbf) with ⟨j, hj, rfl⟩
    have hij : i = j := hdist i j hi hj (hxid.trans heq)
    subst hij
    rfl
  subst hxeq
  rcases hcase with ⟨htle, _, _⟩ | ⟨_, hdmgPos, hdmg, _, _, _⟩ | ⟨_, _, hdt, _, _, _⟩
  · omega
  · exact hnodmg ⟨hdmgPos, hdmg⟩
  · exact Bool.noConfusion (hnoDt.symm.trans hdt)

/-- CR 702.2b / 704.3 / 704.5g–h: Direct assumption-guarantee theorem on
`Game.runSingleSbaPassWith`: whenever `runSweep` and `runSweep'` agree on every `victims`
array that includes a destruction move (`verb = some .destroy`, `.deathtouchDamage` or
`.lethalDamage`) for every non-indestructible positive-toughness battlefield creature with
`deathtouchDealtSinceLastSba o.id = true`, `Game.runSingleSbaPassWith` produces the exact same
result under both callbacks. -/
theorem runSingleSbaPassWith_congr_of_deathtouch_victims (g : Game)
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
      (∀ o ∈ g0.battlefield,
        g0.isCreature o = true → 0 < g0.toughness o →
        g0.deathtouchDealtSinceLastSba o.id = true → g0.hasIndestructible o = false →
        ∃ m ∈ victims,
          m.objectId = o.id ∧
          (m.sba = .deathtouchDamage ∨ m.sba = .lethalDamage) ∧
          m.verb = some .destroy) →
      runSweep st victims g0.battlefield pwMoves sagaMoves tokensOutsideBf copiesOutside
        illegalAuras illegalEquips illegalCreatureAtts illegalPlayerAtts legendGroups worldMoves changed =
      runSweep' st victims g0.battlefield pwMoves sagaMoves tokensOutsideBf copiesOutside
        illegalAuras illegalEquips illegalCreatureAtts illegalPlayerAtts legendGroups worldMoves changed) :
    g.runSingleSbaPassWith flushLinkedExile runSweep =
      g.runSingleSbaPassWith flushLinkedExile runSweep' :=
  runSingleSbaPassWith_congr_of_victims_spec g flushLinkedExile runSweep runSweep'
    (fun g0 st victims pwMoves sagaMoves tokensOutsideBf copiesOutside
        illegalAuras illegalEquips illegalCreatureAtts illegalPlayerAtts legendGroups worldMoves changed hspec =>
      hcongr g0 st victims pwMoves sagaMoves tokensOutsideBf copiesOutside
        illegalAuras illegalEquips illegalCreatureAtts illegalPlayerAtts legendGroups worldMoves changed
        (fun o hbf hcr htpos hdt hnoInd =>
          hspec.deathtouch_destroys_non_indestructible_creature o hbf hcr htpos hdt hnoInd))

/-! ### 7. CR 702.2c / CR 510.1c / CR 702.19b / CR 120.4a — Combat Assignment, Trample & Excess Damage -/

/-- CR 702.2c / 702.19b: Once any combat-damage assignment `a ∈ already` from a live source with
`g.hasDeathtouch src = true` assigns a positive amount of damage to `o.id`, `Game.lethalRemaining`
for `o` is `0`—regardless of `o`'s toughness, marked damage, or whether the next assigning
source has deathtouch. -/
theorem lethalRemaining_zero_of_already_deathtouch (g : Game) (o : GameObject)
    (already : Array CreatureCombatAssignment) (fromDeathtouch : Bool)
    (a : CreatureCombatAssignment) (src : GameObject) (amt : Int)
    (ha : a ∈ already)
    (hpair : (o.id, amt) ∈ a.toCreatures)
    (hamt : 0 < amt)
    (hfind : g.findObject? a.source = some src)
    (hdt : g.hasDeathtouch src = true) :
    g.lethalRemaining o already fromDeathtouch = 0 := by
  unfold lethalRemaining
  dsimp only
  split
  · rfl
  · rename_i hnot
    exfalso
    apply hnot
    rw [Bool.or_eq_true]
    right
    rw [← Array.any_toList, List.any_eq_true]
    refine ⟨a, Array.mem_toList_iff.mpr ha, ?_⟩
    rw [Bool.and_eq_true]
    constructor
    · rw [← Array.any_toList, List.any_eq_true]
      refine ⟨(o.id, amt), Array.mem_toList_iff.mpr hpair, ?_⟩
      simp only [objectId_beq_self_deathtouch, Bool.true_and, decide_eq_true_eq]
      omega
    · rw [hfind]
      exact hdt

/-- CR 702.2c / 702.19b: When `o` still has positive remaining toughness and no prior deathtouch
assignment in `already`, an incoming source with deathtouch (`fromDeathtouch = true`) needs
only `1` damage to satisfy `Game.lethalRemaining` (regardless of how large `g.toughness o`
is). -/
theorem lethalRemaining_one_of_fromDeathtouch (g : Game) (o : GameObject)
    (already : Array CreatureCombatAssignment)
    (hpos : 0 < g.lethalDamageStat o - o.status.damage - damageAssignedTo already o.id)
    (hnoDt :
      already.any (fun a =>
        a.toCreatures.any (fun p => p.1 == o.id && decide (p.2 > 0)) &&
          match g.findObject? a.source with
          | some src => g.hasDeathtouch src
          | none => false) = false) :
    g.lethalRemaining o already true = 1 := by
  simpa using lethalRemaining_indestructible_independent g o already true hpos hnoDt

/-- CR 702.2c / 702.19b: For any incoming source with deathtouch (`fromDeathtouch = true`),
`Game.lethalRemaining` is unconditionally at most `1`. -/
theorem lethalRemaining_le_one_of_fromDeathtouch (g : Game) (o : GameObject)
    (already : Array CreatureCombatAssignment) :
    g.lethalRemaining o already true ≤ 1 := by
  unfold lethalRemaining
  dsimp only
  split
  · omega
  · simp

/-- CR 702.2c / 702.19b: Having deathtouch (`fromDeathtouch = true`) never increases
`Game.lethalRemaining` relative to lacking deathtouch (`fromDeathtouch = false`). -/
theorem lethalRemaining_deathtouch_le_without (g : Game) (o : GameObject)
    (already : Array CreatureCombatAssignment) :
    g.lethalRemaining o already true ≤ g.lethalRemaining o already false := by
  unfold lethalRemaining
  dsimp only
  split
  · omega
  · rename_i hnot
    simp only [Bool.or_eq_true, beq_iff_eq, not_or] at hnot
    simp only [↓reduceIte, Bool.false_eq_true]
    have hnonneg : 0 ≤ max (g.lethalDamageStat o - o.status.damage - damageAssignedTo already o.id) 0 :=
      Int.le_max_right _ 0
    have hne0 : max (g.lethalDamageStat o - o.status.damage - damageAssignedTo already o.id) 0 ≠ 0 :=
      hnot.1
    omega

/-- CR 510.1c / 702.19b: When marked and already-assigned damage already cover `o`'s lethal stat,
`Game.lethalRemaining` is `0` regardless of `fromDeathtouch`. -/
theorem lethalRemaining_zero_of_toughness_covered (g : Game) (o : GameObject)
    (already : Array CreatureCombatAssignment) (fromDeathtouch : Bool)
    (hcov : g.lethalDamageStat o - o.status.damage - damageAssignedTo already o.id ≤ 0) :
    g.lethalRemaining o already fromDeathtouch = 0 := by
  unfold lethalRemaining
  dsimp only
  have hmax : max (g.lethalDamageStat o - o.status.damage - damageAssignedTo already o.id) 0 = 0 := by
    omega
  simp [hmax]

/-- CR 702.2c / 702.19b: For a deathtouch attacker (`hasDeathtouch = true`), a single
`Game.trampleAssignStep` assigns at most `1` damage to blocker `b` (never exceeding `1`). -/
theorem trampleAssignStep_deathtouch_amt_le_one (g : Game) (srcId : ObjectId)
    (rem : Int) (toCreatures : Array (ObjectId × Int))
    (already : Array CreatureCombatAssignment) (b : GameObject) :
    ((trampleAssignStep g srcId true (rem, toCreatures, already) b).2.1[toCreatures.size]'(by
      simp [trampleAssignStep])).2 ≤ 1 := by
  unfold trampleAssignStep
  simp only [Array.getElem_push_eq]
  exact Int.le_trans (Int.min_le_right _ _) (lethalRemaining_le_one_of_fromDeathtouch g b already)

/-- CR 702.2c / 702.19b: For a deathtouch attacker (`hasDeathtouch = true`) with `1 ≤ rem`
remaining combat damage and a blocker `b` with positive remaining toughness and no prior
deathtouch assignment in `already`, `Game.trampleAssignStep` assigns exactly `1` damage to `b`
and leaves `rem - 1` remaining for subsequent blockers or the defending player/planeswalker. -/
theorem trampleAssignStep_deathtouch_exact_one (g : Game) (srcId : ObjectId)
    (rem : Int) (toCreatures : Array (ObjectId × Int))
    (already : Array CreatureCombatAssignment) (b : GameObject)
    (hrem : 1 ≤ rem)
    (hpos : 0 < g.lethalDamageStat b - b.status.damage - damageAssignedTo already b.id)
    (hnoDt :
      already.any (fun a =>
        a.toCreatures.any (fun p => p.1 == b.id && decide (p.2 > 0)) &&
          match g.findObject? a.source with
          | some src => g.hasDeathtouch src
          | none => false) = false) :
    trampleAssignStep g srcId true (rem, toCreatures, already) b =
      (rem - 1,
       toCreatures.push (b.id, 1),
       already.push { source := srcId, toCreatures := #[(b.id, 1)] }) := by
  unfold trampleAssignStep
  dsimp only
  rw [lethalRemaining_one_of_fromDeathtouch g b already hpos hnoDt]
  have hmin : min rem 1 = 1 := by omega
  simp [hmin]

private theorem creatureDamageTotal_map_one (bs : Array GameObject) :
    creatureDamageTotal { source := ⟨0⟩, toCreatures := bs.map (fun b => (b.id, (1 : Int))) } =
      Int.ofNat bs.size := by
  unfold creatureDamageTotal
  dsimp only
  rw [← Array.foldl_toList, Array.toList_map, List.foldl_map]
  suffices ∀ (xs : List GameObject) (init : Int),
      xs.foldl (fun acc _ => acc + (1 : Int)) init = init + Int.ofNat xs.length by
    have h := this bs.toList 0
    simpa [Array.length_toList] using h
  intro xs
  induction xs with
  | nil => intro init; simp
  | cons x rest ih =>
    intro init
    simp only [List.foldl_cons, List.length_cons]
    rw [ih (init + 1)]
    change init + 1 + Int.ofNat rest.length = init + (Int.ofNat rest.length + 1)
    omega

/-- CR 702.2c / 510.1c / 702.19b (Trample + Deathtouch): For an attacking creature `src` with
both Trample (`g.hasTrample src = true`) and Deathtouch (`g.hasDeathtouch src = true`), a live
attack destination (`g.hasLiveAttackDestination src = true`), and a nonempty blocker list
`blockers := g.blockersOf src.id` with distinct object IDs, assigning `1` combat damage to each
blocker and `g.combatDamageAmount src - blockers.size` to the defending player/planeswalker is
accepted as legal (`.ok ()`) by `Game.checkCombatAssignment` whenever `asgn ∈ batch` and
`Int.ofNat blockers.size ≤ g.combatDamageAmount src`—regardless of every blocker's toughness. -/
theorem checkCombatAssignment_trample_deathtouch_one_per_blocker_ok (g : Game)
    (src : GameObject) (batch : Array CreatureCombatAssignment)
    (hfind : g.findObject? src.id = some src)
    (hbf : src.isOnBattlefield = true)
    (hatk : src.status.attacking = true)
    (htramp : g.hasTrample src = true)
    (hdt : g.hasDeathtouch src = true)
    (hlive : g.hasLiveAttackDestination src = true)
    (hne : (g.blockersOf src.id).isEmpty = false)
    (hnodup : ((g.blockersOf src.id).toList.map (·.id)).Nodup)
    (hdmg : Int.ofNat (g.blockersOf src.id).size ≤ g.combatDamageAmount src)
    (hmemBatch :
      ({ source := src.id
         toCreatures := (g.blockersOf src.id).map (fun b => (b.id, (1 : Int)))
         toPlayer := g.combatDamageAmount src - Int.ofNat (g.blockersOf src.id).size }
        : CreatureCombatAssignment) ∈ batch) :
    g.checkCombatAssignment
      { source := src.id
        toCreatures := (g.blockersOf src.id).map (fun b => (b.id, (1 : Int)))
        toPlayer := g.combatDamageAmount src - Int.ofNat (g.blockersOf src.id).size }
      true batch = .ok () := by
  let blockers := g.blockersOf src.id
  let asgn : CreatureCombatAssignment :=
    { source := src.id
      toCreatures := blockers.map (fun b => (b.id, (1 : Int)))
      toPlayer := g.combatDamageAmount src - Int.ofNat blockers.size }
  rw [checkCombatAssignment_ok_iff]
  refine ⟨src, hfind, hbf, ?_, ?_, ?_, ?_, ?_⟩
  · dsimp only
    omega
  · intro entry hentry
    rw [← Array.mem_toList_iff, Array.toList_map, List.mem_map] at hentry
    rcases hentry with ⟨_, _, rfl⟩
    omega
  · change ((blockers.map (fun b => (b.id, (1 : Int)))).toList.map Prod.fst).Nodup
    rw [Array.toList_map, List.map_map]
    exact hnodup
  · intro entry hentry
    rw [← Array.mem_toList_iff, Array.toList_map, List.mem_map] at hentry
    rcases hentry with ⟨b, hbMem, rfl⟩
    exact ⟨b, Array.mem_toList_iff.mp hbMem, rfl⟩
  · simp only [↓reduceIte, legalCombatDamageRecipients, hatk, hne, hlive, Bool.not_true,
      Bool.false_eq_true, true_and]
    have htot : creatureDamageTotal asgn = Int.ofNat blockers.size :=
      creatureDamageTotal_map_one blockers
    refine ⟨by change creatureDamageTotal asgn + (g.combatDamageAmount src - Int.ofNat blockers.size) =
          g.combatDamageAmount src; omega, ?_⟩
    intro _
    refine Or.inr ⟨htramp, fun b hb => ?_⟩
    have hpair : (b.id, (1 : Int)) ∈ asgn.toCreatures := by
      rw [← Array.mem_toList_iff, Array.toList_map, List.mem_map]
      exact ⟨b, Array.mem_toList_iff.mpr hb, rfl⟩
    have hzero : g.lethalRemaining b batch false = 0 :=
      lethalRemaining_zero_of_already_deathtouch g b batch false asgn src 1
        hmemBatch hpair (by omega) hfind hdt
    omega

/-- CR 702.2c / 702.19b: For a single blocker `b` with positive remaining toughness and no prior
deathtouch assignment in `already`, `Game.defaultCombatAssignment` for a Trample + Deathtouch
attacker with `1 ≤ g.combatDamageAmount src` and a live attack destination assigns `1` damage
to `b` and `g.combatDamageAmount src - 1` to the defending player/planeswalker (regardless of
`b`'s toughness). -/
theorem defaultCombatAssignment_deathtouch_trample_single_blocker (g : Game)
    (src b : GameObject) (already : Array CreatureCombatAssignment)
    (hblk : g.blockersOf src.id = #[b])
    (htramp : g.hasTrample src = true)
    (hdt : g.hasDeathtouch src = true)
    (hlive : g.hasLiveAttackDestination src = true)
    (hdmg : 1 ≤ g.combatDamageAmount src)
    (hpos : 0 < g.lethalDamageStat b - b.status.damage - damageAssignedTo already b.id)
    (hnoDt :
      already.any (fun a =>
        a.toCreatures.any (fun p => p.1 == b.id && decide (p.2 > 0)) &&
          match g.findObject? a.source with
          | some s => g.hasDeathtouch s
          | none => false) = false) :
    g.defaultCombatAssignment src true already =
      { source := src.id
        toCreatures := #[(b.id, 1)]
        toPlayer := g.combatDamageAmount src - 1 } := by
  have hfold :
      #[b].foldl (trampleAssignStep g src.id true) (g.combatDamageAmount src, #[], already) =
        (g.combatDamageAmount src - 1,
         #[(b.id, 1)],
         already.push { source := src.id, toCreatures := #[(b.id, 1)] }) := by
    rw [← Array.foldl_toList]
    change [b].foldl (trampleAssignStep g src.id true) (g.combatDamageAmount src, #[], already) = _
    simp only [List.foldl_cons, List.foldl_nil]
    exact trampleAssignStep_deathtouch_exact_one g src.id (g.combatDamageAmount src) #[] already b
      hdmg hpos hnoDt
  unfold defaultCombatAssignment
  simp only [↓reduceIte, hblk, htramp, hdt, hlive]
  have hpos1 : 0 < (#[b] : Array GameObject).size := by simp
  simp only [hpos1, ↓reduceDIte, hfold]

/-- CR 120.4a / 702.2c: For a non-planeswalker creature that has already been dealt deathtouch
damage since the last SBA check (`g.deathtouchDealtSinceLastSba o.id = true`),
`Game.lethalDamageThreshold` is `0` (all additional damage is excess damage). -/
theorem lethalDamageThreshold_zero_of_deathtouchDealt_nonPW (g : Game) (o : GameObject)
    (deathtouch : Bool)
    (hcr : g.isCreature o = true) (hnpw : g.isPlaneswalker o = false)
    (hdt : g.deathtouchDealtSinceLastSba o.id = true) :
    g.lethalDamageThreshold o deathtouch = 0 := by
  unfold lethalDamageThreshold
  simp [hcr, hnpw, hdt]

/-- CR 120.4a / 702.2c: For any non-planeswalker creature, an incoming source with deathtouch
(`deathtouch = true`) has `Game.lethalDamageThreshold o true ≤ 1`. -/
theorem lethalDamageThreshold_deathtouch_le_one_nonPW (g : Game) (o : GameObject)
    (hnpw : g.isPlaneswalker o = false) :
    g.lethalDamageThreshold o true ≤ 1 := by
  unfold lethalDamageThreshold
  simp only [hnpw, Bool.false_eq_true, ↓reduceIte, Nat.max_def]
  cases g.isCreature o with
  | false => simp
  | true =>
    simp only [↓reduceIte]
    cases g.deathtouchDealtSinceLastSba o.id with
    | true => simp
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte, Nat.min_def]
      generalize (g.lethalDamageStat o - o.status.damage).toNat = rem
      by_cases h1 : rem ≤ 1
      · simp only [h1, ↓reduceIte]
        split <;> omega
      · simp only [h1, ↓reduceIte]
        split <;> omega

/-- CR 120.4a / 702.2c: For a non-planeswalker creature with remaining lethal stat
(`o.status.damage < g.lethalDamageStat o`) and no prior deathtouch damage since the last SBA check,
`Game.lethalDamageThreshold o true = 1` (regardless of how large `g.lethalDamageStat o` is). -/
theorem lethalDamageThreshold_deathtouch_one_nonPW (g : Game) (o : GameObject)
    (hcr : g.isCreature o = true) (hnpw : g.isPlaneswalker o = false)
    (hrem : o.status.damage < g.lethalDamageStat o)
    (hndt : g.deathtouchDealtSinceLastSba o.id = false) :
    g.lethalDamageThreshold o true = 1 := by
  rw [lethalDamageThreshold_creature_nonPW g o true hcr hnpw hndt]
  dsimp only
  simp only [↓reduceIte, Nat.min_def]
  have hpos : 1 ≤ (g.lethalDamageStat o - o.status.damage).toNat := by omega
  generalize (g.lethalDamageStat o - o.status.damage).toNat = rem at hpos ⊢
  by_cases h1 : rem ≤ 1 <;> simp [h1] <;> omega

/-- CR 120.4a / 702.2c: Having deathtouch (`deathtouch = true`) never increases
`Game.lethalDamageThreshold` relative to `deathtouch = false`. -/
theorem lethalDamageThreshold_deathtouch_le_without (g : Game) (o : GameObject) :
    g.lethalDamageThreshold o true ≤ g.lethalDamageThreshold o false := by
  have hmax : ∀ a b c : Nat, a ≤ b → Nat.max a c ≤ Nat.max b c := by
    intro a b c h
    simp only [Nat.max_def]
    split <;> split <;> omega
  have hmin : ∀ a : Nat, Nat.min a 1 ≤ a := by
    intro a
    simp only [Nat.min_def]
    split <;> omega
  unfold lethalDamageThreshold
  dsimp only
  apply hmax
  cases g.isCreature o with
  | false => exact Nat.le_refl 0
  | true =>
    simp only [↓reduceIte]
    cases g.deathtouchDealtSinceLastSba o.id with
    | true => exact Nat.le_refl 0
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte]
      exact hmin _

/-- CR 120.4a / 702.2c: For a permanent that is both a creature and a planeswalker,
`Game.lethalDamageThreshold o true` is the maximum of the deathtouch-capped creature threshold
and its loyalty counters (deathtouch does not lower planeswalker loyalty lethal damage). -/
theorem lethalDamageThreshold_creature_planeswalker_deathtouch (g : Game) (o : GameObject)
    (hcr : g.isCreature o = true) (hpw : g.isPlaneswalker o = true) :
    g.lethalDamageThreshold o true =
      Nat.max
        (if g.deathtouchDealtSinceLastSba o.id then 0
         else Nat.min (g.lethalDamageStat o - o.status.damage).toNat 1)
        o.status.loyaltyCounters := by
  unfold lethalDamageThreshold
  simp [hcr, hpw]

end Game
end Mtg.Engine
