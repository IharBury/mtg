import Mtg.Engine.Game.Layers.Layer56
import Mtg.Engine.Proofs.RulesSimpleKeywordLayer6

/-!
# CR 702.8 Flash AST, Printed Timing & Layer-6 Proofs (`Mtg.Engine.Proofs.RulesFlashLayer6`)

Non-precompiled Tier-B kernel-checked formal proof suite covering the `Mtg.Engine.GameCore`-tier
subrules of **CR 702.8 (Flash)** (`Game/Layers/Layer56.lean` +
`Proofs/LayersLayer6Agreement.lean`, completely off `Mtg.Engine.Game` and `Mtg.Engine.CardPrint`):

- **CR 702.8a** (static ability AST, canonical name, `SimpleKeyword.ofName?`,
  `KeywordAbility.ofSimpleName?`, tag matching, empty `KeywordAbility.expand`, zero expanded
  triggers, Layer-3 text-change invariance, and `EventObject.hasSimpleKeyword ... .flash` LKI
  consistency)
- **CR 702.8b** (redundancy of multiple instances: `isCumulative = false`,
  `KeywordAbility.add`/`merge`/`mergeAll` deduplication, `countSimple ... .flash ≤ 1`, and
  `currentKeywords_flash_count_le_one` / `currentKeywords_flash_count`)
- **CR 122.1b** (absence of flash keyword counters)
- **CR 702.8a / 304.1 / 307.1** (printed `CardDef.hasInstantSpeed` and `CardDef.hasSorcerySpeed`)
- **CR 702.8a / 101.2 / 113.6 / 113.7a / 305.7 / 613.1a,c,f / 702.178b / 708.2a** (multi-zone
  scope in `keywordFunctionsInZone`, `resolveProtectionKeywords`, `baseKeywordsWithCounters`,
  `hasFlash_lkiSnapshot`, `mkLayer6InitState`, `applyLayer6Removal` / `applyLayer6Entry` /
  `finalizeLayer6State` / `evalLayer6Aux`, and `evalLayer6Fast` vs. `evalLayer6` agreement).

Re-exported by `Mtg.Engine.Proofs.RulesFlash`, which adds runtime `Game.timingAllowsCast`,
land-play restrictions, CR 702.62a suspend, and global cast-lock theorems.
-/

namespace Mtg.Engine

/-! ### Private `BEq` & Array Helpers for `Keyword.flash` -/

/-! ### 1. CR 702.8a — Static Ability AST, Canonical Name, Tag Matching, Expansion & Layer 3 -/

namespace SimpleKeyword

/-- CR 702.8a: Canonical Oracle text name of `SimpleKeyword.flash`. -/
theorem flash_oracleName : SimpleKeyword.flash.oracleName = "flash" := rfl

/-- CR 702.8a: `SimpleKeyword.flash` belongs to `SimpleKeyword.all`. -/
theorem flash_mem_all : SimpleKeyword.flash ∈ SimpleKeyword.all :=
  SimpleKeyword.mem_all .flash

/-- CR 702.8a: `SimpleKeyword.ofName?` parses `"flash"` to `some .flash`. -/
theorem flash_ofName? : SimpleKeyword.ofName? "flash" = some .flash := by
  unfold SimpleKeyword.ofName?
  have htr : "flash".trimAscii.copy = "flash" :=
    trimAscii_copy_eq_self_of_ends_non_ws "flash" (by decide) (by decide)
  have hlow : "flash".map Char.toLower = "flash" :=
    String.toList_inj.mp (by rw [String.toList_map]; decide)
  rw [htr, hlow]
  rfl

/-- CR 702.8a: `SimpleKeyword.ofName?` parses capitalized Oracle text `"Flash"` to
`some .flash`. -/
theorem flash_ofName?_title : SimpleKeyword.ofName? "Flash" = some .flash := by
  unfold SimpleKeyword.ofName?
  have htr : "Flash".trimAscii.copy = "Flash" :=
    trimAscii_copy_eq_self_of_ends_non_ws "Flash" (by decide) (by decide)
  have hlow : "Flash".map Char.toLower = "flash" :=
    String.toList_inj.mp (by rw [String.toList_map]; decide)
  rw [htr, hlow]
  rfl

/-- CR 702.8b: Multiple instances of flash on the same object are redundant
(`SimpleKeyword.isCumulative = false`). -/
theorem flash_not_cumulative : SimpleKeyword.flash.isCumulative = false := rfl

end SimpleKeyword

namespace HasTextChange

/-- CR 612.2 / 613.1c / 702.8a: Layer-3 text-changing effects leave `Keyword.flash`
unchanged. -/
theorem applyTextChanges_flash (tcs : Array TextChange) :
    HasTextChange.applyTextChanges tcs Keyword.flash = Keyword.flash :=
  applyTextChanges_simple .flash tcs

end HasTextChange

namespace KeywordAbility

/-- CR 702.8a: `KeywordAbility.ofSimpleName?` parses `"flash"` to `some Keyword.flash`. -/
theorem ofSimpleName?_flash :
    KeywordAbility.ofSimpleName? "flash" = some Keyword.flash := by
  unfold KeywordAbility.ofSimpleName?
  have htr : "flash".trimAscii.copy = "flash" :=
    trimAscii_copy_eq_self_of_ends_non_ws "flash" (by decide) (by decide)
  have hlow : "flash".map Char.toLower = "flash" :=
    String.toList_inj.mp (by rw [String.toList_map]; decide)
  rw [htr, hlow]
  dsimp only
  rw [SimpleKeyword.flash_ofName?]
  rfl

/-- CR 702.8a: `KeywordAbility.ofSimpleName?` parses capitalized Oracle text `"Flash"` to
`some Keyword.flash`. -/
theorem ofSimpleName?_flash_title :
    KeywordAbility.ofSimpleName? "Flash" = some Keyword.flash := by
  unfold KeywordAbility.ofSimpleName?
  have htr : "Flash".trimAscii.copy = "Flash" :=
    trimAscii_copy_eq_self_of_ends_non_ws "Flash" (by decide) (by decide)
  have hlow : "Flash".map Char.toLower = "flash" :=
    String.toList_inj.mp (by rw [String.toList_map]; decide)
  rw [htr, hlow]
  dsimp only
  rw [SimpleKeyword.flash_ofName?]
  rfl

/-- CR 702.8a: `Keyword.flash` matches the simple keyword tag `.simple sk` if and only if
`sk = .flash`. -/
theorem matchesTag_flash_simple_iff (sk : SimpleKeyword) :
    Keyword.flash.matchesTag (.simple sk) = true ↔ sk = .flash :=
  matchesTag_simple_simple_iff .flash sk

/-- CR 702.8a: `Keyword.flash` never matches any parameterized keyword tag. -/
theorem matchesTag_flash_param (pt : ParamKeywordTag) :
    Keyword.flash.matchesTag (.param pt) = false :=
  matchesTag_simple_param .flash (by decide) pt

/-- CR 702.8a: Flash is a direct static ability with an empty `KeywordAbility.expand`
(no expanded triggered, static, activated, special-action, or spell-instruction abilities). -/
theorem expand_flash_empty :
    KeywordAbility.expand Keyword.flash = ExpandedKeyword.empty := rfl

/-- CR 612.2 / 613.1c / 702.8a: Layer-3 text-changing effects neither add nor remove flash
from any keyword array. -/
theorem hasFlash_applyTextChanges (tcs : Array TextChange) (ks : Array KeywordAbility) :
    KeywordAbility.hasFlash (HasTextChange.applyTextChanges tcs ks) =
      KeywordAbility.hasFlash ks :=
  hasSimple_applyTextChanges .flash tcs ks

/-- CR 612.2 / 613.1c / 702.8a: Layer-3 text-changing effects preserve the exact number of
flash instances in any keyword array. -/
theorem countSimple_applyTextChanges_flash (tcs : Array TextChange)
    (ks : Array KeywordAbility) :
    KeywordAbility.countSimple (HasTextChange.applyTextChanges tcs ks) .flash =
      KeywordAbility.countSimple ks .flash :=
  countSimple_applyTextChanges .flash tcs ks

/-! ### 2. CR 702.8b — Redundancy & Deduplication of Multiple Flash Instances -/

/-- CR 702.8b: Multiple instances of flash on the same object are redundant. -/
theorem flash_not_cumulative : Keyword.flash.isCumulative = false := rfl

/-- `KeywordAbility.hasFlash ks = true` if and only if `Keyword.flash ∈ ks`. -/
theorem hasFlash_iff_mem (ks : Array KeywordAbility) :
    KeywordAbility.hasFlash ks = true ↔ Keyword.flash ∈ ks :=
  hasSimple_iff_mem .flash ks

/-- `0 < KeywordAbility.countSimple ks .flash` if and only if
`KeywordAbility.hasFlash ks = true`. -/
theorem countSimple_flash_pos_iff (ks : Array KeywordAbility) :
    0 < KeywordAbility.countSimple ks .flash ↔ KeywordAbility.hasFlash ks = true :=
  countSimple_pos_iff .flash ks

/-- CR 702.8b: Adding `Keyword.flash` to a keyword array that already has flash is a no-op. -/
theorem add_flash_of_hasFlash {ks : Array KeywordAbility}
    (h : KeywordAbility.hasFlash ks = true) :
    KeywordAbility.add ks Keyword.flash = ks :=
  add_simple_of_hasSimple .flash rfl h

/-- Adding `Keyword.flash` guarantees `hasFlash = true`. -/
theorem add_flash_hasFlash (ks : Array KeywordAbility) :
    KeywordAbility.hasFlash (KeywordAbility.add ks Keyword.flash) = true :=
  add_simple_hasSimple .flash rfl ks

/-- Adding any keyword `k` yields `hasFlash = true` iff `ks` already had flash or
`k = Keyword.flash`. -/
theorem add_hasFlash_iff (ks : Array KeywordAbility) (k : KeywordAbility) :
    KeywordAbility.hasFlash (KeywordAbility.add ks k) = true ↔
      KeywordAbility.hasFlash ks = true ∨ k = Keyword.flash :=
  add_hasSimple_iff .flash ks k

/-- CR 702.8b: Merging two flash instances deduplicates to a single instance. -/
theorem merge_flash_dup :
    KeywordAbility.merge #[Keyword.flash] #[Keyword.flash] = #[Keyword.flash] :=
  merge_simple_dup .flash rfl

/-- CR 702.8b: Merging `#[Keyword.flash]` into an array that already has flash is a no-op. -/
theorem merge_flash_of_hasFlash {ks : Array KeywordAbility}
    (h : KeywordAbility.hasFlash ks = true) :
    KeywordAbility.merge ks #[Keyword.flash] = ks :=
  merge_simple_of_hasSimple .flash rfl h

/-- Merging two keyword arrays has flash iff either input array has flash. -/
theorem merge_hasFlash_iff (a b : Array KeywordAbility) :
    KeywordAbility.hasFlash (KeywordAbility.merge a b) = true ↔
      KeywordAbility.hasFlash a = true ∨ KeywordAbility.hasFlash b = true :=
  merge_hasSimple_iff .flash a b

/-- CR 702.8b: Adding `Keyword.flash` to an array with at most one flash instance produces
exactly one flash instance (never two). -/
theorem countSimple_add_flash_of_le_one {ks : Array KeywordAbility}
    (hle : KeywordAbility.countSimple ks .flash ≤ 1) :
    KeywordAbility.countSimple (KeywordAbility.add ks Keyword.flash) .flash = 1 :=
  countSimple_add_simple_of_le_one .flash rfl hle

/-- CR 702.8b: Adding any keyword `k` to an array with at most one flash instance preserves
`countSimple ... .flash ≤ 1`. -/
theorem countSimple_add_flash_le_one (ks : Array KeywordAbility) (k : KeywordAbility)
    (hle : KeywordAbility.countSimple ks .flash ≤ 1) :
    KeywordAbility.countSimple (KeywordAbility.add ks k) .flash ≤ 1 :=
  countSimple_add_le_one .flash rfl ks k hle

/-- CR 702.8b: Merging any keyword array `b` (even containing repeated flash entries) into an
array `a` with at most one flash instance never exceeds one flash instance. -/
theorem countSimple_merge_flash_le_one (a b : Array KeywordAbility)
    (hle : KeywordAbility.countSimple a .flash ≤ 1) :
    KeywordAbility.countSimple (KeywordAbility.merge a b) .flash ≤ 1 :=
  countSimple_merge_le_one .flash rfl a b hle

/-- `KeywordAbility.mergeAll kss` has flash iff some input array in `kss` has flash. -/
theorem mergeAll_hasFlash_iff (kss : Array (Array KeywordAbility)) :
    KeywordAbility.hasFlash (KeywordAbility.mergeAll kss) = true ↔
      ∃ ks ∈ kss, KeywordAbility.hasFlash ks = true :=
  mergeAll_hasSimple_iff .flash kss

/-- CR 702.8b: `KeywordAbility.mergeAll kss` unconditionally contains at most one
`Keyword.flash` instance, regardless of how many flash entries appear across `kss`. -/
theorem countSimple_mergeAll_flash_le_one (kss : Array (Array KeywordAbility)) :
    KeywordAbility.countSimple (KeywordAbility.mergeAll kss) .flash ≤ 1 :=
  countSimple_mergeAll_le_one .flash rfl kss

end KeywordAbility

namespace EventObject

/-- CR 702.8a / 113.7a: `EventObject.hasSimpleKeyword o .flash` agrees with
`KeywordAbility.hasFlash` on the snapshot's recorded `keywords` array. -/
theorem hasSimpleKeyword_flash_eq_hasFlash (o : EventObject) :
    o.hasSimpleKeyword .flash = KeywordAbility.hasFlash o.keywords := rfl

/-- CR 702.8a / 113.7a: `EventObject.hasSimpleKeyword o .flash = true` if and only if
`Keyword.flash ∈ o.keywords`. -/
theorem hasSimpleKeyword_flash_iff_mem (o : EventObject) :
    o.hasSimpleKeyword .flash = true ↔ Keyword.flash ∈ o.keywords :=
  KeywordAbility.hasFlash_iff_mem o.keywords

end EventObject

/-! ### 3. CR 122.1b — No Flash Keyword Counter Exists -/

namespace CounterKind

/-- CR 122.1b: None of the CR 122.1b keyword counters grants `Keyword.flash`. -/
theorem grantedKeyword?_ne_flash (k : CounterKind) :
    k.grantedKeyword? ≠ some Keyword.flash :=
  CounterKind.grantedKeyword?_ne_of_not_counterGranted k Keyword.flash rfl

end CounterKind

/-! ### 4. Printed `CardDef` Timing (`CardDef.hasInstantSpeed` / `CardDef.hasSorcerySpeed`) -/

namespace CardDef

/-- CR 702.8a / 304.1: `CardDef.hasInstantSpeed c = true` iff `c` is an instant or has
printed `Keyword.flash`. -/
theorem hasInstantSpeed_iff (c : CardDef) :
    c.hasInstantSpeed = true ↔ c.isInstant = true ∨ KeywordAbility.hasFlash c.keywords = true := by
  simp [hasInstantSpeed]

/-- CR 702.8a: Any `CardDef` with printed `Keyword.flash` has `hasInstantSpeed = true`. -/
theorem hasInstantSpeed_of_flash (c : CardDef)
    (hflash : KeywordAbility.hasFlash c.keywords = true) :
    c.hasInstantSpeed = true :=
  (hasInstantSpeed_iff c).mpr (Or.inr hflash)

/-- CR 304.1: Any instant `CardDef` has `hasInstantSpeed = true`. -/
theorem hasInstantSpeed_of_instant (c : CardDef) (hinst : c.isInstant = true) :
    c.hasInstantSpeed = true :=
  (hasInstantSpeed_iff c).mpr (Or.inl hinst)

/-- CR 702.8a / 304.1: A `CardDef` with printed `Keyword.flash` matches an instant's
`hasInstantSpeed`. -/
theorem hasInstantSpeed_flash_eq_instant (c inst : CardDef)
    (hflash : KeywordAbility.hasFlash c.keywords = true)
    (hinst : inst.isInstant = true) :
    c.hasInstantSpeed = inst.hasInstantSpeed := by
  rw [hasInstantSpeed_of_flash c hflash, hasInstantSpeed_of_instant inst hinst]

/-- CR 702.8a / 302.1 / 307.1: `CardDef.hasSorcerySpeed c = true` iff `c` is neither an
instant, nor a land, nor has printed `Keyword.flash`. -/
theorem hasSorcerySpeed_iff (c : CardDef) :
    c.hasSorcerySpeed = true ↔
      c.isInstant = false ∧ c.isLand = false ∧ KeywordAbility.hasFlash c.keywords = false := by
  unfold hasSorcerySpeed
  simp only [Bool.and_eq_true, Bool.not_eq_true', and_assoc]

/-- CR 702.8a: Printed `Keyword.flash` clears `CardDef.hasSorcerySpeed`. -/
theorem hasSorcerySpeed_false_of_flash (c : CardDef)
    (hflash : KeywordAbility.hasFlash c.keywords = true) :
    c.hasSorcerySpeed = false := by
  unfold hasSorcerySpeed
  simp [hflash]

end CardDef

namespace Game

/-- CR 122.1b / 702.8a: Keyword counters on `o` never grant `Keyword.flash`. -/
theorem keywordCounterAbilities_hasFlash_false (o : GameObject) :
    KeywordAbility.hasFlash (keywordCounterAbilities o) = false :=
  keywordCounterAbilities_hasSimple_false .flash
    CounterKind.grantedKeyword?_ne_flash o

/-- CR 122.1b / 702.8b: `keywordCounterAbilities o` always contains zero `Keyword.flash`
instances. -/
theorem keywordCounterAbilities_flash_count_zero (o : GameObject) :
    KeywordAbility.countSimple (keywordCounterAbilities o) .flash = 0 :=
  keywordCounterAbilities_countSimple_zero .flash
    CounterKind.grantedKeyword?_ne_flash o

/-! ### 5. CR 702.8a / 113.6 Zone Scope, CR 113.7a LKI, CR 305.7, CR 708.2a & CR 613.1f Layer 6 -/

/-- CR 702.8a / 113.6b,e / 702.178b: `keywordFunctionsInZone` enables `Keyword.flash` in every
castable zone (`isCastableZoneKind`: `.hand`, `.graveyard`, `.exile`, `.command`, `.library`,
`.stack`) as well as `.battlefield` (the general battlefield-zone default), and returns
`false` in `.ante` and `.outside`. -/
theorem keywordFunctionsInZone_flash_iff (zk : ZoneKind) :
    keywordFunctionsInZone zk Keyword.flash = true ↔
      zk = .battlefield ∨ isCastableZoneKind zk = true := by
  cases zk <;> decide

/-- CR 702.8a / 113.6b,e: `Keyword.flash` functions in every zone from which a card or spell
could be played (`isCastableZoneKind zk = true`). -/
theorem keywordFunctionsInZone_flash_of_isCastableZoneKind (zk : ZoneKind)
    (hcast : isCastableZoneKind zk = true) :
    keywordFunctionsInZone zk Keyword.flash = true :=
  (keywordFunctionsInZone_flash_iff zk).mpr (Or.inr hcast)

/-- CR 702.8a / 113.6b,e: `Keyword.flash` functions in `.hand`. -/
theorem keywordFunctionsInZone_flash_hand :
    keywordFunctionsInZone .hand Keyword.flash = true := rfl

/-- CR 702.8a / 113.6b,e: `Keyword.flash` functions in `.graveyard`. -/
theorem keywordFunctionsInZone_flash_graveyard :
    keywordFunctionsInZone .graveyard Keyword.flash = true := rfl

/-- CR 702.8a / 113.6b,e: `Keyword.flash` functions in `.exile`. -/
theorem keywordFunctionsInZone_flash_exile :
    keywordFunctionsInZone .exile Keyword.flash = true := rfl

/-- CR 702.8a / 113.6b,e: `Keyword.flash` functions in `.command`. -/
theorem keywordFunctionsInZone_flash_command :
    keywordFunctionsInZone .command Keyword.flash = true := rfl

/-- CR 702.8a / 113.6b,e: `Keyword.flash` functions in `.library`. -/
theorem keywordFunctionsInZone_flash_library :
    keywordFunctionsInZone .library Keyword.flash = true := rfl

/-- CR 702.8a / 113.6b,e: `Keyword.flash` functions on `.stack`. -/
theorem keywordFunctionsInZone_flash_stack :
    keywordFunctionsInZone .stack Keyword.flash = true := rfl

/-- CR 113.6 / 702.178b: `keywordFunctionsInZone` returns `true` for `Keyword.flash` on
`.battlefield`. -/
theorem keywordFunctionsInZone_flash_battlefield :
    keywordFunctionsInZone .battlefield Keyword.flash = true := rfl

/-- CR 702.8a / 113.6b,e / 702.178b: `Keyword.flash` does not function in non-castable zones
(`.ante` and `.outside`). -/
theorem keywordFunctionsInZone_flash_nonCastable_offBattlefield (zk : ZoneKind)
    (hbf : zk ≠ .battlefield) (hnc : isCastableZoneKind zk = false) :
    keywordFunctionsInZone zk Keyword.flash = false := by
  cases zk with
  | battlefield => exact absurd rfl hbf
  | hand | graveyard | exile | command | library | stack => exact Bool.noConfusion hnc
  | ante | outside => rfl

/-- CR 702.8a: Any multiplicity of `Keyword.flash` expands to zero triggered abilities in
`expandedKeywordTriggers`. -/
theorem expandedKeywordTriggers_flash_replicate (n : Nat) :
    expandedKeywordTriggers (Array.replicate n Keyword.flash) = #[] :=
  expandedKeywordTriggers_replicate_empty (KeywordAbility.simple .flash) rfl n

/-- Resolving source-bound protection/hexproof keywords never adds or removes
`Keyword.flash`. -/
theorem resolveProtectionKeywords_hasFlash (src : GameObject)
    (ks : Array KeywordAbility) (dropUnchosen : Bool) (cmdId? : Option ColorSet := none) :
    KeywordAbility.hasFlash (resolveProtectionKeywords src ks dropUnchosen cmdId?) =
      KeywordAbility.hasFlash ks :=
  resolveProtectionKeywords_hasSimple .flash src ks dropUnchosen cmdId?

/-- Resolving source-bound protection/hexproof keywords preserves the exact count of
`Keyword.flash`. -/
theorem resolveProtectionKeywords_countSimple_flash (src : GameObject)
    (ks : Array KeywordAbility) (dropUnchosen : Bool) (cmdId? : Option ColorSet := none) :
    KeywordAbility.countSimple (resolveProtectionKeywords src ks dropUnchosen cmdId?)
        .flash =
      KeywordAbility.countSimple ks .flash :=
  resolveProtectionKeywords_countSimple .flash src ks dropUnchosen cmdId?

/-- CR 113.7a / 702.8a: On an LKI snapshot, `baseKeywordsWithCounters` preserves the
snapshot's recorded flash status. -/
theorem baseKeywordsWithCounters_lki_hasFlash (g : Game) (o : GameObject)
    (hlki : o.isLkiSnapshot = true) :
    KeywordAbility.hasFlash (g.baseKeywordsWithCounters o) =
      KeywordAbility.hasFlash o.printed.keywords :=
  baseKeywordsWithCounters_lki_hasSimple .flash g o hlki

/-- CR 708.2a / 122.1b / 702.8a: A face-down masked non-LKI object has no flash in
`baseKeywordsWithCounters` (printed abilities are masked and no keyword counter grants
flash). -/
theorem baseKeywordsWithCounters_faceDown_hasFlash (g : Game) (o : GameObject)
    (hlki : o.isLkiSnapshot = false) (hfd : isFaceDownMasked o = true) :
    KeywordAbility.hasFlash (g.baseKeywordsWithCounters o) = false :=
  baseKeywordsWithCounters_faceDown_hasSimple_false .flash
    CounterKind.grantedKeyword?_ne_flash g o hlki hfd

/-- CR 613.1a / 613.1c / 122.1b / 702.8a: A face-up non-LKI object has flash in
`baseKeywordsWithCounters` iff its Layer-1 copy-evaluated base card has flash (regardless of
Layer-3 text changes or keyword counters). -/
theorem baseKeywordsWithCounters_faceUp_hasFlash (g : Game) (o : GameObject)
    (hlki : o.isLkiSnapshot = false) (hfd : isFaceDownMasked o = false) :
    KeywordAbility.hasFlash (g.baseKeywordsWithCounters o) =
      KeywordAbility.hasFlash (g.baseCard o).keywords :=
  baseKeywordsWithCounters_faceUp_hasSimple_noCounter .flash
    CounterKind.grantedKeyword?_ne_flash g o hlki hfd

/-- CR 113.7a / 702.8a: On an LKI snapshot, `Game.hasFlash` evaluates directly to
`KeywordAbility.hasFlash o.printed.keywords`. -/
theorem hasFlash_lkiSnapshot (g : Game) (o : GameObject)
    (hlki : o.isLkiSnapshot = true) :
    g.hasFlash o = KeywordAbility.hasFlash o.printed.keywords :=
  hasSimpleKeyword_lkiSnapshot .flash g o hlki

/-- CR 613.1f / 702.8a: `"loses all abilities"` (`AbilityRemoval.all`) removes flash. -/
theorem applyLayer6Removal_all_hasFlash (trackKw isOnBf : Bool) (st : Layer6State) :
    KeywordAbility.hasFlash (applyLayer6Removal trackKw isOnBf .all st).kw = false :=
  applyLayer6Removal_all_hasSimple .flash trackKw isOnBf st

/-- CR 613.1f / 702.8a: `"loses indestructible"` leaves flash untouched. -/
theorem applyLayer6Removal_loseIndestructible_hasFlash (trackKw isOnBf : Bool)
    (st : Layer6State) :
    KeywordAbility.hasFlash (applyLayer6Removal trackKw isOnBf .loseIndestructible st).kw =
      KeywordAbility.hasFlash st.kw :=
  applyLayer6Removal_loseIndestructible_hasSimple .flash (by decide) trackKw isOnBf st

/-- CR 613.1f / 702.8a: `"loses [keywords]"` removes flash when `Keyword.flash ∈ ks`. -/
theorem applyLayer6Removal_loseFlash_hasFlash (isOnBf : Bool)
    (ks : Array KeywordAbility) (st : Layer6State) (hmem : Keyword.flash ∈ ks) :
    KeywordAbility.hasFlash (applyLayer6Removal true isOnBf (.loseKeywords ks) st).kw = false :=
  applyLayer6Removal_loseSimple_hasSimple .flash isOnBf ks st hmem

/-- CR 613.1f / 702.8a: `"loses [keywords]"` leaves flash untouched when
`Keyword.flash ∉ ks`. -/
theorem applyLayer6Removal_loseKeywords_preserves_flash (trackKw isOnBf : Bool)
    (ks : Array KeywordAbility) (st : Layer6State) (hnot : Keyword.flash ∉ ks) :
    KeywordAbility.hasFlash (applyLayer6Removal trackKw isOnBf (.loseKeywords ks) st).kw =
      KeywordAbility.hasFlash st.kw :=
  applyLayer6Removal_loseKeywords_preserves_simple .flash trackKw isOnBf ks st hnot

/-- CR 613.1f / 702.8b: Layer-6 ability removals never increase the count of flash instances. -/
theorem applyLayer6Removal_countSimple_flash_le (trackKw isOnBf : Bool)
    (rem : AbilityRemoval) (st : Layer6State) :
    KeywordAbility.countSimple (applyLayer6Removal trackKw isOnBf rem st).kw .flash ≤
      KeywordAbility.countSimple st.kw .flash :=
  applyLayer6Removal_countSimple_le .flash trackKw isOnBf rem st

/-- CR 613.1f / 702.8a: Any Layer-6 entry whose `addKw` contains flash grants flash to the
resulting `Layer6State` (across `.keywords`, `.statics`, and `.full` modes with
`trackKw = true`). -/
theorem applyLayer6Entry_hasFlash_of_addFlash (mode : Layer6Mode) (isOnBf : Bool)
    (tsOf : Layer6UnifiedEntry → Nat × Nat) (cur : Layer6State) (e : Layer6UnifiedEntry)
    (hadd : KeywordAbility.hasFlash e.addKw = true) :
    KeywordAbility.hasFlash (applyLayer6Entry mode true isOnBf tsOf cur e).kw = true :=
  applyLayer6Entry_hasSimple_of_addSimple .flash mode isOnBf tsOf cur e hadd

/-- CR 613.1f / 702.8b: Applying any Layer-6 entry preserves the single-instance flash bound
`countSimple ... .flash ≤ 1`. -/
theorem applyLayer6Entry_countSimple_flash_le_one (mode : Layer6Mode)
    (trackKw isOnBf : Bool) (tsOf : Layer6UnifiedEntry → Nat × Nat) (cur : Layer6State)
    (e : Layer6UnifiedEntry)
    (hle : KeywordAbility.countSimple cur.kw .flash ≤ 1) :
    KeywordAbility.countSimple (applyLayer6Entry mode trackKw isOnBf tsOf cur e).kw .flash ≤ 1 :=
  applyLayer6Entry_countSimple_le_one .flash rfl mode trackKw isOnBf tsOf cur e hle

/-- CR 613.1f / 702.8a: `evalLayer6Fast` and `evalLayer6` agree on
`KeywordAbility.hasFlash`. -/
theorem evalLayer6Fast_hasFlash_eq_evalLayer6 (g : Game) (o : GameObject) :
    KeywordAbility.hasFlash (g.evalLayer6Fast o).kw =
      KeywordAbility.hasFlash (g.evalLayer6 o).kw :=
  congrArg KeywordAbility.hasFlash (g.evalLayer6Fast_kw o)

/-- CR 708.2a / 305.7 / 613.1f: When an object is face-down masked or stripped by a Layer-4
basic-land-type change, `mkLayer6InitState` starts with no printed flash. -/
theorem mkLayer6InitState_masked_hasFlash (mode : Layer6Mode) (trackKw : Bool)
    (o : GameObject) (bc : CardDef) (oTcs : Array TextChange)
    (intrinsicLandMana : Array ActivatedAbility) (mappedOwnStatics : Array StaticAbility)
    (initBaseTs : Nat × Nat) :
    KeywordAbility.hasFlash
      (mkLayer6InitState mode trackKw o bc oTcs intrinsicLandMana mappedOwnStatics
        true initBaseTs).kw = false :=
  mkLayer6InitState_masked_hasSimple .flash mode trackKw o bc oTcs intrinsicLandMana mappedOwnStatics initBaseTs

/-- CR 613.1f / 702.8b: `mkLayer6InitState` produces at most as many flash instances as the
evaluated base card's printed `keywords`. -/
theorem mkLayer6InitState_countSimple_flash_le (mode : Layer6Mode) (trackKw : Bool)
    (o : GameObject) (bc : CardDef) (oTcs : Array TextChange)
    (intrinsicLandMana : Array ActivatedAbility) (mappedOwnStatics : Array StaticAbility)
    (isMaskedOrStripped : Bool) (initBaseTs : Nat × Nat) :
    KeywordAbility.countSimple
      (mkLayer6InitState mode trackKw o bc oTcs intrinsicLandMana mappedOwnStatics
        isMaskedOrStripped initBaseTs).kw .flash ≤
      KeywordAbility.countSimple bc.keywords .flash :=
  mkLayer6InitState_countSimple_le .flash mode trackKw o bc oTcs intrinsicLandMana mappedOwnStatics isMaskedOrStripped initBaseTs

/-- CR 613.1f / 101.2 / 702.8b: `finalizeLayer6State` (including CR 101.2 `cantHaveKeywords`
filtering) never increases the count of flash instances. -/
theorem finalizeLayer6State_countSimple_flash_le (g : Game) (mode : Layer6Mode)
    (trackKw : Bool) (o : GameObject) (bc : CardDef) (oTcs : Array TextChange)
    (intrinsicLandMana : Array ActivatedAbility)
    (peerStaticsOf? : Option (GameObject → Array StaticAbility))
    (st : Layer6State) :
    KeywordAbility.countSimple
      (finalizeLayer6State g mode trackKw o bc oTcs intrinsicLandMana peerStaticsOf? st).kw
      .flash ≤
      KeywordAbility.countSimple st.kw .flash :=
  finalizeLayer6State_countSimple_le .flash g mode trackKw o bc oTcs intrinsicLandMana peerStaticsOf? st

/-- CR 613.1f / 702.8b: The Layer-6 dependency/timestamp fixpoint loop `evalLayer6Loop`
preserves `countSimple ... .flash ≤ 1` across arbitrary numbers of grants, counters, and
removals. -/
theorem evalLayer6Loop_countSimple_flash_le_one (mode : Layer6Mode)
    (trackKw isOnBf : Bool) (tsOf : Layer6UnifiedEntry → Nat × Nat)
    (entryApplies : Layer6State → Layer6UnifiedEntry → Bool)
    (fuel : Nat) (rem : Array Layer6UnifiedEntry) (cur : Layer6State)
    (hle : KeywordAbility.countSimple cur.kw .flash ≤ 1) :
    KeywordAbility.countSimple
      (evalLayer6Loop entryApplies (applyLayer6Entry mode trackKw isOnBf tsOf) fuel rem cur).kw
      .flash ≤ 1 :=
  evalLayer6Loop_countSimple_le_one .flash rfl mode trackKw isOnBf tsOf entryApplies fuel rem cur hle

/-- CR 613.1f / 702.8b: `runLayer6Entries` preserves `countSimple ... .flash ≤ 1` whenever
`initState` has at most one flash instance and `finalize` does not increase flash count. -/
theorem runLayer6Entries_countSimple_flash_le_one (needStaticsTs : Bool)
    (mode : Layer6Mode) (trackKw isOnBf : Bool) (oObjTs : Unit → Nat × Nat)
    (mkResolveTs : (Nat × Nat) → L6TsSource → Nat × Nat)
    (entryApplies : Layer6State → Layer6UnifiedEntry → Bool)
    (finalize : Layer6State → Layer6State)
    (hfin : ∀ s, KeywordAbility.countSimple (finalize s).kw .flash ≤
      KeywordAbility.countSimple s.kw .flash)
    (pending : Array (L6TsSource × Layer6UnifiedEntry)) (initState : Layer6State)
    (hle : KeywordAbility.countSimple initState.kw .flash ≤ 1) :
    KeywordAbility.countSimple
      (runLayer6Entries needStaticsTs mode trackKw isOnBf oObjTs mkResolveTs entryApplies
        finalize pending initState).kw .flash ≤ 1 :=
  runLayer6Entries_countSimple_le_one .flash rfl needStaticsTs mode trackKw isOnBf oObjTs mkResolveTs entryApplies finalize hfin pending initState hle

/-- CR 613.1f / 702.8b: Full Layer-6 evaluation (`evalLayer6Aux`) produces at most one flash
instance on any object whose base card (or LKI snapshot) has at most one printed flash
instance (`hle`), regardless of Auras, Equipment, static abilities, or continuous effects
in `g`. -/
theorem evalLayer6Aux_countSimple_flash_le_one (g : Game) (needStaticsTs : Bool)
    (mode : Layer6Mode) (fuel : Nat) (o : GameObject)
    (hle : KeywordAbility.countSimple
      (if o.isLkiSnapshot then o.printed.keywords else (g.baseCard o).keywords)
      .flash ≤ 1) :
    KeywordAbility.countSimple (evalLayer6Aux g needStaticsTs mode fuel o).kw .flash ≤ 1 :=
  evalLayer6Aux_countSimple_le_one .flash rfl g needStaticsTs mode fuel o hle

/-- CR 702.8b / 613.1f: `Game.evalLayer6Fast g o` contains at most one `Keyword.flash`
instance whenever `o`'s base card (or LKI snapshot) has at most one printed flash instance
(`hle`). -/
theorem evalLayer6Fast_flash_count_le_one (g : Game) (o : GameObject)
    (hle : KeywordAbility.countSimple
      (if o.isLkiSnapshot then o.printed.keywords else (g.baseCard o).keywords)
      .flash ≤ 1) :
    KeywordAbility.countSimple (g.evalLayer6Fast o).kw .flash ≤ 1 :=
  evalLayer6Fast_countSimple_le_one .flash rfl g o hle

/-- CR 702.8b / 613.1f: `Game.evalLayer6 g o` contains at most one `Keyword.flash` instance
whenever `o`'s base card (or LKI snapshot) has at most one printed flash instance (`hle`). -/
theorem evalLayer6_flash_count_le_one (g : Game) (o : GameObject)
    (hle : KeywordAbility.countSimple
      (if o.isLkiSnapshot then o.printed.keywords else (g.baseCard o).keywords)
      .flash ≤ 1) :
    KeywordAbility.countSimple (g.evalLayer6 o).kw .flash ≤ 1 :=
  evalLayer6_countSimple_le_one .flash rfl g o hle

/-- CR 702.8b / 613.1f: `Game.currentKeywords g o` contains at most one `Keyword.flash`
instance whenever `o`'s base card (or LKI snapshot) has at most one printed flash instance
(`hle`). -/
theorem currentKeywords_flash_count_le_one (g : Game) (o : GameObject)
    (hle : KeywordAbility.countSimple
      (if o.isLkiSnapshot then o.printed.keywords else (g.baseCard o).keywords)
      .flash ≤ 1) :
    KeywordAbility.countSimple (g.currentKeywords o) .flash ≤ 1 :=
  currentKeywords_countSimple_le_one .flash rfl g o hle

/-- CR 702.8b / 613.1f: Exact flash instance count in `Game.currentKeywords g o` (`1` if
`g.hasFlash o = true` and `0` if `g.hasFlash o = false`) whenever `o`'s base card (or LKI
snapshot) has at most one printed flash instance (`hle`). -/
theorem currentKeywords_flash_count (g : Game) (o : GameObject)
    (hle : KeywordAbility.countSimple
      (if o.isLkiSnapshot then o.printed.keywords else (g.baseCard o).keywords)
      .flash ≤ 1) :
    KeywordAbility.countSimple (g.currentKeywords o) .flash =
      if g.hasFlash o then 1 else 0 :=
  currentKeywords_countSimple .flash rfl g o hle

end Game
end Mtg.Engine
