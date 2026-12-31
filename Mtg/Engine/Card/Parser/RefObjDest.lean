import Mtg.Engine.Card.Parser.RefObjCore
import Mtg.Engine.Card.Parser.ExprCondition
import Mtg.Engine.Card.Parser.KeywordGrammar
import Mtg.Engine.Card.Parser.TokenEmblemGrammar

/-!
# Stage-4b-ii-b Destination Zone, Move-Modifier & Play-Permission Grammar (`RefObjDest`)

Compositional parsers for `DestZoneSpec`, `MoveMods`, and `GrantPlayPermSpec`
(`parseDestZoneWithMods?`, `parseGrantPlayPermClause?`), compiling in parallel
with `RefObjValue` above `RefObjCore`.
-/

namespace Mtg.Engine.Parser

open Mtg.Engine
open Mtg.Engine.OracleNorm

/-! ### `DestZoneSpec`, `MoveMods`, `MoveChoiceSpec` & `GrantPlayPermSpec` Parsers -/

private inductive DestModPeelResult where
  | peeled (s : String) (mods : MoveMods)
  | stopped
  | unmatched

@[noinline] private def peelOneDestModComplex? (sl : LowerSlice) (mods : MoveMods) :
    DestModPeelResult := Id.run do
  if let some b := (sl.dropSuffixLow? ", then shuffle").orElse (fun _ => sl.dropSuffixLow? " then shuffle") then
    return .peeled b { mods with shuffleAfter := true }
  else if let some b := sl.dropSuffixLow? " with no abilities" then
    return .peeled b { mods with enterLoseAllAbilities := true }
  else if let some (b, predefStr) := sl.splitLastLow? " as a " then
    if let some pw := dropSuffixCI? predefStr " token" then
      if let some pt := parsePredefinedTokenWord? pw then
        return .peeled b { mods with enterAsPredefined? := some pt }
    return .stopped
  else if let some (b, tyModStr) := sl.splitLastLow? " as " then
    let (core0, isAdd) : String × Bool :=
      match dropSuffixCI? tyModStr " in addition to its other types" with
      | some c => (c, true)
      | none => (tyModStr, false)
    let core := ((dropPrefixCI? core0 "a ").orElse fun _ => dropPrefixCI? core0 "an ") |>.getD core0
    let mut tys : Array CardType := #[]
    let mut subs : Array CardSubtype := #[]
    let mut ok := true
    for w in splitWordsRaw core do
      if let some t := CardType.ofOracle? (lower w) then tys := tys.push t
      else if let some sb := CardSubtype.ofOracle? w then subs := subs.push sb
      else ok := false
    if ok && (!tys.isEmpty || !subs.isEmpty) then
      return .peeled b { mods with enterTypeMod? := some { mode := if isAdd then .add else .set, types := tys, subtypes := subs } }
    return .stopped
  else if let some (lhsIf, ifPredPart) := sl.splitLastLow? " on it if it's " then
    if let some np := parseNounPhrase ifPredPart then
      let mut cursor := lhsIf
      let mut suffixAcc := ""
      while true do
        match splitLastUnquotedCI? cursor " with " with
        | none => break
        | some (b, tail) =>
          let ctrPart0 := if suffixAcc.isEmpty then tail else tail ++ " with " ++ suffixAcc
          let ctrClean := ctrPart0.replace " additional " " "
          let parsedIfCtr? : Option (CounterKind × ValueExpr) :=
            (parseCounterSpec? ctrClean).orElse fun _ => Id.run do
              let cNoWord := ((dropSuffixCI? ctrClean " counters").orElse fun _ => dropSuffixCI? ctrClean " counter") |>.getD ""
              if cNoWord.isEmpty then return none
              let cws := splitWordsRaw cNoWord
              if cws.size < 2 then return none
              for kLen in #[1, 2] do
                if cws.size > kLen then
                  let kWords := (cws.extract (cws.size - kLen) cws.size).toList.map lower
                  if let some (k, consumed) := CounterKind.ofPrefix kWords then
                    if consumed == kLen then
                      let cntStr := String.intercalate " " (cws.extract 0 (cws.size - kLen)).toList
                      if let some v := parseValueExpr cntStr then
                        return some (k, v)
              return none
          if let some (k, v) := parsedIfCtr? then
            return .peeled b { mods with enterCountersIf := #[(np.filter.pred, k, v)] ++ mods.enterCountersIf }
          else
            cursor := b
            suffixAcc := ctrPart0
    return .stopped
  else if let some (b, after) := sl.splitLastLow? " with " then
    let ctrClean0 :=
      (dropSuffixCI? after " on it").orElse (fun _ =>
      (dropSuffixCI? after " on them").orElse (fun _ => some after)) |>.getD after
    let ctrClean := ctrClean0.replace " additional " " "
    if let some fewerRest := dropPrefixCI? ctrClean "one fewer " then
      let kCore := ((dropSuffixCI? fewerRest " counters").orElse fun _ => dropSuffixCI? fewerRest " counter") |>.getD fewerRest
      let kWords := (splitWordsRaw kCore).toList.map lower
      if let some (k, consumed) := CounterKind.ofPrefix kWords then
        if consumed == kWords.length then
          return .peeled b { mods with enterCounters := mods.enterCounters.push (k, .binary .sub (.counterCount (some k) .this) (.const 1)) }
    if let some (k, v) := parseCounterSpec? ctrClean then
      return .peeled b { mods with enterCounters := mods.enterCounters.push (k, v) }
    else if (lower ctrClean).contains " and " then
      let cParts := (splitTopLevelList ctrClean).filterMap parseCounterSpec?
      if cParts.size >= 2 then
        return .peeled b { mods with enterCounters := mods.enterCounters ++ cParts }
      else if let some kws := parseKeywordList? ctrClean0 then
        return .peeled b { mods with enterKeywords := mods.enterKeywords ++ kws }
    else if let some kws := parseKeywordList? ctrClean0 then
      return .peeled b { mods with enterKeywords := mods.enterKeywords ++ kws }
    return .stopped
  else
    return .unmatched

@[noinline] private def peelOneDestModFlag? (ctx : DiscourseCtx) (sl : LowerSlice) (mods : MoveMods) :
    Option (String × MoveMods × DiscourseCtx) := Id.run do
  if let some (b, atkWhoStr0) := (sl.splitLastLow? " tapped and attacking ").orElse
      (fun _ => sl.splitLastLow? ", tapped and attacking ") then
    let atkWhoStr := (dropSuffixCI? atkWhoStr0 " or a planeswalker they control").getD atkWhoStr0
    if let some (atkWho, ctx1) := parsePlayerWithCtx ctx atkWhoStr then
      return some (b, { mods with tapped := true, attacking := true, attackingPlayer? := some atkWho }, ctx1)
  if let some b := (sl.dropSuffixLow? " tapped and attacking").orElse (fun _ => sl.dropSuffixLow? ", tapped and attacking") then
    return some (b, { mods with tapped := true, attacking := true }, ctx)
  else if let some b := (sl.dropSuffixLow? " tapped and transformed").orElse
      (fun _ => (sl.dropSuffixLow? ", tapped and transformed").orElse
      (fun _ => (sl.dropSuffixLow? " tapped and converted").orElse
      (fun _ => sl.dropSuffixLow? ", tapped and converted"))) then
    return some (b, { mods with tapped := true, enterTransformed := true }, ctx)
  else if let some b := (sl.dropSuffixLow? " face down and tapped").orElse
      (fun _ => (sl.dropSuffixLow? ", face down and tapped").orElse
      (fun _ => (sl.dropSuffixLow? " tapped and face down").orElse
      (fun _ => sl.dropSuffixLow? ", tapped and face down"))) then
    return some (b, { mods with enterFaceDown := true, tapped := true }, ctx)
  else if let some b := (sl.dropSuffixLow? " tapped").orElse (fun _ => sl.dropSuffixLow? ", tapped") then
    return some (b, { mods with tapped := true }, ctx)
  else if let some b := (sl.dropSuffixLow? " and attacking").orElse
      (fun _ => (sl.dropSuffixLow? " attacking").orElse (fun _ => sl.dropSuffixLow? ", attacking")) then
    return some (b, { mods with attacking := true }, ctx)
  else if let some b := (sl.dropSuffixLow? " transformed").orElse (fun _ => sl.dropSuffixLow? " converted") then
    return some (b, { mods with enterTransformed := true }, ctx)
  else if let some b := sl.dropSuffixLow? " face up or face down" then
    return some (b, { mods with mayEnterFaceDown := true }, ctx)
  else if let some b := sl.dropSuffixLow? " face down and look at it" then
    return some (b, { mods with enterFaceDown := true, controllerMayLookAt := true }, ctx)
  else if let some b := sl.dropSuffixLow? " face down" then
    return some (b, { mods with enterFaceDown := true }, ctx)
  else if let some b := sl.dropSuffixLow? " goaded" then
    return some (b, { mods with goaded := true }, ctx)
  else if let some b := sl.dropSuffixLow? " assimilated" then
    return some (b, { mods with assimilateOnEnter := true }, ctx)
  else if let some b := sl.dropSuffixLow? " linked to this permanent" then
    return some (b, { mods with linkToSource := true }, ctx)
  else
    return none

private def battlefieldUnderPrefixes : Array (String × Bool × Bool × Bool × Bool) := #[
  ("onto the battlefield tapped and transformed under ", true, false, true, false),
  ("to the battlefield tapped and transformed under ", true, false, true, false),
  ("onto the battlefield tapped and converted under ", true, false, true, false),
  ("to the battlefield tapped and converted under ", true, false, true, false),
  ("onto the battlefield transformed under ", false, false, true, false),
  ("to the battlefield transformed under ", false, false, true, false),
  ("onto the battlefield converted under ", false, false, true, false),
  ("to the battlefield converted under ", false, false, true, false),
  ("onto the battlefield face down under ", false, false, false, true),
  ("to the battlefield face down under ", false, false, false, true),
  ("onto the battlefield tapped and attacking under ", true, true, false, false),
  ("to the battlefield tapped and attacking under ", true, true, false, false),
  ("onto the battlefield tapped under ", true, false, false, false),
  ("to the battlefield tapped under ", true, false, false, false),
  ("onto the battlefield under ", false, false, false, false),
  ("to the battlefield under ", false, false, false, false)
]

@[noinline] private def matchBattlefieldUnderPrefix? (sl : LowerSlice) :
    Option (String × Bool × Bool × Bool × Bool) := Id.run do
  for (pfx, midTap, midAtk, midXform, midFD) in battlefieldUnderPrefixes do
    if let some rest := sl.dropPrefixLow? pfx then
      return some (rest, midTap, midAtk, midXform, midFD)
  return none

/-- Parse a destination-zone phrase and trailing entry/move modifiers
(`"onto the battlefield [under your/its owner's/its controller's control] [tapped] [and attacking] [transformed/converted] [with N <k> counter(s) on it] [with haste] [with no abilities] [as <type> in addition to its other types] [as a Food token]"`,
`"into your hand"`, `"to its owner's hand"`, `"into exile [linked to this permanent]"`,
`"on top of your library"`, `"on the bottom of its owner's library [in a random order]"`, etc.). -/
def parseDestZoneWithMods? (ctx : DiscourseCtx) (raw : String) :
    Option (DestZoneSpec × MoveMods × DiscourseCtx) := Id.run do
  -- Strip reminder `"(front face up)"` (`Galian Beast`, `Esper Terra`)
  let mut s := (cleanClause raw).replace " (front face up)" "" |>.replace "(front face up)" "" |>.trimAscii.copy
  let mut mods : MoveMods := {}
  let mut ctx' := ctx

  -- Iteratively peel trailing entry/move modifiers
  let mut progress := true
  while progress do
    progress := false
    let sl := LowerSlice.of s
    match peelOneDestModComplex? sl mods with
    | .peeled s1 m1 =>
      s := s1; mods := m1; progress := true
    | .stopped => pure ()
    | .unmatched =>
      if let some (s1, m1, c1) := peelOneDestModFlag? ctx' sl mods then
        s := s1; mods := m1; ctx' := c1; progress := true
    if !progress then
      if let some (b, hostStr) := sl.splitLastLow? " attached to " then
        if let some (hostP, c2) := parsePlayerWithCtx ctx' hostStr then
          mods := { mods with attachToPlayer? := some hostP }; ctx' := c2; s := b; progress := true
        else if let some (hostObj, c2) := parseObjWithCtx ctx' hostStr then
          mods := { mods with attachTo? := some hostObj }; ctx' := c2; s := b; progress := true
      else if let some (b, atkStr) := sl.splitLastLow? " blocking " then
        if let some (atkObj, c2) := parseObjWithCtx ctx' atkStr then
          mods := { mods with blocking? := some atkObj }; ctx' := c2; s := b; progress := true

  let sl := LowerSlice.of s
  let low := sl.low
  -- Battlefield (also handling `"to/onto the battlefield tapped [and attacking] [transformed/converted] under ... control"`)
  if low == "onto the battlefield" || low == "to the battlefield" then
    return some (.battlefield .controller, mods, ctx')
  if let some (ctrlRest, midTap, midAtk, midXform, midFD) := matchBattlefieldUnderPrefix? sl then
    mods := { mods with tapped := mods.tapped || midTap, attacking := mods.attacking || midAtk, enterTransformed := mods.enterTransformed || midXform, enterFaceDown := mods.enterFaceDown || midFD }
    let ctrlCore := (dropSuffixCI? ctrlRest " control").getD ctrlRest
    let cl := lower ctrlCore
    if cl == "your" then
      return some (.battlefield .controller, mods, ctx')
    else if cl == "its owner's" || cl == "their owners'" || cl == "their owner's" ||
        cl == "the control of that card's owner" || cl == "the control of its owner" ||
        cl == "the control of their owners" then
      return some (.battlefield .owner, mods, ctx')
    else if cl == "its controller's" || cl == "their controllers'" || cl == "their controller's" then
      let obj := ctx'.lastSubject?.getD (if ctx'.isTrigger then .triggerSubject else .this)
      return some (.battlefield (.player (.controllerOf obj)), mods, ctx')
    else if cl == "an opponent's" || cl == "an opponent of your choice's" then
      return some (.battlefield (.player (.chosenBy .you (.exact 1) .opponent)), mods, ctx')
    else if let some (p, c2) := parsePossessivePlayerWithCtx ctx' ctrlCore then
      return some (.battlefield (.player p), mods, c2)
    return none

  -- Hand
  if low == "into your hand" || low == "to your hand" then
    return some (.hand .controller, mods, ctx')
  if low == "to its owner's hand" || low == "into its owner's hand" ||
      low == "to their owners' hands" || low == "into their owners' hands" ||
      low == "to their owner's hand" then
    return some (.hand .owner, mods, ctx')
  if let some hRest := (sl.dropPrefixLow? "into ").orElse (fun _ => sl.dropPrefixLow? "to ") then
    if let some whoStr := (dropSuffixCI? hRest " hand").orElse (fun _ => dropSuffixCI? hRest " hands") then
      if let some (p, c2) := parsePossessivePlayerWithCtx ctx' whoStr then
        return some (.hand (.player p), mods, c2)

  -- Graveyard / Exile
  if low == "into your graveyard" || low == "into its owner's graveyard" ||
      low == "to its owner's graveyard" ||
      low == "into their owners' graveyards" || low == "to your graveyard" ||
      low == "into a graveyard" || low == "into the graveyard" || low == "into their graveyard" then
    return some (.graveyard, mods, ctx')
  if low == "into exile" || low == "to exile" || low == "exile" then
    return some (.exile, mods, ctx')

  -- Library (top / bottom / bottom random / offset / shuffle)
  if low.contains "library" || low.contains "libraries" || low == "on top" ||
      sl.startsWithLow "second from the top" || sl.startsWithLow "third from the top" ||
      sl.startsWithLow "fourth from the top" || sl.startsWithLow "fifth from the top" then
    if low == "on top" then
      return some (.library .owner .top false, mods, ctx')
    let whose : DestOwnerSpec :=
      if low.contains "your library" || low.contains "its owner's library" ||
          low.contains "their owners' libraries" || low.contains "their owner's library" ||
          low.contains "their library" then .owner
      else .owner
    let orBot := low.contains "or on the bottom" || low.contains "or bottom"
    if low.contains "second from the top" then
      return some (.library whose (.fromTop (.const 1)) orBot, mods, ctx')
    if low.contains "third from the top" then
      return some (.library whose (.fromTop (.const 2)) orBot, mods, ctx')
    if low.contains "fourth from the top" then
      return some (.library whose (.fromTop (.const 3)) orBot, mods, ctx')
    if low.contains "fifth from the top" then
      return some (.library whose (.fromTop (.const 4)) orBot, mods, ctx')
    if low.contains "top or bottom" || (low.contains "on top" && orBot) then
      let isYourChoice := low.contains "your choice of"
      return some (.library whose .top (!isYourChoice) isYourChoice, mods, ctx')
    if sl.startsWithLow "on top of " || sl.startsWithLow "to the top of " then
      return some (.library whose .top false, mods, ctx')
    if sl.startsWithLow "on the bottom of " || sl.startsWithLow "to the bottom of " then
      let pos : LibraryPosSpec :=
        if low.contains "random order" then .bottomRandom else .bottom
      return some (.library whose pos false, mods, ctx')
    if sl.startsWithLow "into " && low.contains "library" then
      return some (.library whose .shuffledIn false, { mods with shuffleAfter := false }, ctx')

  return none

private structure GrantPlayPeelState where
  spec : GrantPlayPermSpec := { duration := .untilEndOfTurn, landsAllowed := false }
  hasDur : Bool := false
  endOfNextTurnOwnerRaw? : Option String := none
  nextStepOwnerRaw? : Option (String × Step) := none

@[noinline] private def peelGrantPlayLeadingAndRiders (raw : String) : String × GrantPlayPeelState := Id.run do
  -- Strip reminder `"(front face up)"` (`Galian Beast`, `Esper Terra`)
  let mut s := (cleanClause raw).replace " (front face up)" "" |>.replace "(front face up)" "" |>.trimAscii.copy
  let mut st : GrantPlayPeelState := {}

  -- Peel `" if its mana value is odd/even"` (`Yennett, Cryptic Sovereign`)
  if let some b := dropSuffixCI? s " if its mana value is odd" then
    st := { st with spec := { st.spec with filter? := some (.statParity .manaValue .odd) } }; s := b
  else if let some b := dropSuffixCI? s " if its mana value is even" then
    st := { st with spec := { st.spec with filter? := some (.statParity .manaValue .even) } }; s := b

  -- Peel `" as an adventure"` (`Hildibrand Manderville`)
  if let some b := dropSuffixCI? s " as an adventure" then
    st := { st with spec := { st.spec with asAdventureOnly := true } }; s := b
  else if let some (a, b) := splitFirstUnquotedCI? s " as an adventure " then
    st := { st with spec := { st.spec with asAdventureOnly := true } }; s := (a ++ " " ++ b).trimAscii.copy
  -- Peel `" (with flashback)"` / `" with flashback"` / `" (with harmonize)"` / `" with harmonize"`
  if let some b := (dropSuffixCI? s " (with flashback)").orElse (fun _ => dropSuffixCI? s " with flashback") then
    st := { st with spec := { st.spec with asFlashback := true } }; s := b
  else if let some b := (dropSuffixCI? s " (with harmonize)").orElse (fun _ => dropSuffixCI? s " with harmonize") then
    st := { st with spec := { st.spec with asHarmonize := true } }; s := b
  -- Peel Triple Triad lesser-mana-value marker
  if let some b := dropSuffixCI? s " (the card you own and each other with lesser mana value)" then
    st := { st with spec := { st.spec with lesserMvThanOwnedCard := true } }; s := b
  if let some (a, b) := splitFirstUnquotedCI? s " (the card you own and each other with lesser mana value)" then
    st := { st with spec := { st.spec with lesserMvThanOwnedCard := true } }; s := (a ++ " " ++ b).trimAscii.copy
  -- Peel Summon: Brynhildr `"During any turn you put a lore counter on this Saga, "`
  if let some r := (LowerSlice.of s).dropPrefixLow? "during any turn you put a lore counter on this saga, " then
    let cond := Condition.exists (.filter .this (.history (.receivedCounterThisTurn (some .lore) (some .you))))
    st := { st with spec := { st.spec with duration := .whileInZone .this .exile, condition? := some cond }, hasDur := true }; s := r
  -- Peel Neriv `"During any turn you attacked with a commander, "`
  if let some r := (LowerSlice.of s).dropPrefixLow? "during any turn you attacked with a commander, " then
    let cond := Condition.cmp .ge (.countTurnEvents .attacked .you .isCommander) (.const 1)
    st := { st with spec := { st.spec with duration := .indefinite, condition? := some cond }, hasDur := true }; s := r
  -- Peel Neyali `"During any turn you attacked with a token, "`
  if let some r := (LowerSlice.of s).dropPrefixLow? "during any turn you attacked with a token, " then
    let cond := Condition.cmp .ge (.countTurnEvents .attacked .you (.isToken true)) (.const 1)
    st := { st with spec := { st.spec with duration := .indefinite, condition? := some cond }, hasDur := true }; s := r
  -- Peel Goblin Researcher `"During any turn you attacked with this creature, "`
  if let some r := ((LowerSlice.of s).dropPrefixLow? "during any turn you attacked with this creature, ").orElse
      (fun _ => (LowerSlice.of s).dropPrefixLow? "during any turn you attacked with this permanent, ") then
    let cond := Condition.turnHistory (.eventOccurredThisTurn .you (.attackedWith (.sameAs .this) 1 false))
    st := { st with spec := { st.spec with duration := .indefinite, condition? := some cond }, hasDur := true }; s := r
  -- Peel Boros Strike-Captain `"During any turn you attacked with N or more creatures, "`
  if let some r0 := (LowerSlice.of s).dropPrefixLow? "during any turn you attacked with " then
    if let some (nStr, rest) := splitFirstUnquotedCI? r0 " or more creatures, " then
      if let some n := parseNatWord? nStr then
        let cond := Condition.cmp .ge (.countTurnEvents .attacked .you (.hasType .creature)) (.const (Int.ofNat n))
        st := { st with spec := { st.spec with duration := .indefinite, condition? := some cond }, hasDur := true }; s := rest

  -- Peel leading duration (`"Until the end of your next turn, you may play ..."`, `"For as long as they remain exiled, ..."`)
  let slLead := LowerSlice.of s
  if let some r := slLead.dropPrefixLow? "until end of combat on your next turn, " then
    st := { spec := { st.spec with duration := .untilEndOfStepOnNextTurnOf .you .endOfCombat }, hasDur := true }; s := r
  else if let some r := slLead.dropPrefixLow? "until the end of your next turn, " then
    st := { spec := { st.spec with duration := .untilEndOfNextTurnOf .you }, hasDur := true }; s := r
  else if let some r := slLead.dropPrefixLow? "until your next end step, " then
    st := { spec := { st.spec with duration := .untilYourNextStep .end }, hasDur := true }; s := r
  else if let some r := slLead.dropPrefixLow? "until your next turn, " then
    st := { spec := { st.spec with duration := .untilNextTurnOf .you }, hasDur := true }; s := r
  else if let some r := slLead.dropPrefixLow? "until end of turn, " then
    st := { spec := { st.spec with duration := .untilEndOfTurn }, hasDur := true }; s := r
  else if let some r := slLead.dropPrefixLow? "until " then
    if let some (durPart, rest) := splitFirstUnquotedCI? r ", " then
      if let some (whoRaw, stepRaw) := splitFirstUnquotedCI? durPart " next " then
        if let some step := parseStep? stepRaw then
          st := { st with hasDur := true, nextStepOwnerRaw? := some (whoRaw, step) }; s := rest
  else if let some r := (slLead.dropPrefixLow? "for as long as you control this permanent, ").orElse
      (fun _ => (slLead.dropPrefixLow? "for as long as you control this creature, ").orElse
        (fun _ => (slLead.dropPrefixLow? "for as long as you control this vehicle, ").orElse
          (fun _ => (slLead.dropPrefixLow? "for as long as you control this artifact, ").orElse
            (fun _ => slLead.dropPrefixLow? "for as long as you control this, ")))) then
    st := { spec := { st.spec with duration := .whileControlledBy .this .you }, hasDur := true }; s := r
  else if let some r := (slLead.dropPrefixLow? "for as long as it remains exiled, ").orElse
      (fun _ => (slLead.dropPrefixLow? "for as long as they remain exiled, ").orElse
        (fun _ => (slLead.dropPrefixLow? "for as long as those cards remain exiled, ").orElse
          (fun _ => (slLead.dropPrefixLow? "for as long as that card remains exiled, ").orElse
            (fun _ => slLead.dropPrefixLow? "for as long as this permanent remains exiled, ")))) then
    st := { spec := { st.spec with duration := .whileInZone .this .exile }, hasDur := true }; s := r

  -- Peel `"for each nonland card type, "` (`Aminatou's Augury`)
  if let some r := dropPrefixCI? s "for each nonland card type, " then
    st := { st with spec := { st.spec with onePerNonlandCardType := true } }; s := r
  -- Peel `"you may look at them, "` / `"you may look at those cards, "` (`Arvinox, the Mind Flail`)
  if let some r := (dropPrefixCI? s "you may look at them, ").orElse
      (fun _ => dropPrefixCI? s "you may look at those cards, ") then
    st := { st with spec := { st.spec with mayLookAt := true } }; s := r

  -- Peel `", and mana of any type can be spent to cast ..."` / `", and you may spend mana as though it were mana of any color ..."`
  if let some (b, _) := (splitFirstUnquotedCI? s ", and mana of any type can be spent").orElse
      (fun _ => (splitFirstUnquotedCI? s " and mana of any type can be spent").orElse
      (fun _ => (splitFirstUnquotedCI? s ", and mana of any color can be spent").orElse
      (fun _ => (splitFirstUnquotedCI? s " and mana of any color can be spent").orElse
      (fun _ => (splitFirstUnquotedCI? s ", and you may spend mana as though it were mana of any color").orElse
      (fun _ => splitFirstUnquotedCI? s " and you may spend mana as though it were mana of any color"))))) then
    st := { st with spec := { st.spec with anyManaColor := true } }; s := b

  -- Peel `"by waterbending {X} rather than paying its mana cost[, where X is its mana value]"` (`Hama, the Bloodbender`)
  if let some (b, _) := (splitFirstUnquotedCI? s " by waterbending {x} rather than paying its mana cost").orElse
      (fun _ => splitFirstUnquotedCI? s " by waterbending {x} rather than paying their mana costs") then
    st := { st with spec := { st.spec with waterbendManaValue := true } }; s := b

  -- Peel `"by paying life equal to their mana value rather than paying their mana cost"` (`Inside Information`)
  if let some (b, _) := (splitFirstUnquotedCI? s " by paying life equal to ").orElse
      (fun _ => splitFirstUnquotedCI? s " paying life equal to ") then
    st := { st with spec := { st.spec with payLifeInsteadOfMana := true } }; s := b

  -- Peel `"by paying <cost> rather than paying its/their mana cost(s)"` and `"by paying <cost> in addition to its/their other costs"`
  if let some (b, payTail) := splitFirstUnquotedCI? s " by paying " then
    if let some costStr := (dropSuffixCI? payTail " in addition to its other costs").orElse
        (fun _ => (dropSuffixCI? payTail " in addition to their other costs").orElse
          (fun _ => (dropSuffixCI? payTail " in addition to paying its other costs").orElse
            (fun _ => dropSuffixCI? payTail " in addition to paying their other costs"))) then
      if let some ec := parseCostSpec costStr then
        st := { st with spec := { st.spec with extraCost? := some ec } }; s := b
    else if let some costStr := (dropSuffixCI? payTail " rather than paying their mana costs").orElse
        (fun _ => (dropSuffixCI? payTail " rather than paying its mana cost").orElse
          (fun _ => dropSuffixCI? payTail " rather than paying their mana cost")) then
      if let some ac := parseCostSpec costStr then
        st := { st with spec := { st.spec with altCost? := some ac } }; s := b

  -- Peel `"by discarding <cost> rather than paying its/their mana cost(s)"` (`The Infamous Cruelclaw`)
  if let some (b, discTail) := splitFirstUnquotedCI? s " by discarding " then
    if let some costStr := (dropSuffixCI? discTail " rather than paying their mana costs").orElse
        (fun _ => (dropSuffixCI? discTail " rather than paying its mana cost").orElse
          (fun _ => dropSuffixCI? discTail " rather than paying their mana cost")) then
      if let some ac := parseCostSpec ("discard " ++ costStr) then
        st := { st with spec := { st.spec with altCost? := some ac } }; s := b

  -- Peel trailing `" if that spell's/its mana value is equal to or less than <V>"` (`Commander Spock`)
  -- or `" if <cond>"` (`Flameshape`: `"you may play them if you control a Wizard"`)
  if let some (b, cStr) := splitLastUnquotedCI? s " if " then
    let cSl := LowerSlice.of cStr
    let mvTail? : Option String :=
      (cSl.dropPrefixLow? "that spell's mana value is equal to or less than ").orElse fun _ =>
      (cSl.dropPrefixLow? "that spell's mana value is less than or equal to ").orElse fun _ =>
      (cSl.dropPrefixLow? "its mana value is equal to or less than ").orElse fun _ =>
      cSl.dropPrefixLow? "its mana value is less than or equal to "
    if let some mvStr := mvTail? then
      if let some mv := parseValueExpr mvStr then
        st := { st with spec := { st.spec with maxTotalManaValue? := some mv } }; s := b
    else if cSl.low == "it's a spell with lesser mana value" || cSl.low == "it is a spell with lesser mana value" ||
        cSl.startsWithLow "it's a spell with lesser mana value than " ||
        cSl.startsWithLow "it is a spell with lesser mana value than " then
      st := { st with spec := { st.spec with lesserMvThanObj? := some .triggerSubject } }; s := b
    else if let some c := parseCondition cStr then
      st := { st with spec := { st.spec with condition? := some c } }; s := b
  return (s, st)

@[noinline] private def peelGrantPlayTrailingDurations (s0 : String) (st0 : GrantPlayPeelState) :
    String × GrantPlayPeelState := Id.run do
  let mut s := s0
  let mut st := st0

  -- Peel `"without paying its/their mana cost(s)"`
  for sfx in #[
    " without paying its mana cost",
    " without paying their mana costs",
    " without paying their mana cost"
  ] do
    if let some b := dropSuffixCI? s sfx then
      st := { st with spec := { st.spec with freeCast := true } }; s := b
    else if let some (a, b) := splitFirstUnquotedCI? s sfx then
      st := { st with spec := { st.spec with freeCast := true } }; s := (a ++ " " ++ b).trimAscii.copy

  -- Peel trailing duration clauses
  let slTrail := LowerSlice.of s
  if let some b := slTrail.dropSuffixLow? " until end of combat on your next turn" then
    st := { st with spec := { st.spec with duration := .untilEndOfStepOnNextTurnOf .you .endOfCombat }, hasDur := true }; s := b
  else if let some b := slTrail.dropSuffixLow? " until the end of your next turn" then
    st := { st with spec := { st.spec with duration := .untilEndOfNextTurnOf .you }, hasDur := true }; s := b
  else if let some (b, afterEndOf) := slTrail.splitLastLow? " until the end of " then
    if let some whoRaw := dropSuffixCI? afterEndOf " next turn" then
      st := { st with hasDur := true, endOfNextTurnOwnerRaw? := some whoRaw }; s := b
  else if let some b := slTrail.dropSuffixLow? " until your next end step" then
    st := { spec := { st.spec with duration := .untilYourNextStep .end }, hasDur := true }; s := b
  else if let some (b, afterUntil) := slTrail.splitLastLow? " until " then
    if let some (whoRaw, stepRaw) := splitFirstUnquotedCI? afterUntil " next " then
      if let some step := parseStep? stepRaw then
        st := { st with hasDur := true, nextStepOwnerRaw? := some (whoRaw, step) }; s := b
    else if let some b2 := slTrail.dropSuffixLow? " until you exile another card with this permanent" then
      st := { spec := { st.spec with duration := .untilAnotherExiledWith .this }, hasDur := true }; s := b2
    else if let some b2 := slTrail.dropSuffixLow? " until you exile another card with this creature" then
      st := { spec := { st.spec with duration := .untilAnotherExiledWith .this }, hasDur := true }; s := b2
    else if let some b2 := slTrail.dropSuffixLow? " until you exile another card with this enchantment" then
      st := { spec := { st.spec with duration := .untilAnotherExiledWith .this }, hasDur := true }; s := b2
    else if let some b2 := slTrail.dropSuffixLow? " until you exile another card with this artifact" then
      st := { spec := { st.spec with duration := .untilAnotherExiledWith .this }, hasDur := true }; s := b2
    else if let some b2 := slTrail.dropSuffixLow? " until you exile another card with this saga" then
      st := { spec := { st.spec with duration := .untilAnotherExiledWith .this }, hasDur := true }; s := b2
    else if let some b2 := slTrail.dropSuffixLow? " until you exile another card with this" then
      st := { spec := { st.spec with duration := .untilAnotherExiledWith .this }, hasDur := true }; s := b2
    else if let some b2 := slTrail.dropSuffixLow? " until your next turn" then
      st := { spec := { st.spec with duration := .untilNextTurnOf .you }, hasDur := true }; s := b2
    else if let some b2 := slTrail.dropSuffixLow? " until end of turn" then
      st := { spec := { st.spec with duration := .untilEndOfTurn }, hasDur := true }; s := b2
  else if let some b := (slTrail.dropSuffixLow? " until you exile another card with this permanent").orElse
      (fun _ => (slTrail.dropSuffixLow? " until you exile another card with this creature").orElse
        (fun _ => (slTrail.dropSuffixLow? " until you exile another card with this enchantment").orElse
          (fun _ => (slTrail.dropSuffixLow? " until you exile another card with this artifact").orElse
            (fun _ => (slTrail.dropSuffixLow? " until you exile another card with this saga").orElse
              (fun _ => slTrail.dropSuffixLow? " until you exile another card with this"))))) then
    st := { spec := { st.spec with duration := .untilAnotherExiledWith .this }, hasDur := true }; s := b
  else if let some b := (slTrail.dropSuffixLow? " for as long as you control this permanent").orElse
      (fun _ => (slTrail.dropSuffixLow? " for as long as you control this creature").orElse
        (fun _ => (slTrail.dropSuffixLow? " for as long as you control this vehicle").orElse
          (fun _ => (slTrail.dropSuffixLow? " for as long as you control this artifact").orElse
            (fun _ => slTrail.dropSuffixLow? " for as long as you control this")))) then
    st := { spec := { st.spec with duration := .whileControlledBy .this .you }, hasDur := true }; s := b
  else if let some b := (slTrail.dropSuffixLow? " for as long as this saga remains on the battlefield").orElse
      (fun _ => (slTrail.dropSuffixLow? " for as long as this permanent remains on the battlefield").orElse
        (fun _ => (slTrail.dropSuffixLow? " for as long as this creature remains on the battlefield").orElse
          (fun _ => (slTrail.dropSuffixLow? " for as long as this enchantment remains on the battlefield").orElse
            (fun _ => (slTrail.dropSuffixLow? " for as long as this artifact remains on the battlefield").orElse
              (fun _ => slTrail.dropSuffixLow? " for as long as this remains on the battlefield"))))) then
    st := { spec := { st.spec with duration := .whileInZone .this .battlefield }, hasDur := true }; s := b
  else if let some b := slTrail.dropSuffixLow? " until your next turn" then
    st := { spec := { st.spec with duration := .untilNextTurnOf .you }, hasDur := true }; s := b
  else if let some b := (slTrail.dropSuffixLow? " until end of turn").orElse
      (fun _ => slTrail.dropSuffixLow? " this turn") then
    st := { spec := { st.spec with duration := .untilEndOfTurn }, hasDur := true }; s := b
  else if let some b := (slTrail.dropSuffixLow? " for the rest of the game").orElse
      (fun _ => (slTrail.dropSuffixLow? " for as long as it remains exiled").orElse
        (fun _ => (slTrail.dropSuffixLow? " for as long as they remain exiled").orElse
          (fun _ => (slTrail.dropSuffixLow? " for as long as that card remains exiled").orElse
            (fun _ => slTrail.dropSuffixLow? " for as long as this permanent remains exiled")))) then
    let dur := if slTrail.low.contains "for the rest of the game" then DurationExpr.indefinite else .whileInZone .this .exile
    st := { spec := { st.spec with duration := dur }, hasDur := true }; s := b
  else if let some b := slTrail.dropSuffixLow? " now" then
    st := { st with spec := { st.spec with castNow := true } }; s := b

  if let some b := dropSuffixCI? s " now" then
    st := { st with spec := { st.spec with castNow := true } }; s := b

  if let some b := dropSuffixCI? s " during your turn" then
    st := { st with spec := { st.spec with duringYourTurnOnly := true } }; s := b

  return (s, st)

@[noinline] private def peelGrantPlayModifiers (raw : String) : String × GrantPlayPeelState :=
  let (s1, st1) := peelGrantPlayLeadingAndRiders raw
  peelGrantPlayTrailingDurations s1 st1

@[noinline] private def peelGrantPlaySubjectAndFilter (ctx : DiscourseCtx) (s : String)
    (st0 : GrantPlayPeelState) : Option (String × GrantPlayPeelState × DiscourseCtx) := Id.run do
  let mut st := st0
  let mut ctxWork := ctx
  let mut objRaw := ""
  let slMay := LowerSlice.of s
  if let some r := slMay.dropPrefixLow? "you may look at and play " then
    st := { st with spec := { st.spec with landsAllowed := true, mayLookAt := true } }; objRaw := r
  else if let some r := slMay.dropPrefixLow? "you may play " then
    st := { st with spec := { st.spec with landsAllowed := true } }; objRaw := r
  else if let some r := slMay.dropPrefixLow? "you may cast " then
    objRaw := r
  else if let some (whoStr, r) := slMay.splitFirstLow? " may play " then
    if let some (who, c1) := parsePlayerWithCtx ctxWork whoStr then
      st := { st with spec := { st.spec with landsAllowed := true, beneficiary? := if who != .you then some who else st.spec.beneficiary? } }
      objRaw := r; ctxWork := { c1 with lastPlayer? := if who != .you then some who else c1.lastPlayer? }
    else return none
  else if let some (whoStr, r) := slMay.splitFirstLow? " may cast " then
    if let some (who, c1) := parsePlayerWithCtx ctxWork whoStr then
      st := { st with spec := { st.spec with beneficiary? := if who != .you then some who else st.spec.beneficiary? } }
      objRaw := r; ctxWork := { c1 with lastPlayer? := if who != .you then some who else c1.lastPlayer? }
    else return none
  else
    return none

  if let some ownerRaw := st.endOfNextTurnOwnerRaw? then
    let ownerP? : Option PlayerExpr :=
      if lower ownerRaw == "their" then
        st.spec.beneficiary?.orElse fun _ => ctxWork.lastPlayer?
      else
        (parsePossessivePlayerWithCtx ctxWork ownerRaw).map Prod.fst
    if let some p := ownerP? then
      st := { st with spec := { st.spec with duration := .untilEndOfNextTurnOf p } }
  if let some (ownerRaw, step) := st.nextStepOwnerRaw? then
    let ownerP? : Option PlayerExpr :=
      if lower ownerRaw == "your" then some .you
      else if lower ownerRaw == "their" then
        st.spec.beneficiary?.orElse fun _ => ctxWork.lastPlayer?
      else
        (parsePossessivePlayerWithCtx ctxWork ownerRaw).map Prod.fst
    if let some p := ownerP? then
      let dur := if p == .you then DurationExpr.untilYourNextStep step else .untilNextStepOf p step
      st := { st with spec := { st.spec with duration := dur } }

  if lower objRaw == "the card you own exiled this way and each other card exiled this way with lesser mana value than it" then
    st := { st with spec := { st.spec with lesserMvThanOwnedCard := true } }
    objRaw := "those cards"
  -- Peel `"up to N of "` / `"up to N spells "` / `"any number of spells "` / `"one of "`
  if let some upRest := dropPrefixCI? objRaw "up to " then
    let uws := splitWordsRaw upRest
    if huws : uws.size >= 3 then
      if lower uws[1] == "of" || lower uws[1] == "spells" || lower uws[1] == "spell" then
        if let some n := parseNatWord? uws[0] then
          st := { st with spec := { st.spec with maxCasts? := some n } }
          objRaw := String.intercalate " " (uws.extract 2 uws.size).toList
  else if let some oneOfRest := dropPrefixCI? objRaw "one of " then
    st := { st with spec := { st.spec with maxCasts? := some 1 } }
    objRaw := oneOfRest
  else if let some anyRest := dropPrefixCI? objRaw "any number of " then
    objRaw := anyRest

  -- Peel `"<pred> [with total mana value <V> or less] from among <objs>"`
  let mut fromAmongStep? : Bool := false
  if st.spec.onePerNonlandCardType then
    if let some (_, fromAmong) := splitFirstUnquotedCI? objRaw " of that type from among " then
      fromAmongStep? := lower fromAmong == "them" || lower fromAmong == "the exiled cards" || lower fromAmong == "those cards"
      objRaw := fromAmong
  if let some fromAmong := dropPrefixCI? objRaw "from among " then
    fromAmongStep? := lower fromAmong == "them"
    objRaw := fromAmong
  else if let some (predPart0, fromAmong) := splitFirstUnquotedCI? objRaw " from among " then
    let pLow0 := lower predPart0
    if (pLow0.startsWith "a " || pLow0.startsWith "an ") && st.spec.maxCasts?.isNone then
      st := { st with spec := { st.spec with maxCasts? := some 1 } }
    let mut predPart := predPart0
    if let some (b, mvPart) := splitFirstUnquotedCI? predPart " with total mana value " then
      let mvStr := (dropSuffixCI? mvPart " or less").getD mvPart
      if let some mv := parseValueExpr mvStr then
        st := { st with spec := { st.spec with maxTotalManaValue? := some mv } }; predPart := b
    let pCore := ((dropSuffixCI? predPart " spells").orElse fun _ =>
      (dropSuffixCI? predPart " spell").orElse fun _ =>
      (dropSuffixCI? predPart " cards").orElse fun _ =>
      dropSuffixCI? predPart " card") |>.getD predPart
    let pCoreNorm := pCore.replace " and/or " " or " |>.replace " AND/OR " " or "
    if lower pCoreNorm == "permanent" then
      st := { st with spec := { st.spec with filter? := some (.isKind .permanentCard) } }
    else if !pCoreNorm.isEmpty && lower pCoreNorm != "spells" && lower pCoreNorm != "spell" then
      if let some np := parseNounPhrase pCoreNorm then
        st := { st with spec := { st.spec with filter? := some np.filter.pred } }
    fromAmongStep? := lower fromAmong == "them"
    objRaw := fromAmong
  if fromAmongStep? && ctxWork.lastActionVar?.isSome then
    objRaw := "those cards"

  -- Peel `"with total mana value <V> or less"` / `"with mana value less than or equal to <V>"`
  if let some (b, mvPart) := splitFirstUnquotedCI? objRaw " with total mana value " then
    let mvStr := (dropSuffixCI? mvPart " or less").getD mvPart
    let mvLow := lower mvStr
    let mvVal? : Option ValueExpr :=
      if mvLow == "that much" || mvLow == "that damage" then some .eventAmount
      else if mvLow == "that spell's mana value" || mvLow == "that permanent's mana value" ||
          mvLow == "that card's mana value" || mvLow == "its mana value" then
        some (.objectStat .manaValue (ctxWork.lastSubject?.getD .triggerSubject))
      else parseValueExpr mvStr
    if let some mv := mvVal? then
      st := { st with spec := { st.spec with maxTotalManaValue? := some mv } }
      objRaw := b
  else if let some (b, mvPart) := splitFirstUnquotedCI? objRaw " with mana value less than or equal to " then
    let mvLow := lower mvPart
    let mvVal? : Option ValueExpr :=
      if mvLow == "that damage" || mvLow == "that much" then some .eventAmount
      else if mvLow == "that spell's mana value" || mvLow == "that permanent's mana value" ||
          mvLow == "that card's mana value" || mvLow == "its mana value" then
        some (.objectStat .manaValue (ctxWork.lastSubject?.getD .triggerSubject))
      else parseValueExpr mvPart
    if let some mv := mvVal? then
      let bLow := lower b
      let maxC? :=
        if (bLow.startsWith "a " || bLow.startsWith "an ") && st.spec.maxCasts?.isNone then some 1
        else st.spec.maxCasts?
      st := { st with spec := { st.spec with maxTotalManaValue? := some mv, maxCasts? := maxC? } }
      objRaw := b
  else if let some (b, mvPart) := splitFirstUnquotedCI? objRaw " with mana value " then
    if let some mvStr := dropSuffixCI? mvPart " or less" then
      let bLow := lower b
      if bLow == "a spell from your hand" || bLow == "a spell from their hand" then
        if let some mv := parseValueExpr mvStr then
          st := { st with spec := { st.spec with maxTotalManaValue? := some mv, maxCasts? := st.spec.maxCasts?.orElse (fun _ => some 1) } }
          objRaw := b

  return some (objRaw, st, ctxWork)

@[noinline] private def finishGrantPlayObj (ctxWork : DiscourseCtx) (objRaw0 : String)
    (st0 : GrantPlayPeelState) : Option (ObjectExpr × GrantPlayPermSpec × DiscourseCtx) := Id.run do
  let mut objRaw := objRaw0
  let mut spec := st0.spec

  -- Normalize `"<type> spell from your graveyard"` -> `"<type> card in your graveyard"` (`Bilbo`)
  -- and `"a spell from their/your hand"` -> `"card in their/your hand"` (`Cmdr. Troi`)
  if let some pre := dropSuffixCI? objRaw " spell from your graveyard" then
    objRaw := pre ++ " card in your graveyard"
    spec := { spec with castNow := true }
  else if (lower objRaw).startsWith "target " && (lower objRaw).endsWith " from your graveyard" then
    if let some pre := dropSuffixCI? objRaw " from your graveyard" then
      objRaw := pre ++ " in your graveyard"
      spec := { spec with castNow := !st0.hasDur && !spec.asFlashback && !spec.asHarmonize }
  else if let some pre := dropSuffixCI? objRaw " from exile" then
    let pLow := lower pre
    if spec.maxCasts?.isNone && (pLow.startsWith "a " || pLow.startsWith "an ") then
      spec := { spec with maxCasts? := some 1 }
    objRaw := pre ++ " in exile"
  else if lower objRaw == "it from your graveyard" || lower objRaw == "this card from your graveyard" ||
      lower objRaw == "this permanent from your graveyard" then
    objRaw := "this card"
  if lower objRaw == "a spell from their hand" then
    let handOwner := spec.beneficiary?.getD (ctxWork.lastPlayer?.getD .you)
    return some (.inZones (.handOf handOwner) .anyObject, {
      spec with maxCasts? := spec.maxCasts?.orElse (fun _ => some 1), castNow := true
    }, ctxWork)
  if lower objRaw == "a spell from your hand" then
    return some (.inZones (.handOf .you) .anyObject, {
      spec with maxCasts? := spec.maxCasts?.orElse (fun _ => some 1), castNow := true
    }, ctxWork)
  if lower objRaw == "spells from your hand" || lower objRaw == "from your hand" then
    return some (.inZones (.handOf .you) .anyObject, {
      spec with castNow := true
    }, ctxWork)
  if let some pre := dropSuffixCI? objRaw " spell from your hand" then
    objRaw := pre ++ " card in your hand"
    spec := { spec with maxCasts? := spec.maxCasts?.orElse (fun _ => some 1), castNow := true }
  if let some handWhoRaw := dropPrefixCI? objRaw "card in " then
    if let some whoRaw := dropSuffixCI? handWhoRaw " hand" then
      if let some (handOwner, cH) := parsePossessivePlayerWithCtx ctxWork whoRaw then
        return some (.inZones (.handOf handOwner) .anyObject, {
          spec with castNow := !st0.hasDur && !spec.asFlashback && !spec.asHarmonize && !spec.copyAndCast
        }, cH)

  -- Resolve object expression
  let lObj := lower objRaw
  if lObj == "the copies" || lObj == "those copies" then
    spec := { spec with copyAndCast := true }
  if !st0.hasDur && !spec.asFlashback && !spec.asHarmonize && !spec.copyAndCast then
    spec := { spec with castNow := true }
  if spec.castNow && spec.maxCasts?.isNone &&
      (lObj.startsWith "a " || lObj.startsWith "an ") && lObj.contains " exiled with " &&
      !lObj.startsWith "a card exiled with " then
    spec := { spec with maxCasts? := some 1 }
  if spec.maxCasts?.isNone &&
      (lObj.startsWith "a " || lObj.startsWith "an ") && lObj.contains " from exile" then
    spec := { spec with maxCasts? := some 1 }
  if lObj == "a card that player milled this way" || lObj == "a card that player exiled this way" ||
      lObj == "a card they milled this way" || lObj == "a card they exiled this way" then
    let v := ctxWork.lastActionVar?.getD ⟨0⟩
    let ownerP := ctxWork.lastPlayer?.getD (.triggerPlayer .actor)
    let filtObj : ObjectExpr := .filter (.stepObjects v) (.ownedBy (.ofExpr ownerP))
    return some (filtObj, {
      spec with maxCasts? := spec.maxCasts?.orElse (fun _ => some 1)
    }, ctxWork)
  let some (obj0, ctx') :=
    (match parseObjWithCtx ctxWork objRaw with
    | some res => some res
    | none =>
      if lObj == "the copy" || lObj == "that copy" || lObj == "the copies" || lObj == "those copies" ||
          lObj == "cards exiled this way" || lObj == "a card exiled this way" then
        some (ctxWork.lastActionVar?.map ObjectExpr.stepObjects |>.getD (if ctxWork.slots.isEmpty then .costPaidObjects else .triggerSubject), ctxWork)
      else if lObj == "this card" || lObj == "this permanent" then
        some (.this, ctxWork)
      else if lObj.startsWith "the exiled " || lObj == "the discarded card" || lObj.startsWith "that " || lObj.startsWith "those " then
        let base :=
          match ctxWork.lastActionVar? with
          | some v => ObjectExpr.stepObjects v
          | none => ctxWork.lastSubject?.getD .triggerSubject
        some (base, ctxWork)
      else none)
    | return none
  let obj1 : ObjectExpr :=
    match lObj, obj0, ctxWork.lastRevealUntilPred? with
    | "that card", .stepObjects v, some pred => .filter (.stepObjects v) pred
    | _, _, _ => obj0
  let obj : ObjectExpr :=
    if ctxWork.isTrigger && !ctxWork.isSelfTrigger && lObj.contains " with it" then
      let tr : ExprTransform := {
        onObjectPred := fun
          | .shares ch .this => .shares ch .triggerSubject
          | other => other
      }
      tr.mapObjectExpr obj1
    else if !ctxWork.isTrigger && ctxWork.slots.size > 0 then
      let refObj := ctxWork.lastSubject?.getD (.target (ctxWork.lastTargetSlot?.getD 0))
      let tr : ExprTransform := {
        onObjectExpr := fun
          | .triggerSubject => refObj
          | other => other
      }
      tr.mapObjectExpr obj1
    else obj1
  return some (obj, spec, ctx')

/-- Parse a `GrantPlayPermSpec` (`"[Until ...,] You may cast/play [up to N of] <objs> [now] [until end of turn / until the end of your next turn / for as long as it/this permanent remains exiled] [without paying its/their mana cost(s)], [and mana of any type can be spent to cast it/them]"). -/
def parseGrantPlayPermClause? (ctx : DiscourseCtx) (raw : String) :
    Option (ObjectExpr × GrantPlayPermSpec × DiscourseCtx) :=
  let (s, st0) := peelGrantPlayModifiers raw
  match peelGrantPlaySubjectAndFilter ctx s st0 with
  | none => none
  | some (objRaw, st1, ctxWork) => finishGrantPlayObj ctxWork objRaw st1


end Mtg.Engine.Parser
