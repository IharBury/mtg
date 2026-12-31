import Mtg.Engine.Game.ResolutionChoices.CastAndProposal

/-!
# Idle / Default Resolution-Choice Actions (`Game.ResolutionChoices.Defaults`)

`defaultChoiceAction` for all eight declarative `ResolutionChoice` primitives.
-/

namespace Mtg.Engine
namespace Game

@[noinline] private def defaultChooseBoolAction (g : Game) (p : PlayerId)
    (cost? : Option CostSpec) (maxTimes : Nat) (defaultAns : BoolDefault)
    (sourceId : Option ObjectId) (guard : BoolChoiceGuard) (forAgent : Bool) : Action :=
  match defaultAns with
  | .decline => .decline
  | .accept => .accept
  | .acceptIfPayable =>
    if maxTimes == 0 then .decline
    else
      match cost? with
      | none => .accept
      | some cost =>
        if g.canPayResolutionCost p cost sourceId guard 1 then .accept else .decline
  | .acceptForAgent =>
    if forAgent then .accept else .decline
  | .acceptForAgentUnlessBad =>
    if !forAgent then .decline
    else
      match g.topInterp?.bind (fun st => st.stack.back?) with
      | some (.onBoolChoice onYes ..) =>
        match onYes with
        | .life (.lose ..) | .moveZone _ .graveyard .discard _ => .decline
        | _ => .accept
      | _ => .accept
  | .payManaForAgent =>
    if !forAgent then .decline
    else
      match cost? with
      | some cost =>
        if g.canPayResolutionCost p cost sourceId guard 1 then .accept else .decline
      | none => .decline

@[noinline] private def defaultChooseObjectsAction (g : Game) (p : PlayerId)
    (spec : ObjectChoiceSpec) (forAgent : Bool) : Action :=
  if spec.liveZone? == some .outside && !g.canChooseOutsideGame ((g.controllingPlayerOf? p).getD p) p then
    .decline
  else
  let live :=
    match spec.action with
    | .discardFromRevealedHand victim permanentOnly => g.revealedHandChoices victim permanentOnly
    | .discardChain .. => g.discardableHandIds p
    | .createTokenCopy .. =>
      spec.candidates.filter fun id =>
        (g.findObject? id).isSome || (g.lastKnownBefore? id).isSome
    | _ => g.liveObjectCandidates p spec
  let emitSingleOrMulti (ids : Array ObjectId) : Action :=
    match ids[0]? with
    | none => .decline
    | some first =>
      if ids.size == 1 && spec.acceptDiscardAlias &&
          (match spec.action with | .discardChain .. => true | _ => false) then
        .discard first
      else if ids.size == 1 && spec.acceptCastAlias then
        .cast first
      else if ids.size == 1 && spec.acceptSacrificeAlias &&
          (match spec.action with | .sacrificeOne _ => true | _ => false) then
        .sacrifice first
      else .choosePermanents ids
  match spec.defaultPick with
  | .decline => .decline
  | .first count =>
    if live.isEmpty || count == 0 then .decline
    else emitSingleOrMulti (live.extract 0 count)
  | .last count =>
    if live.isEmpty || count == 0 then .decline
    else
      let n := Nat.min count live.size
      emitSingleOrMulti (live.extract (live.size - n) live.size)
  | .all =>
    let (maxC, maxMv?) := match spec.policy with | .range _ hi _ _ mv? => (hi, mv?) | _ => (live.size, none)
    let picked :=
      match maxMv? with
      | none => live.extract 0 maxC
      | some cap =>
        (live.foldl (fun (acc, sum) id =>
          if acc.size >= maxC then (acc, sum)
          else
            let mv := ((g.findObject? id).map g.objectManaValue).getD 0
            if sum + mv <= cap then (acc.push id, sum + mv) else (acc, sum)) (#[], 0)).1
    if picked.isEmpty then .decline else .choosePermanents picked
  | .newest =>
    let best := live.foldl (fun best id =>
      match best, g.findObject? id with
      | none, some _ => some id
      | none, none => none
      | some b, some o =>
        match g.findObject? b with
        | some prev => if o.timestamp ≥ prev.timestamp then some id else some b
        | none => some id
      | some b, none => some b) none
    match best with
    | some id => .choosePermanents #[id]
    | none => .decline
  | .ownFirst count =>
    let yours := live.filter fun id => (g.findObject? id).any (g.controlledBy · p)
    let pick := if yours.isEmpty then live else yours
    if pick.isEmpty || count == 0 then .decline
    else .choosePermanents (pick.extract 0 count)
  | .distinctNames count =>
    let (picked, _) := live.foldl (fun (acc : Array ObjectId × Array String) id =>
      let (picked, names) := acc
      if picked.size >= count then acc
      else
        match g.findObject? id with
        | some o =>
          let nm := g.name o
          if names.contains nm then acc
          else (picked.push id, names.push nm)
        | none => acc) (#[], #[])
    if picked.size < (match spec.policy with | .range lo _ _ _ _ => lo | _ => 1) then .decline
    else .choosePermanents picked
  | .distinctPowers count =>
    let (picked, _) := live.foldl (fun (acc : Array ObjectId × Array Int) id =>
      let (picked, powers) := acc
      if picked.size >= count then acc
      else
        match g.findObject? id with
        | some o =>
          let pw := g.power o
          if powers.contains pw then acc
          else (picked.push id, powers.push pw)
        | none => acc) (#[], #[])
    if picked.size < (match spec.policy with | .range lo _ _ _ _ => lo | _ => 1) then .decline
    else .choosePermanents picked
  | .distinctManaValues =>
    let (picked, _) := live.foldl (fun (acc : Array ObjectId × Array Nat) id =>
      let (picked, mvs) := acc
      match g.findObject? id with
      | some o =>
        let mv := g.objectManaValue o
        if mvs.contains mv then acc
        else (picked.push id, mvs.push mv)
      | none => acc) (#[], #[])
    if picked.isEmpty then .decline
    else .choosePermanents picked
  | .minCardTypes minTypes =>
    let (picked, seenTypes) := live.foldl (fun (acc : Array ObjectId × Array CardType) id =>
      let (picked, seen) := acc
      if seen.size >= minTypes then acc
      else
        match g.findObject? id with
        | some o =>
          let newTypes := (g.types o).filter (!seen.contains ·)
          if newTypes.isEmpty then acc
          else (picked.push id, seen ++ newTypes)
        | none => acc) (#[], #[])
    if seenTypes.size < minTypes then .decline
    else .choosePermanents picked
  | .shareLandType count =>
    if count == 0 || live.isEmpty then .decline
    else
      let landSubsOf (id : ObjectId) : Array CardSubtype :=
        match g.findObject? id with
        | some o => (g.subtypes o).filter (·.kind == .land)
        | none => #[]
      -- Prefer a pair/group sharing a land type; fall back to first single card if none share.
      let bestGroup : Array ObjectId := Id.run do
        let mut best : Array ObjectId := #[]
        for id0 in live do
          for s in landSubsOf id0 do
            let grp := (live.filter fun id => (landSubsOf id).contains s).extract 0 count
            if grp.size > best.size then best := grp
        return best
      let pick := if !bestGroup.isEmpty then bestGroup else live.extract 0 1
      if pick.size < (match spec.policy with | .range lo _ _ _ _ => lo | _ => 1) then .decline
      else .choosePermanents pick
  | .shareCardType count =>
    if count == 0 || live.isEmpty then .decline
    else
      let tysOf (id : ObjectId) : Array CardType :=
        match g.findObject? id with
        | some o => g.types o
        | none => #[]
      let bestGroup : Array ObjectId := Id.run do
        let mut best : Array ObjectId := #[]
        for id0 in live do
          for ty in tysOf id0 do
            let grp := (live.filter fun id => (tysOf id).contains ty).extract 0 count
            if grp.size > best.size then best := grp
        return best
      if bestGroup.size < count then .decline
      else .choosePermanents bestGroup
  | .shareCreatureType count =>
    if count == 0 || live.isEmpty then .decline
    else
      let subsOf (id : ObjectId) : Array CardSubtype :=
        match g.findObject? id with
        | some o => (g.subtypes o).filter CardSubtype.isCreatureType
        | none => #[]
      let bestGroup : Array ObjectId := Id.run do
        let mut best : Array ObjectId := #[]
        for id0 in live do
          for sub in subsOf id0 do
            let grp := (live.filter fun id => (subsOf id).contains sub).extract 0 count
            if grp.size > best.size then best := grp
        return best
      if bestGroup.size < count then .decline
      else .choosePermanents bestGroup
  | .canAttachTo hostId =>
    let maxC := match spec.policy with | .range _ hi _ _ _ => hi | _ => live.size
    let ok := (live.filter fun id =>
      match g.findObject? id, g.findObject? hostId with
      | some eq, some host => eq.attachedTo != some hostId && g.canAttachEquipmentTo eq host
      | _, _ => false).extract 0 maxC
    match spec.action with
    | .attachEquipment _ _ true => if ok.isEmpty then .decline else .choosePermanents ok
    | _ => if ok.isEmpty then .decline else .choosePermanents (ok.extract 0 1)
  | .agentFirst count =>
    let minReq := match spec.policy with | .costPick pick _ _ => pick.count | .range lo _ _ _ _ => lo | _ => 1
    if !forAgent || live.size < minReq || count == 0 then .decline
    else emitSingleOrMulti (live.extract 0 count)
  | .agentLast count =>
    let minReq := match spec.policy with | .costPick pick _ _ => pick.count | .range lo _ _ _ _ => lo | _ => 1
    if !forAgent || live.size < minReq || count == 0 then .decline
    else
      let n := Nat.min count live.size
      emitSingleOrMulti (live.extract (live.size - n) live.size)
  | .agentAll =>
    let (maxC, maxMv?) := match spec.policy with | .range _ hi _ _ mv? => (hi, mv?) | _ => (live.size, none)
    let picked :=
      match maxMv? with
      | none => live.extract 0 maxC
      | some cap =>
        (live.foldl (fun (acc, sum) id =>
          if acc.size >= maxC then (acc, sum)
          else
            let mv := ((g.findObject? id).map g.objectManaValue).getD 0
            if sum + mv <= cap then (acc.push id, sum + mv) else (acc, sum)) (#[], 0)).1
    if !forAgent || picked.isEmpty then .decline
    else .choosePermanents picked
  | .agentCanAttachTo hostId =>
    if !forAgent then .decline
    else
      match live.find? (fun id =>
        match g.findObject? id, g.findObject? hostId with
        | some eq, some host => eq.attachedTo != some hostId && g.canAttachEquipmentTo eq host
        | _, _ => false) with
      | some id => .choosePermanents #[id]
      | none => .decline
  | .agentArtifactOrLastHand =>
    if !forAgent then .decline
    else
      match (g.permanentsOf p).find? (fun o =>
          g.isArtifact o && spec.candidates.contains o.id && !g.cantSacrificeObject p o) with
      | some o => .sacrifice o.id
      | none =>
        match (g.discardableHandIds p).reverse.find? (spec.candidates.contains ·) with
        | some id => .discard id
        | none => .decline
  | .maxParty =>
    let picked := g.defaultPartySelection p live
    if picked.isEmpty then .decline else .choosePermanents picked

@[noinline] private def defaultGyCastPermAction (g : Game) (p : PlayerId)
    (options : Array GyCastOption) (forAgent : Bool) : Action :=
  if h : options.size = 0 then .decline
  else
    let allIdxs := List.finRange options.size
    let propSpell? := g.proposedSpell.bind fun prop =>
      (g.findObject? prop.spellId).map fun s => (prop, s)
    let playableIdxs := allIdxs.filter fun i =>
      match options[i.val]'i.isLt with
      | .normalStatic | .oneShotStatic .. => true
      | .flashback cs =>
        (!Game.flashbackRequiresDiscard cs || !(g.discardableHandIds p).isEmpty) &&
          g.canPayLife p cs.payLife
      | .harmonize cs =>
        g.canPayLife p cs.payLife
      | .escape cs =>
        match propSpell? with
        | some (prop, spell) => g.escapeCostPayable p prop.spellId (g.baseCard spell) cs
        | none => g.canPayLife p cs.payLife
      | .mayhem cs => g.canPayLife p cs.payLife
      | .selfGraveyardExtra cs =>
        let needsDisc := cs.items.any fun | .discard .. => true | _ => false
        let discPred? := discardPredOfCostSpec? cs
        (!needsDisc || !(g.discardableHandIdsMatching p discPred?).isEmpty) && g.canPayLife p cs.payLife
      | .jumpStart =>
        !(g.discardableHandIds p).isEmpty
      | .selfGraveyardAlt cs | .warp cs | .blitz cs | .bestow cs | .disturb cs =>
        match propSpell? with
        | some (prop, _) => g.canPayStaticAltCostNonMana p prop.spellId cs
        | none => g.canPayLife p cs.payLife
    let idxs := if playableIdxs.isEmpty then allIdxs else playableIdxs
    let zeroIdx : Fin options.size := ⟨0, Nat.pos_of_ne_zero h⟩
    if forAgent then
      let optMana (opt : GyCastOption) : ManaCost :=
        match opt with
        | .normalStatic | .oneShotStatic .. | .selfGraveyardExtra _ | .jumpStart =>
          (propSpell?.map fun (_, s) => (g.baseCard s).manaCost).getD ManaCost.zero
        | .flashback cs | .harmonize cs | .escape cs | .mayhem cs | .selfGraveyardAlt cs | .warp cs | .blitz cs | .bestow cs | .disturb cs => cs.mana
      let affordable := idxs.filter fun i =>
        match propSpell? with
        | some (prop, spell) =>
          let rawFace := g.baseCard spell
          let preSpell := { spell with
            id := prop.original.id
            zone := prop.original.zone
            exiledBy := prop.original.exiledBy
            controller := some p }
          let cost :=
            match options[i.val]'i.isLt with
            | .normalStatic | .oneShotStatic .. | .selfGraveyardExtra _ | .jumpStart =>
              g.playManaCost preSpell rawFace (flashback := some false) (useImplicitPermissions := false)
            | .harmonize cs =>
              let raw := g.playManaCost preSpell { rawFace with manaCost := cs.mana }
                (flashback := some false) (explicitAltCost := true) (useImplicitPermissions := false)
              raw.reduceGeneric (g.maxHarmonizeTapReduction p)
            | .flashback cs | .escape cs | .mayhem cs | .selfGraveyardAlt cs | .warp cs | .blitz cs | .bestow cs | .disturb cs =>
              g.playManaCost preSpell { rawFace with manaCost := cs.mana }
                (flashback := some false) (explicitAltCost := true) (useImplicitPermissions := false)
          g.canPaySpellCostFromSources p spell cost (fromHand := false) (prop? := some prop)
        | none => true
      let pool := if affordable.isEmpty then idxs else affordable
      let best := pool.foldl (fun best i =>
        if (optMana (options[i.val]'i.isLt)).manaValue < (optMana (options[best.val]'best.isLt)).manaValue then i else best)
        (pool.headD zeroIdx)
      .chooseMode best.val
    else
      .chooseMode (idxs.headD zeroIdx).val

@[noinline] def defaultChooseOptionAction (g : Game) (p : PlayerId)
    (kind : OptionChoiceKind) (forAgent : Bool) : Action :=
  match kind with
  | .mode target available _ =>
    match target with
    | .interp isLibrary _ _ _ defaultIdx _ =>
      if isLibrary then
        if defaultIdx == 0 then .chooseTop else .chooseBottom
      else
        match available[0]? with
        | some m => .chooseMode (if available.contains defaultIdx then defaultIdx else m)
        | none => .chooseMode defaultIdx
    | .stackTrigger objId minTotal _ chosen =>
      match g.findObject? objId with
      | none => if chosen.size ≥ minTotal then .decline else .chooseMode 0
      | some obj =>
        let modes := g.triggerModesOf obj
        match (List.range modes.size).find? (fun i =>
            !chosen.contains i && modes[i]?.any (g.triggerModeChoosable p obj)) with
        | some i => .chooseMode i
        | none => .decline
    | .stackTriggerUnused .. =>
      match available[0]? with
      | some m => .chooseMode m
      | none => .decline
    | .replaceDraw optional .. =>
      if optional then .decline else .chooseMode 0
    | .meldLibraryOrder .. => .chooseMode 0
  | .subtype types .. =>
    if types.isEmpty then .decline else .chooseMode 0
  | .cardType opts _ =>
    if opts.isEmpty then .decline else .chooseMode 0
  | .parity _ | .landOrNonland _ | .leftOrRight _ => .chooseMode 0
  | .keyword _ options _ =>
    if options.isEmpty then .decline else .chooseMode 0
  | .player players .. =>
    if players.isEmpty then .decline else .chooseMode 0
  | .chooseTransformOpponent _ opponents =>
    if opponents.isEmpty then .decline else .chooseMode 0
  | .color manaLeft _ _ addSpec =>
    if manaLeft > 0 && addSpec.options.isEmpty then .decline else .chooseMode 0
  | .chooseCommanderColor .. => .chooseMode 0
  | .counterKind tid kinds _ chosen .. =>
    let validIdx? := kinds.findIdx? fun k =>
      let usedK := (chosen.filter (fun (id', k') => id' == tid && k' == k)).size
      (g.findObject? tid).any (fun o => o.status.counterCount k > usedK)
    match validIdx? with
    | some idx => .chooseMode idx
    | none => .decline
  | .counterModify targetId kinds mode =>
    match g.findObject? targetId with
    | none => .decline
    | some o =>
      match mode with
      | .removeCounters lo _ chosen _ =>
        if chosen.size ≥ lo then .decline
        else
          let validIdx? := kinds.findIdx? fun k =>
            o.status.counterCount k > (chosen.filter (· == k)).size
          match validIdx? with
          | some idx => .chooseMode idx
          | none => .decline
      | .putAnother _ =>
        let validIdx? := kinds.findIdx? fun k =>
          o.status.counterCount k > 0
        match validIdx? with
        | some idx => .chooseMode idx
        | none => .decline
      | .putChoice _ =>
        if kinds.isEmpty then .decline else .chooseMode 0
      | .moveCountersTo _ _ maxCount _ remKinds remSources _ minTotal movedSoFar =>
        if remKinds.isEmpty && remSources.isEmpty && movedSoFar < minTotal then
          .chooseMode (min (minTotal - movedSoFar) maxCount)
        else .decline
      | .moveOneAnyTo destId _ =>
        match g.findObject? destId with
        | none => .decline
        | some dst =>
          let validIdx? := kinds.findIdx? fun k =>
            o.status.counterCount k > 0 && !g.cantPutCountersOn dst k 1
          match validIdx? with
          | some idx => .chooseMode idx
          | none => .decline
      | .putUpTo _ _ _ => .decline
  | .attackTarget remaining optional _ =>
    if optional then .decline
    else
      match remaining[0]?.bind g.findObject? with
      | some o =>
        if o.isOnBattlefield && o.status.attacking && !(g.legalReselectAttackTargets o).isEmpty then
          .chooseMode 0
        else .decline
      | none => .decline
  | .assistPlayer _ => .decline
  | .targetChooser candidates => if candidates.isEmpty then .decline else .chooseMode 0
  | .assistManaWindow => .decline
  | .payBlockTax _ _ tax _ _ =>
    if (g.findPlayer? p).any (fun pl => pl.manaPool.canPay (ManaCost.ofGeneric tax)) then .accept
    else .decline
  | .assistPay _ => .decline
  | .secretBid .. => .chooseMode 0
  | .secretBidWinner tied _ => if tied.isEmpty then .decline else .chooseMode 0
  | .demonstrateOpponent _ opps => if opps.isEmpty then .decline else .chooseMode 0
  | .attachAuraToPlayer _ opps _ _ => if opps.isEmpty then .decline else .chooseMode 0
  | .flashbackCost options =>
    if h : options.size = 0 then .decline
    else
      let allIdxs := List.finRange options.size
      let playableIdxs := allIdxs.filter fun i =>
        !Game.flashbackRequiresDiscard (options[i.val]'i.isLt) || !(g.discardableHandIds p).isEmpty
      let idxs := if playableIdxs.isEmpty then allIdxs else playableIdxs
      let zeroIdx : Fin options.size := ⟨0, Nat.pos_of_ne_zero h⟩
      if forAgent then
        let best := idxs.foldl (fun best i =>
          if (options[i.val]'i.isLt).mana.manaValue < (options[best.val]'best.isLt).mana.manaValue then i else best)
          (idxs.headD zeroIdx)
        .chooseMode best.val
      else
        .chooseMode (idxs.headD zeroIdx).val
  | .harmonizeCost options =>
    if h : options.size = 0 then .decline
    else if forAgent then
      let zeroIdx : Fin options.size := ⟨0, Nat.pos_of_ne_zero h⟩
      let best := (List.finRange options.size).foldl (fun best i =>
        if (options[i.val]'i.isLt).mana.manaValue < (options[best.val]'best.isLt).mana.manaValue then i else best)
        zeroIdx
      .chooseMode best.val
    else
      .chooseMode 0
  | .sneakCost options =>
    if h : options.size = 0 then .decline
    else if forAgent then
      let zeroIdx : Fin options.size := ⟨0, Nat.pos_of_ne_zero h⟩
      let best := (List.finRange options.size).foldl (fun best i =>
        if (options[i.val]'i.isLt).manaValue < (options[best.val]'best.isLt).manaValue then i else best)
        zeroIdx
      .chooseMode best.val
    else
      .chooseMode 0
  | .staticAltCost options =>
    if h : options.size = 0 then .decline
    else if forAgent then
      let zeroIdx : Fin options.size := ⟨0, Nat.pos_of_ne_zero h⟩
      let rank (opt : StaticAltCostOption) : Nat × Nat × Nat :=
        let nonMana := (opt.cost.items.filter (fun | .mana _ => false | _ => true)).size
        (opt.cost.mana.manaValue, opt.cost.payLife, nonMana)
      let best := (List.finRange options.size).foldl (fun best i =>
        let rI := rank (options[i.val]'i.isLt)
        let rB := rank (options[best.val]'best.isLt)
        if rI.1 < rB.1 || (rI.1 == rB.1 && (rI.2.1 < rB.2.1 || (rI.2.1 == rB.2.1 && rI.2.2 < rB.2.2))) then i
        else best)
        zeroIdx
      .chooseMode best.val
    else
      .chooseMode 0
  | .warpCost options | .blitzCost options | .dashCost options | .moreThanMeetsTheEyeCost options | .spectacleCost options | .freerunningCost options | .surgeCost options | .prowlCost options =>
    if h : options.size = 0 then .decline
    else if forAgent then
      let zeroIdx : Fin options.size := ⟨0, Nat.pos_of_ne_zero h⟩
      let best := (List.finRange options.size).foldl (fun best i =>
        if (options[i.val]'i.isLt).mana.manaValue < (options[best.val]'best.isLt).mana.manaValue then i else best)
        zeroIdx
      .chooseMode best.val
    else
      .chooseMode 0
  | .plotCost _ options =>
    if h : options.size = 0 then .decline
    else if forAgent then
      let zeroIdx : Fin options.size := ⟨0, Nat.pos_of_ne_zero h⟩
      let best := (List.finRange options.size).foldl (fun best i =>
        let ci := options[i.val]'i.isLt
        let cb := options[best.val]'best.isLt
        if ci.1.manaValue < cb.1.manaValue || (ci.1.manaValue == cb.1.manaValue && ci.2 < cb.2) then i
        else best) zeroIdx
      .chooseMode best.val
    else
      .chooseMode 0
  | .emergeCost options =>
    if h : options.size = 0 then .decline
    else if forAgent then
      let zeroIdx : Fin options.size := ⟨0, Nat.pos_of_ne_zero h⟩
      let best := (List.finRange options.size).foldl (fun best i =>
        if (options[i.val]'i.isLt).cost.mana.manaValue < (options[best.val]'best.isLt).cost.mana.manaValue then i else best)
        zeroIdx
      .chooseMode best.val
    else
      .chooseMode 0
  | .graveyardCastPermission options =>
    defaultGyCastPermAction g p options forAgent
  | .payLifeAmount _ _ | .payPlayerCounters .. | .payManaX _ _ _ _ | .collectEvidenceX _ _ => .decline
  | .numberRange lo _ _ => .chooseMode lo
  | .chooseNamedCopyCard _ options =>
    if options.isEmpty then .decline else .chooseMode 0
  | .cardName _ _ landsOnly creaturesOnly _ _ =>
    let pick :=
      if landsOnly then
        (g.battlefield.find? g.isLand).map g.name |>.getD "Plains"
      else if creaturesOnly then
        (g.battlefield.find? fun o => g.isCreature o && (g.controllerOf o).any (· != p)).map g.name
          |>.orElse (fun _ => (g.battlefield.find? g.isCreature).map g.name)
          |>.getD "Grizzly Bears"
      else
        ((g.permanentsOf p).find? g.isCreature).map g.name
          |>.orElse (fun _ => (g.battlefield.find? g.isCreature).map g.name)
          |>.getD "Grizzly Bears"
    .chooseName pick
  | .tapOrUntap objectIds _ _ =>
    match objectIds[0]?.bind g.findObject? with
    | some o =>
      if o.status.tapped && g.controlledBy o p then .chooseMode 1 else .chooseMode 0
    | none => .chooseMode 0
  | .searchHandOrGraveyard .. => .chooseMode 0
  | .searchHandOrBattlefield .. => .chooseMode 1
  | .gollumChooseKind .. => .chooseMode 0
  | .gollumChooseOpponent _ _ opps => if opps.isEmpty then .decline else .chooseMode 0
  | .gollumOppGuess .. => .chooseMode 0
  | .equipFreeAlt .. => .chooseMode 0
  | .eachMayDiscardHandAndDraw .. => .decline
  | .drawUpTo maxCards _ _ _ =>
    let avail := min maxCards (((g.findPlayer? p).map (·.library.size)).getD 0)
    if avail == 0 then .decline else .chooseMode avail
  | .optionalBehold _ | .optionalBlight _ | .optionalCollectEvidence _ | .optionalWaterbend _ | .optionalChooseTypeBehold _ | .entwine _ | .offspring _ _ _ | .buyback _ | .miracleReveal _ _ => .decline
  | .distributeCounters _ _ cands _ _ => if cands.isEmpty then .decline else .chooseMode 0
  | .divideDamageAtResolution _ _ _ cands _ _ => if cands.isEmpty then .decline else .chooseMode 0
  | .damageRecipient cands .. => if cands.isEmpty then .decline else .chooseMode 0
  | .removeCountersAmong opts _ _ _ exactCount =>
    if exactCount && !opts.isEmpty then .chooseMode 0 else .decline
  | .clashOpponent _ opps _ => if opps.isEmpty then .decline else .chooseMode 0
  | .fatesealOpponent _ opps _ => if opps.isEmpty then .decline else .chooseMode 0
  | .clashPlacement .. => .chooseMode 0
  | .muldrothaType opts => if opts.isEmpty then .decline else .chooseMode 0
  | .auguryType opts => if opts.isEmpty then .decline else .chooseMode 0
  | .redistributeLife _ avail _ assigned _ =>
    if avail.isEmpty && assigned.isEmpty then .decline else .chooseMode 0
  | .endure .. => .chooseMode 0
  | .madnessCost .. => .decline
  | .spliceCards .. => .decline
  | .siegeProtector _ opps _ => if opps.isEmpty then .decline else .chooseMode 0
  | .mutateCost opts => if opts.isEmpty then .decline else .chooseMode 0
  | .mutateOverOrUnder .. => .chooseMode 0
  | .secretChooseOpponent _ _ opps _ => if opps.isEmpty then .decline else .chooseMode 0
  | .secretCouncilVoteOtherPlayer .. => .chooseMode 0
  | .secretCouncilVotePlayer .. => .chooseMode 0
  | .seventhDoctorGuess .. => .chooseMode 0
  | .toymakerChooseNumber _ avail _ _ => if avail.isEmpty then .decline else .chooseMode 0
  | .toymakerChooseOpponent _ _ _ opps _ => if opps.isEmpty then .decline else .chooseMode 0
  | .toymakerOppGuess .. => .chooseMode 0
  | .chooseNamedAnchor opts _ _ => if opts.isEmpty then .decline else .chooseMode 0
  | .susanPlaneswalkOrder .. => .chooseMode 0
  | .ignorePlanarDieRoll .. => .chooseMode 0
  | .thePitTokenChoice .. => .chooseMode 0
  | .secretBinaryChoiceDamage .. => .chooseMode 0
  | .extraSurveil .. => .chooseMode 1

@[noinline] private def defaultPayProposalCostAction (g : Game) (p : PlayerId)
    (sourceId : ObjectId) (kind : ProposalCostKind) (forAgent : Bool) : Action :=
  match kind with
  | .costPicks picks _ =>
    let tapSrc := g.proposedSpell.any (·.tapSource)
    let untapSrc := g.proposedSpell.any (fun prop => prop.untapSource && !prop.untapSourcePaid)
    let sacSrc :=
      g.proposedSpell.any fun prop =>
        prop.sacrificeSource ||
          prop.activation.any (fun a => a.cost.sacrificeSource || a.cost.exileSourceFromBattlefield)
    let discSrc :=
      g.proposedSpell.any fun prop =>
        prop.discardSource ||
          prop.activation.any (fun a => a.cost.discardSource || a.cost.exileSourceFromHand)
    let exileGySrc :=
      g.proposedSpell.any fun prop =>
        prop.activation.any (fun a => a.cost.exileSourceFromGraveyard)
    if picks.isEmpty then .decline
    else
      let allPicks := costPicksWithSacrificeOther picks (g.proposedSpell.any (·.needsSacrificeOther))
      match g.firstPayableCostPickSlice? p (some sourceId) allPicks
          (tapSource := tapSrc) (sacrificeOrExileSource := sacSrc)
          (discardOrExileHandSource := discSrc)
          (exileGraveyardSource := exileGySrc)
          (untapSource := untapSrc) with
      | some chosen => .choosePermanents chosen
      | none => .decline
  | .counterKinds _ _ tid kinds _ chosen =>
    if !g.proposalCostPromptStillPayable p (.resolutionChoice p (.payProposalCost sourceId kind)) then
      .decline
    else
      let validIdx? := kinds.findIdx? fun k =>
        let usedK := (chosen.filter (fun (id', k') => id' == tid && k' == k)).size
        (g.findObject? tid).any (fun o => o.status.counterCount k > usedK)
      match validIdx? with
      | some idx => .chooseMode idx
      | none => .decline
  | .crew _ n =>
    let tapSrc := g.proposedSpell.any (·.tapSource)
    let untapSrc := g.proposedSpell.any (fun prop => prop.untapSource && !prop.untapSourcePaid)
    let sacSrc :=
      g.proposedSpell.any fun prop =>
        prop.sacrificeSource ||
          prop.activation.any (fun a => a.cost.sacrificeSource || a.cost.exileSourceFromBattlefield)
    let discSrc :=
      g.proposedSpell.any fun prop =>
        prop.discardSource ||
          prop.activation.any (fun a => a.cost.discardSource || a.cost.exileSourceFromHand)
    let allPicks :=
      costPicksWithSacrificeOther
        ((g.proposedSpell.bind (·.activation)).map costPicksOf |>.getD #[])
        (g.proposedSpell.any (·.needsSacrificeOther))
    let manaSrcs := g.manaSources p
    let exclSelf := ((g.proposedSpell.bind (·.activation)).map (fun a => crewExcludesSelf a.cost)).getD true
    let filterExclSelf := exclSelf || tapSrc
    let cands := ((g.creaturesControlledBy p).filter (fun c =>
      (!filterExclSelf || c.id != sourceId) && !c.status.tapped)).qsort
      (fun a b =>
        let aNonMana := !manaSrcs.any (·.1.id == a.id)
        let bNonMana := !manaSrcs.any (·.1.id == b.id)
        if aNonMana != bNonMana then aNonMana else g.power a > g.power b)
    match g.firstPayableCrewSelection? p sourceId n allPicks
        (tapSource := tapSrc) (sacrificeOrExileSource := sacSrc)
        (discardOrExileHandSource := discSrc) (orderedCands? := some cands)
        (excludeSelf := exclSelf) (untapSource := untapSrc) with
    | some picked => .choosePermanents picked
    | none => .decline
  | .zemoBoastExile _ =>
    let col :=
      match g.findObject? sourceId <|> g.proposedSpell.map (·.original) with
      | some src => TextChange.applyColor (g.evalLayer3 src) .black
      | none => .black
    let cands := (((g.findPlayer? p).map (·.graveyard)).getD #[]).filter (fun id =>
      (g.findObject? id).any (fun card => isDiscardableCard card && (g.colors card).contains col))
    if g.canPayZemoBoast p cands col then .choosePermanents cands else .decline
  | .teamworkCreatures need =>
    let picked := g.pickTeamworkCreatures p need
    let total := picked.foldl (fun acc id => acc + ((g.findObject? id).map g.power |>.getD 0)) 0
    if total < (need : Int) then .decline else .choosePermanents picked
  | .sacrificeArtifactOrCreature =>
    match (g.sacrificeCreatureOrArtifactChoices p sourceId)[0]? with
    | some sac => .sacrifice sac.id
    | none => .decline
  | .discardCard filter? =>
    match (g.discardableHandIdsMatching p filter?).back? with
    | some id => .discard id
    | none => .decline
  | .beholdQuality quality _ =>
    match (g.beholdQualityCandidates p quality)[0]? with
    | some id => .choosePermanents #[id]
    | none => .decline
  | .delve maxCards =>
    if !forAgent || maxCards == 0 then .decline
    else
      let gy := (((g.findPlayer? p).map (·.graveyard)).getD #[]).filter (fun id => (g.findObject? id).any isDiscardableCard)
      let take := min maxCards gy.size
      if take == 0 then .decline
      else .choosePermanents (gy.extract 0 take)
  | .waterbend _ => .decline
  | .harmonizeTap =>
    if !forAgent then .decline
    else
      match g.proposedSpell with
      | some prop =>
        if prop.cost.genericCount == 0 then .decline
        else
          let manaSrcs := g.manaSources p
          let cands := ((g.permanentsOf p).filter fun o =>
            g.isCreature o && !o.status.tapped && (g.power o).toNat > 0).qsort fun a b =>
              let aNonMana := !manaSrcs.any (·.1.id == a.id)
              let bNonMana := !manaSrcs.any (·.1.id == b.id)
              if aNonMana != bNonMana then aNonMana else g.power a > g.power b
          match cands[0]? with
          | some best => .choosePermanents #[best.id]
          | none => .decline
      | none => .decline
  | .havePlayerGainLife _ opponents =>
    match opponents.findIdx? (fun opp => g.stillInGame opp && !g.playerCantGainLife opp) with
    | some idx => .chooseMode idx
    | none => .decline

/-- A legal default answer to `choice` for `p`. When `forAgent := false`
(`applyIdle`), uses conservative defaults; when `forAgent := true`
(`Agent.choose`), applies the heuristic agent's acceptance/cast preferences. -/
def defaultChoiceAction (g : Game) (p : PlayerId) (choice : ResolutionChoice)
    (forAgent : Bool := false) : Action :=
  match choice with
  | .chooseBool _ cost? maxTimes defaultAns _ sourceId guard =>
    defaultChooseBoolAction g p cost? maxTimes defaultAns sourceId guard forAgent
  | .chooseObjects spec =>
    defaultChooseObjectsAction g p spec forAgent
  | .orderObjects ids .. => .choosePermanents ids
  | .chooseOption kind =>
    defaultChooseOptionAction g p kind forAgent
  | .castDuringResolution spec =>
    let shouldTry := if forAgent then spec.agentTryCast || spec.defaultTryCast else spec.defaultTryCast
    if !shouldTry then .decline
    else
      let searchList := if spec.isLookedLibrary then spec.eligible.reverse else spec.eligible
      (searchList.findSome? (defaultResolutionCastAction? g p spec · (forAgent := forAgent))).getD .decline
  | .retargetStackObjects targets slotIdx staged _ mustChange =>
    if !mustChange then .decline
    else
      match targets[0]? with
      | none => .decline
      | some c =>
        match g.findObject? c, g.stackEntry? c with
        | some obj, some e =>
          if h : slotIdx < e.targets.size then
            let curT := e.targets[slotIdx]
            let baseStaged := if staged.isEmpty then e.targets else staged
            let spec := g.targetSpecOf obj
            let selfSource := obj.sourceId.orElse (fun _ => if obj.zone == .stack then some obj.id else none)
            let selfStackId := if obj.zone == .stack then some obj.id else none
            let totalPos := e.targets.size + e.skippedOptionalSlots.size
            let posIndices : Array Nat :=
              if e.skippedOptionalSlots.isEmpty then (List.range e.targets.size).toArray
              else ((List.range totalPos).filter (fun s => !e.skippedOptionalSlots.contains s)).toArray
            let actualPos := posIndices[slotIdx]?.getD slotIdx
            let stagedSlots := Game.targetSlotsForPosIndices spec posIndices baseStaged
            let legal := g.legalTargetsForSlot e.controller (spec.slotAtPos actualPos) selfSource selfStackId stagedSlots
            match legal.find? (fun t =>
                t != curT &&
                  (slotIdx + 1 < e.targets.size ||
                    g.validTargetArrayForEntry e obj spec (baseStaged.setIfInBounds slotIdx t) (allowUnchangedIllegal := true))) with
            | some (.permanent oid) | some (.card oid) => .choosePermanents #[oid]
            | some (.player pid) => .chooseMode pid.idx
            | none => .decline
          else .decline
        | _, _ => .decline

  | .payProposalCost sourceId kind =>
    defaultPayProposalCostAction g p sourceId kind forAgent
  | .chooseEnteringAttackTarget remaining .. =>
    match remaining[0]? with
    | some item => if item.options.isEmpty then .decline else .chooseMode 0
    | none => .decline

end Game
end Mtg.Engine
