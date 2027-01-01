import Mtg.Engine.Agent.Strategy

/-!
# Azorius Momo vs. 4c Control Matchup Strategies (`Mtg.Demo.MatchupStrategy`)

Deck-specific and card-specific optimal playing strategies for the
Azorius Momo vs. 4c Control Standard matchup (both Game 1 and post-sideboard
configurations).

All general agent strategy types, mana-source solvers, targeting/scoring
combinators, and combat helpers live in `Mtg.Engine.Agent.Strategy`; this demo
module supplies only matchup-specific card evaluations, sequencing priorities,
and sideboard-aware counterplay, and is selected by `Mtg.Demo.Cli.demoStrategyFor`
only when an Azorius Momo deck is playing directly against a 4c Control deck.
-/

namespace Mtg.Demo

open Mtg.Engine
open Mtg.Engine.Game
open Mtg.Engine.Agent

/-- Side of the Azorius Momo vs. 4c Control Standard matchup. -/
inductive AzoriusMomoCtrlSide where
  | azoriusMomo
  | fourColorControl
deriving Repr, BEq, DecidableEq

/-! ### 1. Shared Card-Name & Matchup Evaluation Tables -/

private def controlsNamed (g : Game) (p : PlayerId) (nm : String) : Bool :=
  controlsPermanentMatching g p (·.printed.name == nm)

private def handHasNamed (g : Game) (p : PlayerId) (nm : String) : Bool :=
  handHasMatching g p (·.printed.name == nm)

private def isMomoLandName (n : String) : Bool :=
  n == "Plains" || n == "Island" || n == "Hallowed Fountain" ||
  n == "Floodfarm Verge" || n == "Gleaming Bastion" || n == "Multiversal Passage"

private def isCtrlLandName (n : String) : Bool :=
  n == "Plains" || n == "Island" || n == "Hallowed Fountain" || n == "Steam Vents" ||
  n == "Sacred Foundry" || n == "Godless Shrine" || n == "Multiversal Passage" ||
  n == "Great Hall of the Biblioplex" || n == "Gloomlake Verge" || n == "Sunbillow Verge" ||
  n == "Shattered Sanctum" || n == "Stormcarved Coast" || n == "Sundown Pass" ||
  n == "Cori Mountain Monastery" || n == "Mistrise Village"

private def preferTapMomoLast (o : GameObject) : Bool :=
  o.printed.name == "Momo, Friendly Flier"

private def threatScoreForMatchup (g : Game) (o : GameObject) : Int :=
  let nm := o.printed.name
  let pow := max 0 (g.power o)
  let tgh := max 0 (g.toughness o)
  let base : Int :=
    if nm == "Quantum Riddler" then 100
    else if nm == "The Theorist, Jace Beleren" then 98
    else if nm == "Emeritus of Ideation" then 96
    else if nm == "Thor, God of Thunder" then 94
    else if nm == "Clarion Conqueror" then 92
    else if nm == "Sage of the Skies" then 75
    else if nm == "Guiding Hydra" then 72
    else if nm == "Momo, Friendly Flier" then 65
    else if nm == "Starfield Shepherd" then 62
    else if nm == "Steamcore Scholar" then 60
    else if nm == "The Wondrous Wasp" then 52
    else if nm == "Nurturing Pixie" then 42
    else 30
  base + pow * 6 + tgh * 2 +
    (if g.hasDoubleStrike o then 60 else 0) +
    (if g.hasLifelink o then 20 else 0) +
    (if isWarpedPermanent g o then -25 else 0)

private def counterPriorityForCtrl (o : GameObject) : Int :=
  match o.printed.name with
  | "The Theorist, Jace Beleren" => 100
  | "Daydream" => 96
  | "Practiced Offense" => 92
  | "Quantum Riddler" => 90
  | "Clarion Conqueror" => 85
  | "Spell Pierce" | "Spider-Sense" | "Disdainful Stroke" => 82
  | "Sage of the Skies" => 78
  | "Steamcore Scholar" => 72
  | "Starfield Shepherd" => 70
  | "Guiding Hydra" => 65
  | "The Wondrous Wasp" => 58
  | "Momo, Friendly Flier" => 50
  | "Ghost Vacuum" => 45
  | "Nurturing Pixie" => 30
  | "Springleaf Drum" => 15
  | "Seam Rip" => 5
  | _ => 25

private def counterPriorityForMomo (g : Game) (o : GameObject) : Int :=
  let sn := stackObjectSourceName g o
  if o.triggeredAbility.isSome then
    match sn with
    | "Thor, God of Thunder" => 85
    | "Emeritus of Ideation" => 84
    | "Tablet of Discovery" => 74
    | _ => 15
  else
    match sn with
    | "Jeskai Revelation" => 100
    | "Day of Judgment" => 98
    | "Emeritus of Ideation" => 92
    | "Ancestral Recall" => 91
    | "Thor, God of Thunder" => 88
    | "Together as One" => 86
    | "Tablet of Discovery" => 84
    | "No More Lies" | "Negate" => 82
    | "Stock Up" => 80
    | "Strategic Betrayal" => 78
    | "Fire Magic" => 75
    | "Flashback" => 74
    | "Consult the Star Charts" => 70
    | "Sear" => 65
    | "Twinned Vision" => 45
    | "Inevitable Defeat" => 10
    | _ => 30

private def findPlayableFront (g : Game) (p : PlayerId) (nm : String) : Option GameObject :=
  (temporaryZonePlayable g p ++ g.handObjects p).find? fun o =>
    o.printed.name == nm && canPayFrontSpellWithExtras g p o

private def findPlayableGy (g : Game) (p : PlayerId) (nm : String) : Option GameObject :=
  (graveyardObjects g p).find? fun o =>
    o.printed.name == nm && canCastFlashbackWithExtras g p o

/-! ### 2. Azorius Momo Strategy (vs. 4c Control) -/

/-- London mulligan keep heuristic for Azorius Momo against 4c Control. -/
def shouldKeepAzoriusMomo (g : Game) (p : PlayerId) : Bool :=
  let mulls := playerMulligansTaken g p
  if mulls >= 3 then true
  else
    let hand := g.handObjects p
    let lands := hand.filter fun o => isMomoLandName o.printed.name
    let nLands := lands.size
    let hasMomo := hand.any (·.printed.name == "Momo, Friendly Flier")
    let hasDrum := hand.any (·.printed.name == "Springleaf Drum")
    let hasWhite := lands.any fun l => l.printed.name != "Island"
    let hasEarlyThreat := hand.any fun o =>
      let n := o.printed.name
      n == "Momo, Friendly Flier" || n == "Quantum Riddler" || n == "Starfield Shepherd" ||
      n == "Sage of the Skies" || n == "Steamcore Scholar" || n == "The Wondrous Wasp" ||
      n == "Clarion Conqueror" || n == "Nurturing Pixie"
    if mulls == 0 then
      if nLands >= 2 && nLands <= 4 && hasWhite && hasEarlyThreat then true
      else if nLands == 1 && hasWhite && hasMomo && hasDrum && hasEarlyThreat then true
      else false
    else if mulls == 1 then
      (nLands >= 2 && nLands <= 4 && hasEarlyThreat) ||
        (nLands == 1 && hasWhite && (hasMomo || hasDrum))
    else
      nLands >= 1 && nLands <= 5

private def keepScoreAzoriusMomo (hand : Array GameObject) (o : GameObject)
    (seenNames : Array String) : Int :=
  let n := o.printed.name
  let nLands := (hand.filter fun c => isMomoLandName c.printed.name).size
  let hasWarp := hand.any fun c =>
    c.printed.name == "Quantum Riddler" || c.printed.name == "Starfield Shepherd"
  let isDup := seenNames.contains n
  if isMomoLandName n then
    if nLands > 3 then
      if n == "Plains" && !seenNames.contains "Plains" then 75
      else if n == "Hallowed Fountain" && !seenNames.contains "Hallowed Fountain" then 80
      else 15
    else if n == "Hallowed Fountain" then 92
    else if n == "Plains" then 90
    else if n == "Floodfarm Verge" then 86
    else 82
  else if n == "Seam Rip" then 1
  else if n == "Guiding Hydra" then 12
  else if n == "Erode" then 18
  else if n == "Nurturing Pixie" then if hasWarp then 45 else 22
  else if n == "Momo, Friendly Flier" then if isDup then 20 else 100
  else if n == "Quantum Riddler" then 98
  else if n == "Daydream" then if hasWarp && !isDup then 95 else if isDup then 25 else 38
  else if n == "Starfield Shepherd" then 88
  else if n == "Sage of the Skies" then 86
  else if n == "Steamcore Scholar" then 80
  else if n == "The Theorist, Jace Beleren" then if isDup then 30 else 84
  else if n == "Spell Pierce" then if isDup then 40 else 78
  else if n == "Spider-Sense" then if isDup then 42 else 79
  else if n == "Disdainful Stroke" then 72
  else if n == "Clarion Conqueror" then 76
  else if n == "Ghost Vacuum" then 60
  else if n == "Springleaf Drum" then if isDup then 24 else 68
  else if n == "Practiced Offense" then if isDup then 28 else 65
  else if n == "The Wondrous Wasp" then 52
  else 40

private def momoLandColors (n : String) : Array Color :=
  match n with
  | "Plains" => #[.white]
  | "Island" => #[.blue]
  | "Hallowed Fountain" | "Floodfarm Verge" | "Gleaming Bastion" | "Multiversal Passage" =>
    #[.white, .blue]
  | _ => #[]

private def chooseBasicTypeAzoriusMomo (g : Game) (p : PlayerId) : CardSubtype :=
  let wCnt := countLandManaColor g p (.colored .white)
  let uCnt := countLandManaColor g p (.colored .blue)
  let handLands := (g.handObjects p).filter fun o =>
    isMomoLandName o.printed.name && o.printed.name != "Multiversal Passage"
  let handColorCnt (c : Color) : Nat :=
    (handLands.filter fun l => (momoLandColors l.printed.name).contains c).size
  let totW := wCnt + handColorCnt .white
  let totU := uCnt + handColorCnt .blue
  let needsUU := handHasNamed g p "The Theorist, Jace Beleren" ||
    handHasNamed g p "Quantum Riddler" ||
    (g.exiledPlayable p).any (·.printed.name == "Quantum Riddler")
  let needsU := needsUU || handHasNamed g p "Steamcore Scholar" ||
    handHasNamed g p "Spell Pierce" || handHasNamed g p "Spider-Sense" ||
    handHasNamed g p "Disdainful Stroke" || handHasNamed g p "The Wondrous Wasp"
  let needsWW := handHasNamed g p "Starfield Shepherd" ||
    (g.exiledPlayable p).any (·.printed.name == "Starfield Shepherd")
  if totW == 0 then .plains
  else if totU == 0 then .island
  else if uCnt == 0 && needsU then .island
  else if wCnt == 0 then .plains
  else if totU < 2 && needsUU then .island
  else if uCnt < 2 && needsUU then .island
  else if totW < 2 && needsWW then .plains
  else if wCnt < 2 then .plains
  else .island

private def momoRelevantTurnSpells (g : Game) (p : PlayerId) : Array (GameObject × Int) :=
  let opp := g.opponent p
  let myCs := g.creaturesControlledBy p
  let oppCs := g.creaturesControlledBy opp
  let hasWarped := myCs.any (isWarpedPermanent g)
  let hasMomo := controlsNamed g p "Momo, Friendly Flier"
  let lc := (playerLands g p).size
  let cands := temporaryZonePlayable g p ++ g.handObjects p
  let front := cands.filterMap fun o =>
    if g.isLand o then none
    else
      let w : Int :=
        match o.printed.name with
        | "Daydream" => if hasWarped || !myCs.isEmpty then 100 else 0
        | "Momo, Friendly Flier" => if !hasMomo then 98 else 0
        | "Quantum Riddler" => 96
        | "The Theorist, Jace Beleren" =>
          if !controlsNamed g p "The Theorist, Jace Beleren" then 94 else 0
        | "Sage of the Skies" => 92
        | "Starfield Shepherd" => 90
        | "Steamcore Scholar" => 88
        | "Practiced Offense" => if !myCs.isEmpty then 86 else 0
        | "Springleaf Drum" => if !controlsNamed g p "Springleaf Drum" then 84 else 0
        | "Clarion Conqueror" => 84
        | "Erode" =>
          if oppCs.any (fun c =>
              c.printed.name == "Emeritus of Ideation" || c.printed.name == "Thor, God of Thunder") then
            92
          else 0
        | "Spell Pierce" | "Spider-Sense" | "Disdainful Stroke" =>
          if !myCs.isEmpty || controlsNamed g p "The Theorist, Jace Beleren" || lc >= 2 then 82 else 0
        | "The Wondrous Wasp" => 78
        | "Ghost Vacuum" => if !controlsNamed g p "Ghost Vacuum" then 75 else 0
        | "Nurturing Pixie" => if hasWarped || myCs.isEmpty then 74 else 0
        | "Guiding Hydra" => if lc >= 2 then 72 else 0
        | _ => 0
      if w > 0 then some (o, w) else none
  let fb := (graveyardObjects g p).filterMap fun o =>
    if o.printed.name == "Daydream" && hasWarped then some (o, 98)
    else if o.printed.name == "Practiced Offense" && !myCs.isEmpty then some (o, 88)
    else none
  front ++ fb

private def pickBestLandAzoriusMomo (g : Game) (p : PlayerId)
    (lands : Array GameObject) : Option GameObject :=
  let lc := (playerLands g p).size
  let hasBasic := g.controlsBasicLand p
  let hasPI := controlsAnyLandSubtype g p #[.plains, .island]
  let wCnt := countLandManaColor g p (.colored .white)
  let uCnt := countLandManaColor g p (.colored .blue)
  let needU2 := uCnt < 2 &&
    (handHasNamed g p "The Theorist, Jace Beleren" || handHasNamed g p "Quantum Riddler" ||
      (g.exiledPlayable p).any (·.printed.name == "Quantum Riddler"))
  let needU1 := uCnt == 0 &&
    (needU2 || handHasNamed g p "Steamcore Scholar" || handHasNamed g p "Spell Pierce" ||
      handHasNamed g p "Spider-Sense" || handHasNamed g p "Disdainful Stroke" ||
      handHasNamed g p "The Wondrous Wasp")
  let needW1 := wCnt == 0
  let needW2 := wCnt < 2 &&
    (handHasNamed g p "Starfield Shepherd" || handHasNamed g p "Sage of the Skies" ||
      handHasNamed g p "Practiced Offense" || handHasNamed g p "Daydream")
  let hasT1Play :=
    lc == 0 &&
      (handHasNamed g p "Momo, Friendly Flier" || handHasNamed g p "Springleaf Drum" ||
        handHasNamed g p "Nurturing Pixie" || handHasNamed g p "Ghost Vacuum")
  let relSpells := momoRelevantTurnSpells g p
  let allowShock := playerLife g p > 4 && (lc >= 1 || hasT1Play)
  let scoreLand (l : GameObject) : Int :=
    let nm := l.printed.name
    let tempBonus : Int := if l.zone != .hand p then 50 else 0
    let (unlockW, freeUntapped) :=
      landPlayUnlockInfo g p l relSpells chooseBasicTypeAzoriusMomo (allowPayLife := allowShock)
    let cols := momoLandColors nm
    let colorBonus : Int :=
      (if cols.contains .white then
        (if needW1 then 46 else if needW2 then 26 else 0) else 0) +
      (if cols.contains .blue then
        (if needU1 then 46 else if needU2 then 34 else 0) else 0)
    let freeBonus : Int := if freeUntapped && unlockW > 0 then 20 else 0
    let base : Int :=
      match nm with
      | "Plains" => if !hasBasic then 100 else 80
      | "Island" =>
        if !hasBasic then 96
        else if needU1 || needU2 then 90
        else 72
      | "Floodfarm Verge" => if hasPI then 94 else 72
      | "Gleaming Bastion" => if hasBasic then 90 else 66
      | "Hallowed Fountain" => if !hasPI then 88 else 74
      | "Multiversal Passage" => 68
      | _ => 50
    tempBonus + unlockW + colorBonus + freeBonus + base
  bestByScore lands scoreLand

private def shouldPayShockLifeAzoriusMomo (choices : Array ReplacementId)
    (g : Game) (p : PlayerId) : Bool :=
  let life := playerLife g p
  if life <= 4 then false
  else
    let lc := (playerLands g p).size
    let myCs := g.creaturesControlledBy p
    let opp := g.opponent p
    let oppCs := g.creaturesControlledBy opp
    let relSpells := (momoRelevantTurnSpells g p).map (·.1)
    if lc == 0 then
      (g.handObjects p).any fun o =>
        let n := o.printed.name
        n == "Momo, Friendly Flier" || n == "Springleaf Drum" ||
        n == "Nurturing Pixie" || n == "Ghost Vacuum"
    else if shockReplacementUnlocksAnySpell g p choices relSpells then
      true
    else if life >= 8 then
      -- Account for Warp+Daydream, double-spelled Sage, Erode+Ward, Jace-2+Ward,
      -- and holding up countermagic alongside a proactive threat on turns 2-5.
      let hasMomo := controlsNamed g p "Momo, Friendly Flier"
      let hasCounter :=
        handHasNamed g p "Spell Pierce" || handHasNamed g p "Spider-Sense" ||
        handHasNamed g p "Disdainful Stroke"
      let unlocksWarpDaydream :=
        (lc == 2 || (lc == 1 && hasMomo)) &&
          (handHasNamed g p "Daydream" ||
            (graveyardObjects g p).any (·.printed.name == "Daydream")) &&
          (handHasNamed g p "Quantum Riddler" || handHasNamed g p "Starfield Shepherd")
      let unlocksDoubleSage :=
        lc >= 2 && lc <= 3 && handHasNamed g p "Sage of the Skies" &&
          (handHasNamed g p "Momo, Friendly Flier" || handHasNamed g p "Springleaf Drum" ||
            handHasNamed g p "Starfield Shepherd" || handHasNamed g p "Quantum Riddler" ||
            handHasNamed g p "Daydream")
      let unlocksCounterShield :=
        lc >= 1 && lc <= 5 && hasCounter &&
          (handHasNamed g p "The Theorist, Jace Beleren" || handHasNamed g p "Sage of the Skies" ||
            handHasNamed g p "Steamcore Scholar" || handHasNamed g p "Quantum Riddler" ||
            handHasNamed g p "Starfield Shepherd" || handHasNamed g p "Practiced Offense" ||
            !myCs.isEmpty)
      let unlocksWardKill :=
        oppCs.any (fun c => targetWardManaValue g c > 0) &&
          ((lc == 2 && handHasNamed g p "Erode") ||
            (controlsNamed g p "The Theorist, Jace Beleren" && lc <= 4))
      let unlocksFlashback :=
        !myCs.isEmpty &&
          ((graveyardObjects g p).any (·.printed.name == "Practiced Offense") ||
            (myCs.any (isWarpedPermanent g) &&
              (graveyardObjects g p).any (·.printed.name == "Daydream")))
      unlocksWarpDaydream || unlocksDoubleSage || unlocksCounterShield ||
        unlocksWardKill || unlocksFlashback
    else
      false

private def preserveSourceAzoriusMomo (g : Game) (p : PlayerId) (o : GameObject) : Bool :=
  let propCost := (g.proposedSpell.map (·.cost)).getD ManaCost.empty
  let propSrcId := g.proposedSpell.bind (·.sourceId)
  if propSrcId == some o.id then false
  else
    let cols := momoLandColors o.printed.name
    let hasBlueResp :=
      handHasNamed g p "Spell Pierce" || handHasNamed g p "Spider-Sense" ||
      handHasNamed g p "Disdainful Stroke" || handHasNamed g p "The Wondrous Wasp"
    let needsUU :=
      handHasNamed g p "The Theorist, Jace Beleren" || handHasNamed g p "Quantum Riddler" ||
      (g.exiledPlayable p).any (·.printed.name == "Quantum Riddler")
    let keepU :=
      cols.contains .blue &&
      countColoredInCost propCost .blue == 0 &&
      ((hasBlueResp && countOpenManaColor g p (.colored .blue) <= 1) ||
        (needsUU && countOpenManaColor g p (.colored .blue) <= 2 &&
          countOpenManaColor g p (.colored .white) >= 2))
    let hasWhiteFollowup :=
      handHasNamed g p "Daydream" || handHasNamed g p "Erode" ||
      handHasNamed g p "Practiced Offense" || handHasNamed g p "Momo, Friendly Flier" ||
      (graveyardObjects g p).any (fun c =>
        c.printed.name == "Daydream" || c.printed.name == "Practiced Offense")
    let keepW :=
      cols.contains .white &&
      countColoredInCost propCost .white == 0 &&
      countOpenManaColor g p (.colored .white) <= 1 &&
      hasWhiteFollowup
    keepU || keepW

private def chooseAlternativeCastAzoriusMomo (g : Game) (p : PlayerId)
    (choice : AlternativeCastChoice) : Option Action :=
  match g.proposedSpell with
  | none => none
  | some prop =>
    let spell := (g.findObject? prop.spellId).getD prop.original
    if choice == .warp then
      let canHard := canPaySpellWithExtraMana g p spell prop.cost
        (prop.original.zone == .hand p) (preferTapLast := preferTapMomoLast)
      let openM := estimatedOpenMana g p false
      let opp := g.opponent p
      let myCs := g.creaturesControlledBy p
      let myFlyPow := totalPower g (myCs.filter g.hasFlying)
      let oppCanWrath :=
        (playerLands g opp).size >= 4 ||
          ((playerLands g opp).size == 3 && countLandManaColor g opp (.colored .white) >= 1)
      let oppHasBigWall := (g.creaturesControlledBy opp).any fun c =>
        !c.status.tapped && g.hasFlying c && g.toughness c >= 5
      let oppOm := estimatedOpenMana g opp true
      let hasDaydreamCombo :=
        (handHasNamed g p "Daydream" ||
          (graveyardObjects g p).any (·.printed.name == "Daydream")) && openM >= 3
      let hasPixie := handHasNamed g p "Nurturing Pixie" && openM >= 3
      let hasCounter :=
        handHasNamed g p "Spell Pierce" || handHasNamed g p "Spider-Sense" ||
        handHasNamed g p "Disdainful Stroke"
      let cNeed : Nat :=
        if handHasNamed g p "Spell Pierce" && (playerLands g opp).size <= 5 then 1
        else if handHasNamed g p "Spider-Sense" && myCs.any (·.status.tapped) then 1
        else if handHasNamed g p "Spider-Sense" || handHasNamed g p "Disdainful Stroke" then 2
        else 0
      let overextNow :=
        oppCanWrath && !oppHasBigWall &&
          ((myFlyPow >= opponentLife g p && myCs.size >= 2) ||
            (myFlyPow * 2 >= opponentLife g p && myCs.size >= 2 && myFlyPow >= 6) ||
            (myFlyPow >= 7 && myCs.size >= 3) ||
            myCs.size >= 4)
      if !canHard then some (.announceAlternativeCast true)
      else if overextNow then some (.announceAlternativeCast true)
      else if hasCounter && cNeed > 0 && !myCs.isEmpty &&
          openM < prop.cost.manaValue + cNeed then
        some (.announceAlternativeCast true)
      -- When we can already hardcast, only Warp+Daydream if Control is tapped low
      -- (avoiding a 2-for-1 blowout from Inevitable Defeat / Negate / No More Lies on Daydream).
      else if (hasDaydreamCombo || hasPixie) && oppOm < 2 then
        some (.announceAlternativeCast true)
      else some (.announceAlternativeCast false)
    else if choice == .webSlinging then
      let tappedCs := (g.creaturesControlledBy p).filter (·.status.tapped)
      if tappedCs.isEmpty then some (.announceAlternativeCast false)
      else
        let canHard := canPaySpellWithExtraMana g p spell prop.cost true
          (preferTapLast := preferTapMomoLast)
        let fizzlesDefeat :=
          match topOpponentStackEntry? g p with
          | some (se, so) =>
            so.printed.name == "Inevitable Defeat" &&
              se.targets.any fun
                | .permanent tid => tappedCs.any (·.id == tid)
                | _ => false
          | none => false
        let hasBounceValue := tappedCs.any fun c =>
          isWarpedPermanent g c || c.printed.name == "Steamcore Scholar" ||
          c.printed.name == "The Wondrous Wasp"
        if !canHard || fizzlesDefeat || hasBounceValue then
          some (.announceAlternativeCast true)
        else
          some (.announceAlternativeCast false)
    else none

private def chooseTargetsAzoriusMomo (g : Game) (p : PlayerId) : Option Action :=
  match g.objectAwaitingTargets with
  | none => none
  | some spell =>
    let nm := stackObjectSourceName g spell
    let legal := g.legalProposedTargets p spell
    if legal.isEmpty then none
    else
      let opp := g.opponent p
      if nm == "Daydream" then
        let sc (o : GameObject) : Int :=
          let w : Int := if isWarpedPermanent g o then 100 else 0
          let b : Int :=
            match o.printed.name with
            | "Quantum Riddler" => 90
            | "Starfield Shepherd" => 75
            | "Steamcore Scholar" => 60
            | "The Wondrous Wasp" => 40
            | "Nurturing Pixie" => 30
            | "Sage of the Skies" => 25
            | "Momo, Friendly Flier" => 20
            | _ => 10
          w + b
        (bestPermanentTarget g legal sc).map .target
      else if nm == "Practiced Offense" then
        if legal.contains (.player p) then some (.target (.player p))
        else
          let sc (o : GameObject) : Int :=
            if g.controllerOf o != some p then -1000
            else
              let canSwing : Int := if !o.status.tapped && !o.status.summoningSick then 50 else 0
              let fly : Int := if g.hasFlying o then 20 else 0
              canSwing + fly + g.power o * 10
          (bestPermanentTarget g legal sc).map .target
      else if nm == "Erode" then
        let defeatTgt? :=
          match topOpponentStackEntry? g p with
          | some (se, so) =>
            if so.printed.name == "Inevitable Defeat" then
              se.targets.find? fun t => legal.contains t
            else none
          | none => none
        match defeatTgt? with
        | some t => some (.target t)
        | none =>
          let om := estimatedOpenMana g p false
          let oppLegal := legal.filter fun
            | .permanent oid =>
              (g.findObject? oid).any fun o =>
                g.controllerOf o == some opp && om >= 1 + targetWardManaValue g o
            | _ => false
          let oppTarget? := bestPermanentTarget g oppLegal fun o =>
            match o.printed.name with
            | "Emeritus of Ideation" => 100
            | "Thor, God of Thunder" => 95
            | "Great Hall of the Biblioplex" => 80
            | _ => 40 + g.power o * 5
          match oppTarget? with
          | some t => some (.target t)
          | none =>
            let ownSc (o : GameObject) : Int :=
              if isWarpedPermanent g o then 100 else -(g.power o * 10)
            (bestPermanentTarget g legal ownSc).map .target
      else if nm == "Nurturing Pixie" then
        let sc (o : GameObject) : Int :=
          if isWarpedPermanent g o && o.printed.name == "Quantum Riddler" then 100
          else if isWarpedPermanent g o && o.printed.name == "Starfield Shepherd" then 90
          else if o.printed.name == "Steamcore Scholar" then 75
          else if o.printed.name == "The Wondrous Wasp" then 65
          else if o.printed.name == "Springleaf Drum" then 55
          else -10
        match bestPositivePermanentTarget g legal sc with
        | some t => some (.target t)
        | none => some .decline
      else if nm == "The Wondrous Wasp" then
        let om := estimatedOpenMana g p false
        let oppLegal := legal.filter fun
          | .permanent oid =>
            (g.findObject? oid).any fun o =>
              g.controllerOf o == some opp && om >= targetWardManaValue g o
          | _ => false
        match bestPermanentTarget g oppLegal (fun o =>
            g.power o * 10 + (if !o.status.tapped then 20 else 0) +
              (if o.printed.name == "Emeritus of Ideation" ||
                  o.printed.name == "Thor, God of Thunder" then 60 else 0)) with
        | some t => some (.target t)
        | none => some .decline
      else if nm == "Seam Rip" then
        let oppLegal := legal.filter fun
          | .permanent oid => (g.findObject? oid).any (fun o => g.controllerOf o == some opp)
          | _ => false
        (bestPermanentTarget g oppLegal (threatScoreForMatchup g)).map .target
      else if nm == "Spell Pierce" || nm == "Spider-Sense" || nm == "Disdainful Stroke" then
        let oppLegal := legal.filter fun
          | .card oid =>
            (g.stackEntry? oid).any (·.controller != p) &&
              !isStackObjectTargetedBy g p oid &&
              (g.findObject? oid).any (fun o =>
                !g.isSpellUncounterable o ||
                  (nm == "Spider-Sense" && o.printed.name == "Inevitable Defeat"))
          | _ => false
        (bestCardTarget g oppLegal (counterPriorityForMomo g)).map .target
      else if nm == "Ghost Vacuum" then
        let sc (o : GameObject) : Int :=
          if o.owner == opp then
            match o.printed.name with
            | "Jeskai Revelation" => 100
            | "Day of Judgment" => 96
            | "Inevitable Defeat" => 92
            | "Twinned Vision" => 88
            | "Stock Up" => 84
            | "Together as One" => 80
            | "Fire Magic" => 76
            | "Sear" => 72
            | "Consult the Star Charts" => 68
            | _ => 40
          else if g.isCreature o then
            match o.printed.name with
            | "Quantum Riddler" => 55
            | "Starfield Shepherd" => 52
            | "Steamcore Scholar" => 50
            | "Sage of the Skies" => 48
            | _ => 35
          else 5
        (bestCardTarget g legal sc).map .target
      else if nm == "The Theorist, Jace Beleren" then
        let om := estimatedOpenMana g p false
        let oppLegal := legal.filter fun
          | .permanent oid =>
            (g.findObject? oid).any fun o =>
              g.controllerOf o == some opp && om >= targetWardManaValue g o &&
              o.printed.name != "Tablet of Discovery"
          | _ => false
        let sc (o : GameObject) : Int :=
          match o.printed.name with
          | "Emeritus of Ideation" => 100
          | "Thor, God of Thunder" => 95
          | "Great Hall of the Biblioplex" => 75
          | _ => 50
        match bestPermanentTarget g oppLegal sc with
        | some t => some (.target t)
        | none => some .decline
      else none

private def cardPickScoreAzoriusMomo (g : Game) (p : PlayerId) (o : GameObject) : Int :=
  let lc := (playerLands g p).size
  let n := o.printed.name
  if isMomoLandName n then
    if lc < 3 then 100
    else if lc == 3 && !g.controlsBasicLand p && (n == "Plains" || n == "Island") then 92
    else if lc == 3 then 72
    else if lc == 4 then 45
    else 10
  else if n == "Quantum Riddler" then 98
  else if n == "The Theorist, Jace Beleren" then 95
  else if n == "Sage of the Skies" then 90
  else if n == "Starfield Shepherd" then 88
  else if n == "Steamcore Scholar" then 85
  else if n == "Daydream" then
    if handHasNamed g p "Quantum Riddler" || handHasNamed g p "Starfield Shepherd" then 94 else 62
  else if n == "Practiced Offense" then 82
  else if n == "Momo, Friendly Flier" then
    if controlsNamed g p "Momo, Friendly Flier" then 30 else 86
  else if n == "Nurturing Pixie" then
    if (g.creaturesControlledBy p).any (isWarpedPermanent g) then 92 else 55
  else if n == "Guiding Hydra" then if lc >= 4 then 80 else 48
  else if n == "Spider-Sense" || n == "Spell Pierce" || n == "Disdainful Stroke" then 84
  else if n == "Clarion Conqueror" then 86
  else 35

private def discardScoreAzoriusMomo (g : Game) (p : PlayerId) (o : GameObject) : Int :=
  let n := o.printed.name
  let qualifies := g.isInstant o || g.isSorcery o || (g.isCreature o && g.hasFlying o)
  let qBonus : Int := if qualifies then 100 else 0
  let hand := g.handObjects p
  let hasWarpInHand := hand.any fun c =>
    c.printed.name == "Quantum Riddler" || c.printed.name == "Starfield Shepherd"
  let daydreamCount := (hand.filter (·.printed.name == "Daydream")).size
  let oppLands := (playerLands g (g.opponent p)).size
  let base : Int :=
    if n == "Practiced Offense" then 96
    else if n == "Seam Rip" then 92
    else if n == "Momo, Friendly Flier" && controlsNamed g p "Momo, Friendly Flier" then 88
    else if n == "Daydream" then
      if daydreamCount >= 2 || !hasWarpInHand || (playerLands g p).size >= 5 then 84 else 42
    else if n == "Spell Pierce" then
      if oppLands >= 7 then 82 else 14
    else if n == "Nurturing Pixie" then 76
    else if n == "Erode" then
      if oppLands >= 4 then 48 else 72
    else if n == "The Wondrous Wasp" then 44
    else if n == "Starfield Shepherd" then 40
    else if n == "Steamcore Scholar" then 38
    else if n == "Sage of the Skies" then 30
    else if n == "Quantum Riddler" then 10
    else if n == "Spider-Sense" || n == "Disdainful Stroke" then 8
    else if isMomoLandName n then if (playerLands g p).size >= 5 then 75 else 5
    else 20
  qBonus + base

private def chooseResolutionAzoriusMomo (g : Game) (p : PlayerId)
    (choice : ResolutionChoice) : Option Action :=
  match choice with
  | .chooseObjects spec =>
    let defeatTargetId? : Option ObjectId :=
      match topOpponentStackEntry? g p with
      | some (se, so) =>
        if so.printed.name == "Inevitable Defeat" then
          se.targets.findSome? fun | .permanent tid => some tid | _ => none
        else none
      | none => none
    let sacVal (o : GameObject) : Int :=
      if isWarpedPermanent g o then 5
      else if o.printed.isToken && g.power o <= 1 then 10
      else threatScoreForMatchup g o
    let bounceScore (o : GameObject) : Int :=
      if some o.id == defeatTargetId? then 1000
      else if isWarpedPermanent g o && o.printed.name == "Quantum Riddler" then 200
      else if isWarpedPermanent g o && o.printed.name == "Starfield Shepherd" then 180
      else if o.printed.name == "Steamcore Scholar" then 120
      else if o.printed.name == "The Wondrous Wasp" then 100
      else 50 - threatScoreForMatchup g o
    chooseScoredObjects g p spec
      (discardScoreAzoriusMomo g p) sacVal bounceScore (cardPickScoreAzoriusMomo g p)
      (preferSingleUnlessDiscard := true)
  | .chooseBool prompt cost? _ _ kind _ _ =>
    let pr := prompt.map Char.toLower
    match kind with
    | .interp true _ =>
      match cost? with
      | some c =>
        if c.mana.includesManaPayment then
          payManaOrTapWithExtras g p c.mana (preferTapLast := preferTapMomoLast)
        else some .accept
      | none => some .accept
    | _ =>
      if hasSubstr pr "remove a +1/+1 counter" then
        if (g.creaturesControlledBy p).size >= 2 then some .accept else some .decline
      else if hasSubstr pr "search your library for a basic land" then
        some .accept
      else none
  | .chooseOption (.keyword _ options _) =>
    let dsIdx? := options.findIdx? (· == .simple .doubleStrike)
    let llIdx? := options.findIdx? (· == .simple .lifelink)
    match dsIdx?, llIdx? with
    | some dsIdx, some llIdx =>
      if playerLife g p <= 6 then some (.chooseMode llIdx)
      else some (.chooseMode dsIdx)
    | _, _ => none
  | _ => none

private def chooseAttackersAzoriusMomo (g : Game) (p : PlayerId) : Option Action :=
  let cands := (g.creaturesControlledBy p).filter g.canAttack
  let opp := g.opponent p
  let oppFlyBlockers := ((g.creaturesControlledBy opp).filter fun b => !b.status.tapped).filter
    fun b => g.hasFlying b || g.hasReach b
  let flyDmg := (cands.filter g.hasFlying).foldl (fun acc c =>
    acc + max 0 (g.power c) * (if g.hasDoubleStrike c then 2 else 1)) 0
  let isLethalFlyers := oppFlyBlockers.isEmpty && flyDmg >= opponentLife g p
  let hasCounter :=
    handHasNamed g p "Spell Pierce" || handHasNamed g p "Spider-Sense" ||
    handHasNamed g p "Disdainful Stroke"
  let counterNeed : Nat :=
    if handHasNamed g p "Spell Pierce" && (playerLands g opp).size <= 5 then 1
    else if handHasNamed g p "Spider-Sense" || handHasNamed g p "Disdainful Stroke" then 2
    else 1
  let plainManaCnt := (g.manaSources p).size
  let hasSickUntapped := (g.creaturesControlledBy p).any fun c =>
    !c.status.tapped && !g.canAttack c
  let wantsCounterMana :=
    !isLethalFlyers &&
    !hasSickUntapped &&
    controlsNamed g p "Springleaf Drum" && !controlsNamed g p "Clarion Conqueror" &&
    hasCounter &&
    (!hasPlainOpenManaColor g p (.colored .blue) || plainManaCnt < counterNeed)
  let holdDrumId? : Option ObjectId :=
    if wantsCounterMana then
      let nonVig := (cands.filter fun c => !g.hasVigilance c).qsort fun a b =>
        g.power a < g.power b
      nonVig[0]?.map (·.id)
    else none
  chooseCombatAttackers g p (holdBackId? := holdDrumId?) (attackPlaneswalker := false)

private def choosePriorityAzoriusMomo (g : Game) (p : PlayerId) : Option Action := Id.run do
  let isMyTurn := g.activePlayer == p
  let isMain := g.step == .precombatMain || g.step == .postcombatMain
  let stackEmpty := g.stack.isEmpty
  if stackEmpty then
    if isMyTurn then
      if !isMain && g.step != Step.end then return some .pass
    else
      if g.step != Step.end && g.step != .beginningOfCombat && g.step != .declareAttackers then
        return some .pass
  let opp := g.opponent p
  let hand := g.handObjects p
  let myCs := g.creaturesControlledBy p
  let oppCs := g.creaturesControlledBy opp
  let om := estimatedOpenMana g p false
  let oppOm := estimatedOpenMana g opp true

  -- A. Stack non-empty: respond only when the top entry belongs to the opponent.
  if !stackEmpty then
    match topStackEntry? g with
    | none => return some .pass
    | some (se, so) =>
      if se.controller == p then return some .pass
      if isStackObjectTargetedBy g p so.id then return some .pass
      let sn := stackObjectSourceName g so
      let prio := counterPriorityForMomo g so
      if !so.triggeredAbility.isSome && sn == "Inevitable Defeat" then
        let targetedTapped := se.targets.any fun
          | .permanent tid => myCs.any (fun c => c.id == tid && c.status.tapped)
          | _ => false
        if targetedTapped then
          if let some ss := findPlayableFront g p "Spider-Sense" then
            return some (.cast ss.id)
        let targetedMine := se.targets.any fun
          | .permanent tid => myCs.any (fun c => c.id == tid)
          | _ => false
        if targetedMine then
          if let some er := findPlayableFront g p "Erode" then
            return some (.cast er.id)
        return some .pass
      -- Never waste a counterspell on an uncounterable spell (e.g. Mistrise Village).
      if !so.triggeredAbility.isSome && g.isSpellUncounterable so then
        return some .pass
      -- Contextual counter evaluation so we protect Jace / real boards while not
      -- burning Spider-Sense on low-impact 1-damage Fire Magic or unkicked Consult.
      let myCounterCount :=
        (hand.filter fun c =>
          c.printed.name == "Spell Pierce" || c.printed.name == "Spider-Sense" ||
          c.printed.name == "Disdainful Stroke").size
      let shouldCounter : Bool :=
        if so.triggeredAbility.isSome then
          prio >= 80
        else if sn == "Sear" then
          se.targets.any fun
            | .permanent tid =>
              (g.findObject? tid).any fun tgt =>
                g.controllerOf tgt == some p && !isWarpedPermanent g tgt &&
                (tgt.printed.name == "The Theorist, Jace Beleren" ||
                  tgt.printed.name == "Sage of the Skies" ||
                  tgt.printed.name == "Starfield Shepherd" ||
                  tgt.printed.name == "Steamcore Scholar" ||
                  tgt.printed.name == "Quantum Riddler" ||
                  g.power tgt >= 3 || myCs.size == 1)
            | _ => false
        else if sn == "Fire Magic" then
          let mode := (g.chosenModesOf so)[0]?.getD 0
          let dmg : Int := if mode == 2 then 3 else if mode == 1 then 2 else 1
          let killed := myCs.filter fun c =>
            !isWarpedPermanent g c && g.toughness c - c.status.damage <= dmg
          killed.size >= 2 || killed.any fun c =>
            c.printed.name == "Sage of the Skies" || c.printed.name == "Starfield Shepherd" ||
            c.printed.name == "Steamcore Scholar" || c.printed.name == "Clarion Conqueror" ||
            g.power c >= 3
        else if sn == "Strategic Betrayal" then
          let hasExpendable := myCs.any fun c =>
            isWarpedPermanent g c || (c.printed.isToken && g.power c <= 1)
          let gyHasFb := (graveyardObjects g p).any fun c =>
            c.printed.name == "Practiced Offense" || c.printed.name == "Daydream"
          !hasExpendable && (myCs.any (fun c => g.power c >= 2) || gyHasFb)
        else if sn == "Consult the Star Charts" then
          oppOm < 2 || g.wasKicked so.id || myCounterCount >= 2
        else if sn == "No More Lies" || sn == "Negate" then
          let protectsKey := se.targets.any fun
            | .card tid =>
              (g.findObject? tid).any fun o =>
                let tn := o.printed.name
                tn == "The Theorist, Jace Beleren" || tn == "Quantum Riddler" ||
                tn == "Sage of the Skies" || tn == "Practiced Offense" || tn == "Daydream" ||
                tn == "Steamcore Scholar" || tn == "Starfield Shepherd" ||
                tn == "Spell Pierce" || tn == "Spider-Sense" || tn == "Disdainful Stroke"
            | _ => false
          protectsKey && (sn == "Negate" || om < 3 || oppOm < 2)
        else
          prio >= 72
      if shouldCounter then
        let spCards := hand.filter (·.printed.name == "Spell Pierce")
        let canDoubleSp :=
          match spCards[0]? with
          | some sp =>
            spCards.size >= 2 &&
              canPaySpellWithExtraMana g p sp ⟨#[.colored .blue, .colored .blue]⟩
                true (some .hand) (preferTapLast := preferTapMomoLast)
          | none => false
        if !so.triggeredAbility.isSome && oppOm < 2 then
          if let some sp := findPlayableFront g p "Spell Pierce" then
            return some (.cast sp.id)
        if !so.triggeredAbility.isSome && g.objectManaValue so >= 4 then
          if let some ds := findPlayableFront g p "Disdainful Stroke" then
            return some (.cast ds.id)
        if g.isInstant so || g.isSorcery so || so.triggeredAbility.isSome then
          if sn != "Consult the Star Charts" || g.wasKicked so.id || myCounterCount >= 2 then
            if let some ss := findPlayableFront g p "Spider-Sense" then
              let canHardSs := canHardcastSpellWithExtras g p ss
              let hasCheapBounce := myCs.any fun c =>
                c.status.tapped &&
                (isWarpedPermanent g c || c.printed.name == "Steamcore Scholar" ||
                  c.printed.name == "The Wondrous Wasp" || c.printed.name == "Nurturing Pixie" ||
                  c.printed.name == "Momo, Friendly Flier" || c.printed.isToken)
              let worthWebSlingBig :=
                sn == "Day of Judgment" || sn == "Jeskai Revelation" || sn == "Ancestral Recall" ||
                sn == "Fire Magic" || sn == "Sear" || sn == "No More Lies" || sn == "Negate" ||
                so.triggeredAbility.isSome
              if canHardSs || hasCheapBounce || worthWebSlingBig then
                return some (.cast ss.id)
        if !so.triggeredAbility.isSome && oppOm < 4 && canDoubleSp then
          if let some sp := findPlayableFront g p "Spell Pierce" then
            return some (.cast sp.id)
      return some .pass

  -- B. Opponent's turn, stack empty: Flash Wasp on Emeritus/Thor before combat, Erode, Ghost Vacuum.
  else if !isMyTurn then
    if g.step == .beginningOfCombat then
      let hasAttackingBigThreat := oppCs.any fun c =>
        !c.status.tapped && !c.status.summoningSick &&
        (c.printed.name == "Emeritus of Ideation" || c.printed.name == "Thor, God of Thunder" ||
          (c.printed.name == "Great Hall of the Biblioplex" && g.isCreature c)) &&
        om >= 2 + targetWardManaValue g c
      if hasAttackingBigThreat then
        if let some wasp := findPlayableFront g p "The Wondrous Wasp" then
          return some (.cast wasp.id)
    if g.step == Step.end || g.step == .declareAttackers || g.step == .beginningOfCombat then
      let killableBig := oppCs.any fun c =>
        (c.printed.name == "Emeritus of Ideation" || c.printed.name == "Thor, God of Thunder") &&
        om >= 1 + targetWardManaValue g c
      if killableBig then
        if let some er := findPlayableFront g p "Erode" then
          return some (.cast er.id)
    if g.step == Step.end then
      if let some gv := (g.permanentsOf p).find? (·.printed.name == "Ghost Vacuum") then
        if canActivateAbilityAt g p gv 0 then
          if !(graveyardObjects g opp).isEmpty || (graveyardObjects g p).any g.isCreature then
            return some (.activate gv.id 0)
      if let some wasp := findPlayableFront g p "The Wondrous Wasp" then
        let hasUnpayableWard := oppCs.any fun c =>
          (c.printed.name == "Emeritus of Ideation" || c.printed.name == "Thor, God of Thunder") &&
          om < 2 + targetWardManaValue g c
        if !hasUnpayableWard || oppCs.isEmpty then
          return some (.cast wasp.id)
    return some .pass

  -- C. Own end step: Erode an about-to-exile Warped creature when Control has no big threat.
  else if g.step == Step.end then
    if myCs.any (isWarpedPermanent g) && oppCs.isEmpty &&
        !controlsNamed g opp "Emeritus of Ideation" then
      if let some er := findPlayableFront g p "Erode" then
        return some (.cast er.id)
    return some .pass

  -- D. Own main phases: full optimal Azorius Momo sequencing.
  else if isMain then
    -- 1. Optimal land drop (including temporary-zone permissions).
    if g.canPlayLand p then
      let lands := playableLands g p
      if let some land := pickBestLandAzoriusMomo g p lands then
        return some (.playLand land.id)

    -- 2. The Theorist, Jace Beleren loyalty abilities (-6 ultimate, selective Ward-aware
    --    -2 bounce without feeding Control free Emeritus/Ancestral Recall recasts, +1 Illusion).
    if let some jace := (g.permanentsOf p).find? (·.printed.name == "The Theorist, Jace Beleren") then
      let loy := jace.status.loyaltyCounters
      if loy >= 6 && canActivateAbilityAt g p jace 2 then
        return some (.activate jace.id 2)
      let readyFlyers := myCs.filter fun c =>
        !c.status.tapped && !c.status.summoningSick && g.hasFlying c
      let readyFlyPow := totalPower g readyFlyers
      let hasRecastCounter :=
        (handHasNamed g p "Disdainful Stroke" && om >= 4) ||
        (handHasNamed g p "Spell Pierce" && (playerLands g opp).size <= 5 && om >= 3)
      let bounceableBig := oppCs.any fun o =>
        om >= targetWardManaValue g o &&
        ((o.printed.name == "Great Hall of the Biblioplex" && g.isCreature o) ||
          ((o.printed.name == "Emeritus of Ideation" || o.printed.name == "Thor, God of Thunder") &&
            (readyFlyPow >= opponentLife g p ||
              (opponentLife g p <= 8 && readyFlyPow >= 4 && loy >= 3) ||
              (hasRecastCounter && loy >= 3))))
      if bounceableBig && (loy >= 3 || (loy >= 2 && readyFlyPow >= opponentLife g p)) &&
          canActivateAbilityAt g p jace 1 then
        return some (.activate jace.id 1)
      if canActivateAbilityAt g p jace 0 then
        return some (.activate jace.id 0)

    -- 2b. Precombat Erode to clear an opposing Emeritus/Thor blocking our flyers.
    if g.step == .precombatMain && !myCs.isEmpty then
      let killableWall := oppCs.any fun c =>
        (c.printed.name == "Emeritus of Ideation" || c.printed.name == "Thor, God of Thunder") &&
        om >= 1 + targetWardManaValue g c
      if killableWall then
        if let some er := findPlayableFront g p "Erode" then
          return some (.cast er.id)

    -- 3. Immediately blink (Daydream) or bounce (Nurturing Pixie) any Warped creature.
    if myCs.any (isWarpedPermanent g) then
      if let some dd := findPlayableFront g p "Daydream" then
        return some (.cast dd.id)
      if let some dd := findPlayableGy g p "Daydream" then
        return some (.cast dd.id)
      if let some pix := findPlayableFront g p "Nurturing Pixie" then
        return some (.cast pix.id)

    -- 4. Anti-sweeper pacing & exact countermagic shield checks.
    --    Day of Judgment is a 4-mana sorcery cast after Control untaps on its own turn,
    --    so evaluate Control's wrath threat by total lands (not currently untapped oppOm).
    let myFlyPow := totalPower g (myCs.filter g.hasFlying)
    let hasPressure := !myCs.isEmpty || controlsNamed g p "The Theorist, Jace Beleren"
    let oppLands := (playerLands g opp).size
    let hasSpShield := handHasNamed g p "Spell Pierce" && oppLands <= 5
    let hasWebSs := handHasNamed g p "Spider-Sense" && myCs.any (·.status.tapped)
    let hasHardCounter :=
      handHasNamed g p "Spider-Sense" || handHasNamed g p "Disdainful Stroke"
    let counterNeed : Nat :=
      if hasSpShield || hasWebSs then 1
      else if hasHardCounter then 2
      else 0
    let holdCounter :=
      hasPressure && counterNeed > 0 && hasOpenManaColor g p (.colored .blue)
    let oppCanWrathNextTurn :=
      oppLands >= 4 || (oppLands == 3 && countLandManaColor g opp (.colored .white) >= 1)
    let oppHasBigWall := oppCs.any fun c =>
      !c.status.tapped && g.hasFlying c && g.toughness c >= 5
    let lethalOnBoard := myFlyPow >= opponentLife g p && myCs.size >= 2 && !oppHasBigWall
    let twoTurnClock := myFlyPow * 2 >= opponentLife g p && myCs.size >= 2 && myFlyPow >= 6
    let strongClock := lethalOnBoard || twoTurnClock || (myFlyPow >= 7 && myCs.size >= 3) || myCs.size >= 4
    let overextended := oppCanWrathNextTurn && !oppHasBigWall && strongClock
    let hasMomo := controlsNamed g p "Momo, Friendly Flier"
    let castCount := spellsCastThisTurn g p
    let flyDisc : Nat := if hasMomo && castCount == 0 then 1 else 0

    -- 5. Precombat Practiced Offense (Flashback {1}{W} first, then hand {2}{W}).
    --    Avoid casting a redundant second Practiced Offense in the same turn unless
    --    the extra +1/+1 across ready attackers turns non-lethal into lethal.
    if g.step == .precombatMain && !myCs.isEmpty then
      let readyAtks := myCs.filter fun c => !c.status.tapped && !c.status.summoningSick
      let alreadyHasDs := readyAtks.any g.hasDoubleStrike
      let curDmg := readyAtks.foldl (fun acc c =>
        acc + max 0 (g.power c) * (if g.hasDoubleStrike c then 2 else 1)) 0
      let maxAtkPow := readyAtks.foldl (fun acc c => max acc (g.power c)) 0
      let estDmg :=
        if alreadyHasDs then
          curDmg + (readyAtks.size : Int) + (readyAtks.filter g.hasDoubleStrike).size
        else
          totalPower g readyAtks + (readyAtks.size : Int) + (maxAtkPow + 1)
      let secondPoLethal := curDmg < opponentLife g p && estDmg >= opponentLife g p
      let oppHasCounterUp :=
        hasOpenManaColor g opp (.colored .blue) && oppOm >= 2
      let wantOffenseFb :=
        !readyAtks.isEmpty &&
          if alreadyHasDs then secondPoLethal
          else
            (estDmg >= opponentLife g p || (readyAtks.size >= 2 && estDmg >= 8) ||
              (myCs.size >= 2 && (!holdCounter || om >= 2 + counterNeed)))
      let wantOffenseHand :=
        !readyAtks.isEmpty &&
          if alreadyHasDs then secondPoLethal
          else
            (estDmg >= opponentLife g p ||
              (readyAtks.size >= 2 && estDmg >= 9) ||
              (readyAtks.size >= 2 && estDmg >= 7 && !oppHasCounterUp) ||
              (myCs.size >= 2 && !holdCounter && !oppHasCounterUp))
      if wantOffenseFb then
        if let some po := findPlayableGy g p "Practiced Offense" then
          return some (.cast po.id)
      if wantOffenseHand then
        if let some po := findPlayableFront g p "Practiced Offense" then
          return some (.cast po.id)

    -- Anti-sweeper discipline: do not overcommit hardcast creatures into upcoming Day of Judgment.
    -- Still allow wrath-proof threats (Jace, Ghost Vacuum, Springleaf Drum, and Warped
    -- Riddler/Shepherd which exile before Control's main phase).
    if overextended then
      if !controlsNamed g p "The Theorist, Jace Beleren" then
        if let some jace := findPlayableFront g p "The Theorist, Jace Beleren" then
          if !holdCounter || om >= 3 + counterNeed then return some (.cast jace.id)
      if !controlsNamed g p "Ghost Vacuum" then
        if let some gv := findPlayableFront g p "Ghost Vacuum" then
          if !holdCounter || om >= 1 + counterNeed then return some (.cast gv.id)
      let warpCost := 2 - flyDisc
      if !holdCounter || om >= warpCost + counterNeed then
        if let some qr := hand.find? (fun o =>
            o.printed.name == "Quantum Riddler" && canPayFrontSpellWithExtras g p o) then
          return some (.cast qr.id)
        if let some ss := hand.find? (fun o =>
            o.printed.name == "Starfield Shepherd" && canPayFrontSpellWithExtras g p o) then
          return some (.cast ss.id)
      if !controlsNamed g p "Clarion Conqueror" && !controlsNamed g p "Springleaf Drum" then
        if let some drum := findPlayableFront g p "Springleaf Drum" then
          if !holdCounter || om >= 1 + counterNeed then return some (.cast drum.id)
      return some .pass

    -- 6. Deploy Momo, Friendly Flier first.
    if !hasMomo then
      if let some momo := findPlayableFront g p "Momo, Friendly Flier" then
        if !holdCounter || om >= 1 + counterNeed then
          return some (.cast momo.id)

    -- 7. Warp Riddler / Shepherd + Daydream same-turn combo.
    let hasDaydreamHand := handHasNamed g p "Daydream"
    if hasDaydreamHand && om >= (if hasMomo then 2 else 3) then
      if !holdCounter || om >= (3 - flyDisc) + counterNeed || myCs.isEmpty then
        if let some qr := hand.find? (fun o =>
            o.printed.name == "Quantum Riddler" && canPayFrontSpellWithExtras g p o) then
          return some (.cast qr.id)
        if let some ss := hand.find? (fun o =>
            o.printed.name == "Starfield Shepherd" && canPayFrontSpellWithExtras g p o) then
          return some (.cast ss.id)

    -- 8. Double-spelled Sage of the Skies.
    if let some sage := findPlayableFront g p "Sage of the Skies" then
      let sageCost := 3 - flyDisc
      if castCount >= 1 then
        if !holdCounter || om >= sageCost + counterNeed then
          return some (.cast sage.id)
      else
        let sageNeed : Nat := if hasMomo then 2 else 3
        let shieldExtra : Nat := if holdCounter then counterNeed else 0
        if om >= sageNeed + 1 + shieldExtra then
          if !controlsNamed g p "Clarion Conqueror" && !controlsNamed g p "Springleaf Drum" then
            if let some drum := findPlayableFront g p "Springleaf Drum" then
              return some (.cast drum.id)
          if let some gv := findPlayableFront g p "Ghost Vacuum" then
            return some (.cast gv.id)
          if let some sr := findPlayableFront g p "Seam Rip" then
            return some (.cast sr.id)
          if myCs.any (fun c =>
              c.printed.name == "Quantum Riddler" || c.printed.name == "Starfield Shepherd" ||
              c.printed.name == "Steamcore Scholar") && oppOm < 2 then
            if let some dd := findPlayableFront g p "Daydream" then
              return some (.cast dd.id)
          if let some pix := findPlayableFront g p "Nurturing Pixie" then
            if om >= 4 + shieldExtra then return some (.cast pix.id)
        if om >= sageNeed + 2 + shieldExtra && g.step == .precombatMain &&
            myCs.any (fun c => !c.status.tapped && !c.status.summoningSick) then
          if let some po := findPlayableGy g p "Practiced Offense" then
            return some (.cast po.id)
        if om >= 4 + shieldExtra then
          if let some ss := hand.find? (fun o =>
              o.printed.name == "Starfield Shepherd" && canPayFrontSpellWithExtras g p o) then
            return some (.cast ss.id)
          if let some qr := hand.find? (fun o =>
              o.printed.name == "Quantum Riddler" && canPayFrontSpellWithExtras g p o) then
            return some (.cast qr.id)
        if om >= sageNeed + (3 - flyDisc) + shieldExtra then
          if let some sch := findPlayableFront g p "Steamcore Scholar" then
            return some (.cast sch.id)

    -- 9. Deploy The Theorist, Jace Beleren.
    if !controlsNamed g p "The Theorist, Jace Beleren" then
      if let some jace := findPlayableFront g p "The Theorist, Jace Beleren" then
        if !holdCounter || om >= 3 + counterNeed then
          return some (.cast jace.id)

    -- 10. Deploy Clarion Conqueror against Tablet of Discovery.
    if controlsNamed g opp "Tablet of Discovery" then
      if let some cc := findPlayableFront g p "Clarion Conqueror" then
        if !holdCounter || om >= (3 - flyDisc) + counterNeed then
          return some (.cast cc.id)

    -- 11. Cast Game 1 Seam Rip when opponent controls a legal MV <= 2 nonland permanent
    --     (e.g., Monk tokens from Jeskai Revelation or low-MV creatures).
    let oppHasSeamRipTarget :=
      (g.permanentsOf opp).any fun o => !g.isLand o && g.objectManaValue o <= 2
    if oppHasSeamRipTarget && (!holdCounter || om >= 1 + counterNeed) then
      if let some sr := findPlayableFront g p "Seam Rip" then
        return some (.cast sr.id)

    -- 12. Deploy Springleaf Drum (unless Clarion Conqueror is out).
    if !controlsNamed g p "Clarion Conqueror" && !controlsNamed g p "Springleaf Drum" then
      if let some drum := findPlayableFront g p "Springleaf Drum" then
        if !holdCounter || om >= 1 + counterNeed then
          return some (.cast drum.id)

    -- 13. Deploy Ghost Vacuum.
    if !controlsNamed g p "Ghost Vacuum" then
      if let some gv := findPlayableFront g p "Ghost Vacuum" then
        if !holdCounter || om >= 1 + counterNeed then
          return some (.cast gv.id)

    -- 14. Quantum Riddler (exile hardcast first, then hand hardcast/Warp).
    let qrHardCost := 5 - flyDisc
    let qrWarpCost := 2 - flyDisc
    if let some qr := (g.exiledPlayable p).find? (fun o =>
        o.printed.name == "Quantum Riddler" && canPayFrontSpellWithExtras g p o) then
      if !holdCounter || om >= qrHardCost + counterNeed then return some (.cast qr.id)
    if let some qr := hand.find? (fun o =>
        o.printed.name == "Quantum Riddler" && canPayFrontSpellWithExtras g p o) then
      if !holdCounter || om >= qrWarpCost + counterNeed then return some (.cast qr.id)

    -- 15. Steamcore Scholar.
    if let some sch := findPlayableFront g p "Steamcore Scholar" then
      if !holdCounter || om >= (3 - flyDisc) + counterNeed then return some (.cast sch.id)

    -- 16. Clarion Conqueror as a 3/3 flier.
    if let some cc := findPlayableFront g p "Clarion Conqueror" then
      if !holdCounter || om >= (3 - flyDisc) + counterNeed then return some (.cast cc.id)

    -- 17. Starfield Shepherd (exile first, then hand).
    let ssHardCost := 5 - flyDisc
    let ssWarpCost := 2 - flyDisc
    if let some ss := (g.exiledPlayable p).find? (fun o =>
        o.printed.name == "Starfield Shepherd" && canPayFrontSpellWithExtras g p o) then
      if !holdCounter || om >= ssHardCost + counterNeed then return some (.cast ss.id)
    if let some ss := hand.find? (fun o =>
        o.printed.name == "Starfield Shepherd" && canPayFrontSpellWithExtras g p o) then
      if !holdCounter || om >= ssWarpCost + counterNeed then return some (.cast ss.id)

    -- 18. Uncopied Sage of the Skies when needed for pressure.
    if let some sage := findPlayableFront g p "Sage of the Skies" then
      if !holdCounter || om >= (3 - flyDisc) + counterNeed then return some (.cast sage.id)

    -- 19. Guiding Hydra at X >= 2.
    if om >= 3 && (!holdCounter || om >= 3 + counterNeed) then
      if let some hyd := findPlayableFront g p "Guiding Hydra" then
        return some (.cast hyd.id)

    -- 20. Nurturing Pixie for bounce value or early board presence.
    if let some pix := findPlayableFront g p "Nurturing Pixie" then
      if (myCs.isEmpty || controlsNamed g p "Steamcore Scholar") &&
          (!holdCounter || om >= 1 + counterNeed) then
        return some (.cast pix.id)

    -- 21. Value Daydream when opponent is tapped low or shields stay up.
    if myCs.any (fun c =>
        c.printed.name == "Quantum Riddler" || c.printed.name == "Starfield Shepherd" ||
        c.printed.name == "Steamcore Scholar") then
      let safeToBlink := oppOm < 2 || (!holdCounter && oppOm < 4) || om >= 1 + counterNeed
      if safeToBlink && (!holdCounter || om >= 1 + counterNeed) then
        if let some dd := findPlayableFront g p "Daydream" then
          return some (.cast dd.id)
        if let some dd := findPlayableGy g p "Daydream" then
          if om >= 3 + counterNeed && oppOm < 2 then return some (.cast dd.id)

    -- 22. Dump dead Seam Rip to enable Quantum Riddler's <= 1 card in hand draw trigger.
    if controlsNamed g p "Quantum Riddler" && hand.size == 2 &&
        (!holdCounter || om >= 1 + counterNeed) then
      if let some sr := findPlayableFront g p "Seam Rip" then
        return some (.cast sr.id)

    -- 23. Crack Ghost Vacuum ({6}) once >= 2 creatures are exiled.
    if let some gv := (g.permanentsOf p).find? (·.printed.name == "Ghost Vacuum") then
      if gv.linkedObjects.size >= 2 && canActivateAbilityAt g p gv 1 then
        return some (.activate gv.id 1)

    return some .pass
  else
    return some .pass

/-- Optimal Azorius Momo decision function against 4c Control. Returns `none`
for prompts that should fall back to `Agent.choose`. -/
def chooseAzoriusMomoAction (g : Game) (actor : PlayerId) : Option Action :=
  if g.over then none
  else if g.actor != some actor then none
  else
    let p := g.rawActor.getD actor
    match g.pending with
    | .declareMulligan _ =>
      if shouldKeepAzoriusMomo g p then some .keep else some .takeMulligan
    | .putOnBottom _ n =>
      some (.putOnBottom (chooseBestBottomIds g p n keepScoreAzoriusMomo))
    | .chooseReplacement _ choices =>
      chooseReplacementBasicOrShock g p choices
        chooseBasicTypeAzoriusMomo (shouldPayShockLifeAzoriusMomo choices)
    | .activateManaAbilities _ =>
      chooseManaPaymentWithExtras g p (maximizeColors := false)
        (preferTapLast := preferTapMomoLast)
        (preserveSource := preserveSourceAzoriusMomo g p)
    | .payWard _ _ cost _ =>
      if cost.isManaOnly && cost.mana.includesManaPayment then
        payManaOrTapWithExtras g p cost.mana (preferTapLast := preferTapMomoLast)
      else none
    | .chooseAlternativeCast _ choice =>
      chooseAlternativeCastAzoriusMomo g p choice
    | .chooseTargets _ =>
      chooseTargetsAzoriusMomo g p
    | .resolutionChoice _ choice =>
      chooseResolutionAzoriusMomo g p choice
    | .declareAttackers =>
      chooseAttackersAzoriusMomo g p
    | .declareBlockers =>
      chooseCombatBlockers g p threatScoreForMatchup
    | .none =>
      choosePriorityAzoriusMomo g p
    | _ => none

/-! ### 3. 4c Control Strategy (vs. Azorius Momo) -/

private def ctrlLandColors (n : String) : Array Color :=
  match n with
  | "Steam Vents" | "Stormcarved Coast" => #[.blue, .red]
  | "Sacred Foundry" | "Sundown Pass" | "Sunbillow Verge" => #[.red, .white]
  | "Hallowed Fountain" => #[.white, .blue]
  | "Godless Shrine" | "Shattered Sanctum" => #[.white, .black]
  | "Gloomlake Verge" => #[.blue, .black]
  | "Plains" => #[.white]
  | "Island" | "Mistrise Village" => #[.blue]
  | "Cori Mountain Monastery" => #[.red]
  | "Multiversal Passage" => #[.white, .blue, .black, .red]
  | _ => #[]

/-- London mulligan keep heuristic for 4c Control against Azorius Momo. -/
def shouldKeepFourColorControl (g : Game) (p : PlayerId) : Bool :=
  let mulls := playerMulligansTaken g p
  if mulls >= 3 then true
  else
    let hand := g.handObjects p
    let lands := hand.filter fun o => isCtrlLandName o.printed.name
    let nLands := lands.size
    let hasEarlyPlay := hand.any fun o =>
      let n := o.printed.name
      n == "Fire Magic" || n == "Sear" || n == "No More Lies" || n == "Strategic Betrayal" ||
      n == "Consult the Star Charts" || n == "Twinned Vision" || n == "Stock Up" ||
      n == "Tablet of Discovery" || n == "Negate"
    let hasMidAnswer := hand.any fun o =>
      let n := o.printed.name
      n == "Day of Judgment" || n == "Inevitable Defeat"
    let hasColorLand := lands.any fun l => l.printed.name != "Great Hall of the Biblioplex"
    if mulls == 0 then
      if nLands >= 3 && nLands <= 5 && hasColorLand && (hasEarlyPlay || hasMidAnswer) then true
      else if nLands == 2 && hasColorLand && hasEarlyPlay then true
      else false
    else if mulls == 1 then
      (nLands >= 2 && nLands <= 5 && hasColorLand && (hasEarlyPlay || hasMidAnswer)) ||
        (nLands >= 3 && nLands <= 4 && hasColorLand)
    else
      nLands >= 2 && nLands <= 5 && hasColorLand

private def keepScoreFourColorControl (hand : Array GameObject) (o : GameObject)
    (seenNames : Array String) : Int :=
  let n := o.printed.name
  let nLands := (hand.filter fun c => isCtrlLandName c.printed.name).size
  let isDup := seenNames.contains n
  if isCtrlLandName n then
    if nLands > 4 then
      if n == "Mistrise Village" || n == "Cori Mountain Monastery" then 18
      else if n == "Great Hall of the Biblioplex" && isDup then 15
      else 25
    else if n == "Steam Vents" || n == "Sacred Foundry" ||
        n == "Hallowed Fountain" || n == "Godless Shrine" then 95
    else if n == "Gloomlake Verge" || n == "Sunbillow Verge" || n == "Multiversal Passage" then 88
    else if n == "Great Hall of the Biblioplex" then if isDup then 55 else 78
    else 80
  else if n == "Spell Snare" then 1
  else if n == "Jeskai Revelation" then if isDup then 10 else 58
  else if n == "Together as One" then 15
  else if n == "Flashback" then if isDup then 14 else 30
  else if n == "Day of Judgment" then if isDup then 62 else 100
  else if n == "Fire Magic" then 94
  else if n == "Strategic Betrayal" then 92
  else if n == "Tablet of Discovery" then if isDup then 35 else 90
  else if n == "Inevitable Defeat" then 90
  else if n == "No More Lies" then 89
  else if n == "Sear" then 86
  else if n == "Stock Up" then 84
  else if n == "Consult the Star Charts" then 78
  else if n == "Emeritus of Ideation" then if isDup then 35 else 78
  else if n == "Thor, God of Thunder" then 66
  else if n == "Negate" then if isDup then 38 else 76
  else if n == "Twinned Vision" then 45
  else 40

private def chooseBasicTypeFourColorControl (g : Game) (p : PlayerId) : CardSubtype :=
  let wCnt := countLandManaColor g p (.colored .white)
  let uCnt := countLandManaColor g p (.colored .blue)
  let bCnt := countLandManaColor g p (.colored .black)
  let rCnt := countLandManaColor g p (.colored .red)
  let handLands := (g.handObjects p).filter fun o =>
    isCtrlLandName o.printed.name && o.printed.name != "Multiversal Passage" &&
      o.printed.name != "Great Hall of the Biblioplex"
  let handColorCnt (c : Color) : Nat :=
    (handLands.filter fun l => (ctrlLandColors l.printed.name).contains c).size
  let totW := wCnt + handColorCnt .white
  let totU := uCnt + handColorCnt .blue
  let totB := bCnt + handColorCnt .black
  let totR := rCnt + handColorCnt .red
  let hasIS := controlsAnyLandSubtype g p #[.island, .swamp]
  let hasMP := controlsAnyLandSubtype g p #[.mountain, .plains]
  let hasPI := controlsAnyLandSubtype g p #[.plains, .island]
  if totB == 0 && (handHasNamed g p "Inevitable Defeat" || handHasNamed g p "Strategic Betrayal") then
    .swamp
  else if totW < 2 && handHasNamed g p "Day of Judgment" then .plains
  else if totW == 0 then .plains
  else if totU < 2 && handHasNamed g p "Emeritus of Ideation" then .island
  else if totR < 2 && handHasNamed g p "Thor, God of Thunder" then .mountain
  else if totU == 0 then .island
  else if totR == 0 then .mountain
  else if totB == 0 then .swamp
  else if bCnt == 0 && (handHasNamed g p "Inevitable Defeat" || handHasNamed g p "Strategic Betrayal") then
    .swamp
  else if wCnt < 2 && handHasNamed g p "Day of Judgment" then .plains
  else if uCnt < 2 && handHasNamed g p "Emeritus of Ideation" then .island
  else if rCnt < 2 && handHasNamed g p "Thor, God of Thunder" then .mountain
  else if !hasIS && handHasNamed g p "Gloomlake Verge" then .island
  else if !hasMP && handHasNamed g p "Sunbillow Verge" then .plains
  else if !hasPI && handHasNamed g p "Cori Mountain Monastery" then .island
  else .plains

private def ctrlRelevantTurnSpells (g : Game) (p : PlayerId) : Array (GameObject × Int) :=
  let opp := g.opponent p
  let oppCs := g.creaturesControlledBy opp
  let oppPow := totalPower g oppCs
  let oppJace := controlsNamed g opp "The Theorist, Jace Beleren"
  let oppHasNonland := (g.permanentsOf opp).any fun o => !g.isLand o
  let oppHasRiddler := oppCs.any (·.printed.name == "Quantum Riddler")
  let oppGyHasFb := (graveyardObjects g opp).any fun c =>
    c.printed.name == "Daydream" || c.printed.name == "Practiced Offense"
  let lc := (playerLands g p).size
  let cands := temporaryZonePlayable g p ++ g.handObjects p
  cands.filterMap fun o =>
    if g.isLand o then none
    else
      let w : Int :=
        match o.printed.name with
        | "Ancestral Recall" => 110
        | "Day of Judgment" =>
          if oppCs.size >= 2 || oppHasRiddler || oppPow >= 4 then 105 else 0
        | "Inevitable Defeat" =>
          if oppHasNonland || oppJace || lc >= 3 then 96 else 0
        | "Jeskai Revelation" =>
          if opponentLife g p <= 4 || !oppCs.isEmpty || oppJace || lc >= 6 then 94 else 0
        | "Strategic Betrayal" =>
          if !oppCs.isEmpty || oppGyHasFb then 90 else 0
        | "Fire Magic" =>
          if !oppCs.isEmpty then 88 else 0
        | "Sear" =>
          if !oppCs.isEmpty || oppJace then 86 else 0
        | "No More Lies" =>
          if lc >= 1 then 84 else 0
        | "Emeritus of Ideation" =>
          if lc >= 4 then 85 else 0
        | "Thor, God of Thunder" =>
          if lc >= 4 then 80 else 0
        | "Negate" =>
          if lc >= 1 then 78 else 0
        | "Tablet of Discovery" =>
          if !controlsNamed g p "Tablet of Discovery" &&
              !controlsNamed g opp "Clarion Conqueror" && oppPow < playerLife g p then 76 else 0
        | "Stock Up" =>
          if lc >= 2 && (oppPow <= 3 || lc < 4) then 72 else 0
        | "Consult the Star Charts" =>
          if lc >= 1 then 70 else 0
        | "Together as One" =>
          if lc >= 5 then 72 else 0
        | "Twinned Vision" =>
          if lc >= 1 then 64 else 0
        | _ => 0
      if w > 0 then some (o, w) else none

private def pickBestLandFourColorControl (g : Game) (p : PlayerId)
    (lands : Array GameObject) : Option GameObject :=
  let lc := (playerLands g p).size
  let hasPI := controlsAnyLandSubtype g p #[.plains, .island]
  let hasMP := controlsAnyLandSubtype g p #[.mountain, .plains]
  let hasIS := controlsAnyLandSubtype g p #[.island, .swamp]
  let hasM := controlsAnyLandSubtype g p #[.mountain]
  let wCnt := countLandManaColor g p (.colored .white)
  let uCnt := countLandManaColor g p (.colored .blue)
  let bCnt := countLandManaColor g p (.colored .black)
  let rCnt := countLandManaColor g p (.colored .red)
  let needW2 := wCnt < 2 && handHasNamed g p "Day of Judgment"
  let needW1 := wCnt == 0 &&
    (handHasNamed g p "No More Lies" || handHasNamed g p "Inevitable Defeat" ||
      handHasNamed g p "Jeskai Revelation" || handHasNamed g p "Day of Judgment")
  let needB1 := bCnt == 0 &&
    (handHasNamed g p "Inevitable Defeat" || handHasNamed g p "Strategic Betrayal")
  let needU2 := uCnt < 2 && handHasNamed g p "Emeritus of Ideation"
  let needU1 := uCnt == 0 &&
    (handHasNamed g p "No More Lies" || handHasNamed g p "Negate" || handHasNamed g p "Stock Up" ||
      handHasNamed g p "Consult the Star Charts" || handHasNamed g p "Jeskai Revelation")
  let needR2 := rCnt < 2 && handHasNamed g p "Thor, God of Thunder"
  let needR1 := rCnt == 0 &&
    (handHasNamed g p "Fire Magic" || handHasNamed g p "Sear" ||
      handHasNamed g p "Tablet of Discovery" || handHasNamed g p "Inevitable Defeat" ||
      handHasNamed g p "Jeskai Revelation")
  let needUntappedT1 :=
    lc == 0 && handHasNamed g p "Fire Magic" &&
      !(g.creaturesControlledBy (g.opponent p)).isEmpty
  let relSpells := ctrlRelevantTurnSpells g p
  let allowShock := playerLife g p > 4 && (lc >= 1 || needUntappedT1)
  let scoreLand (l : GameObject) : Int :=
    let nm := l.printed.name
    let tempBonus : Int := if l.zone != .hand p then 50 else 0
    let (unlockW, freeUntapped) :=
      landPlayUnlockInfo g p l relSpells chooseBasicTypeFourColorControl (allowPayLife := allowShock)
    let cols := ctrlLandColors nm
    let colorBonus : Int :=
      (if cols.contains .white then
        (if needW2 then 48 else if needW1 then 42 else if wCnt == 0 then 14 else 0) else 0) +
      (if cols.contains .black then
        (if needB1 then 48 else if bCnt == 0 then 14 else 0) else 0) +
      (if cols.contains .blue then
        (if needU2 then 38 else if needU1 then 36 else if uCnt == 0 then 12 else 0) else 0) +
      (if cols.contains .red then
        (if needR2 then 38 else if needR1 then 36 else if rCnt == 0 then 12 else 0) else 0)
    let freeBonus : Int := if freeUntapped && unlockW > 0 then 18 else 0
    let base : Int :=
      match nm with
      | "Steam Vents" => if lc == 0 && !needUntappedT1 then 96 else if !hasIS || !hasM then 86 else 72
      | "Sacred Foundry" => if lc == 0 && !needUntappedT1 then 95 else if !hasPI || !hasM then 86 else 72
      | "Hallowed Fountain" => if lc == 0 && !needUntappedT1 then 94 else if !hasPI || !hasIS then 85 else 71
      | "Godless Shrine" => if lc == 0 && !needUntappedT1 then 93 else if !hasIS then 84 else 70
      | "Shattered Sanctum" => if lc >= 2 then 92 else if lc == 0 && !needUntappedT1 then 86 else 32
      | "Stormcarved Coast" => if lc >= 2 then 91 else if lc == 0 && !needUntappedT1 then 85 else 32
      | "Sundown Pass" => if lc >= 2 then 90 else if lc == 0 && !needUntappedT1 then 84 else 32
      | "Gloomlake Verge" => if hasIS then 90 else 64
      | "Sunbillow Verge" => if hasMP then 90 else 64
      | "Cori Mountain Monastery" => if hasPI then 84 else 28
      | "Mistrise Village" => if hasM then 82 else 26
      | "Plains" => 88
      | "Island" => 86
      | "Great Hall of the Biblioplex" =>
        if lc == 0 && !needUntappedT1 then 38 else if lc >= 3 then 64 else 52
      | "Multiversal Passage" => 76
      | _ => 50
    tempBonus + unlockW + colorBonus + freeBonus + base
  bestByScore lands scoreLand

private def shouldPayShockLifeFourColorControl (choices : Array ReplacementId)
    (g : Game) (p : PlayerId) : Bool :=
  let life := playerLife g p
  if life <= 4 then false
  else
    let lc := (playerLands g p).size
    let oppCs := g.creaturesControlledBy (g.opponent p)
    let relSpells := (ctrlRelevantTurnSpells g p).map (·.1)
    if lc == 0 then
      if oppCs.isEmpty then false
      else
        let t1Spells := relSpells.filter (·.printed.name == "Fire Magic")
        shockReplacementUnlocksAnySpell g p choices t1Spells
    else if shockReplacementUnlocksAnySpell g p choices relSpells then
      true
    else if life >= 8 then
      -- Account for kicker (Consult at 4 mana), Fire Magic tiers (3 and 6 mana),
      -- Emeritus + Ancestral Recall (6 mana), and key Turn 4-5 double-spell windows.
      let unlocksKickedConsult := lc == 3 && handHasNamed g p "Consult the Star Charts"
      let unlocksFireTier :=
        handHasNamed g p "Fire Magic" &&
          ((lc == 2 && oppCs.any (fun c => g.toughness c <= 2)) ||
            (lc == 5 && oppCs.any (fun c => g.toughness c <= 3)))
      let unlocksEmRecall := lc == 5 && handHasNamed g p "Emeritus of Ideation"
      let unlocksDoubleSpell :=
        life >= 10 && lc >= 3 && lc <= 4 &&
          (handHasNamed g p "Stock Up" || handHasNamed g p "Tablet of Discovery" ||
            handHasNamed g p "Strategic Betrayal") &&
          (handHasNamed g p "No More Lies" || handHasNamed g p "Negate" ||
            handHasNamed g p "Sear" || handHasNamed g p "Fire Magic")
      unlocksKickedConsult || unlocksFireTier || unlocksEmRecall || unlocksDoubleSpell
    else
      false

private def preserveSourceFourColorControl (g : Game) (p : PlayerId) (o : GameObject) : Bool :=
  let propCost := (g.proposedSpell.map (·.cost)).getD ManaCost.empty
  let opp := g.opponent p
  let nm := o.printed.name
  let propSrcId := g.proposedSpell.bind (·.sourceId)
  let castingCreature :=
    match g.proposedSpell.bind (fun prop => g.findObject? prop.spellId) with
    | some sp => g.isCreature sp
    | none => false
  if propSrcId == some o.id then false
  else if nm == "Great Hall of the Biblioplex" && castingCreature then
    true
  else if nm == "Mistrise Village" && hasOpenManaColor g opp (.colored .blue) &&
      (handHasNamed g p "Day of Judgment" || handHasNamed g p "Emeritus of Ideation" ||
        handHasNamed g p "Thor, God of Thunder" || handHasNamed g p "Jeskai Revelation") then
    true
  else
    let cols := ctrlLandColors nm
    let keepB :=
      cols.contains .black &&
      countColoredInCost propCost .black == 0 &&
      countOpenManaColor g p (.colored .black) <= 1 &&
      (handHasNamed g p "Inevitable Defeat" || handHasNamed g p "Strategic Betrayal" ||
        (temporaryZonePlayable g p).any fun c =>
          c.printed.name == "Inevitable Defeat" || c.printed.name == "Strategic Betrayal")
    let keepU :=
      cols.contains .blue &&
      countColoredInCost propCost .blue == 0 &&
      countOpenManaColor g p (.colored .blue) <= 1 &&
      ((g.exiledPlayable p).any (·.printed.name == "Ancestral Recall") ||
        handHasNamed g p "No More Lies" || handHasNamed g p "Negate")
    let keepW :=
      cols.contains .white &&
      countColoredInCost propCost .white == 0 &&
      countOpenManaColor g p (.colored .white) <= 1 &&
      (handHasNamed g p "No More Lies" || handHasNamed g p "Inevitable Defeat" ||
        handHasNamed g p "Day of Judgment")
    keepB || keepU || keepW

private def bestFireMagicMode (g : Game) (p : PlayerId) : Nat :=
  let oppCs := g.creaturesControlledBy (g.opponent p)
  let killsAt (dmg : Int) : Nat :=
    (oppCs.filter fun c => g.toughness c - c.status.damage <= dmg).size
  let k1 := killsAt 1
  let k2 := killsAt 2
  let k3 := killsAt 3
  let om := estimatedOpenMana g p true
  if om >= 6 && k3 > k2 &&
      (k3 >= 2 || oppCs.any fun c =>
        (c.printed.name == "Clarion Conqueror" || c.printed.name == "Sage of the Skies") &&
        g.toughness c - c.status.damage == 3) then 2
  else if om >= 3 && k2 > k1 then 1
  else if k1 >= 1 then 0
  else if om >= 3 && k2 >= 1 then 1
  else if om >= 6 && k3 >= 1 then 2
  else 0

private def chooseModeFourColorControl (g : Game) (p : PlayerId) : Option Action :=
  match g.proposedSpell with
  | none => none
  | some prop =>
    if prop.kind == .activatedAbility then none
    else
      match g.findObject? prop.spellId with
      | none => none
      | some spell =>
        if spell.printed.name == "Fire Magic" then
          let want := bestFireMagicMode g p
          if canPaySpellModeWithExtras g p want then some (.chooseMode want)
          else if want >= 1 && canPaySpellModeWithExtras g p 1 then some (.chooseMode 1)
          else if canPaySpellModeWithExtras g p 0 then some (.chooseMode 0)
          else none
        else none

private def chooseKickerFourColorControl (g : Game) (p : PlayerId) : Option Action :=
  match g.proposedSpell with
  | none => some (.announceKicker false)
  | some prop =>
    let spell := (g.findObject? prop.spellId).getD prop.original
    if spell.printed.name == "Consult the Star Charts" && canPayKickedWithExtras g p then
      some (.announceKicker true)
    else
      some (.announceKicker false)

private def isAlreadyCounteredOnStack (g : Game) (p : PlayerId) (oid : ObjectId) : Bool :=
  g.stack.any fun se =>
    se.controller == p && se.targets.contains (.card oid)

private def chooseTargetsFourColorControl (g : Game) (p : PlayerId) : Option Action :=
  match g.objectAwaitingTargets with
  | none => none
  | some spell =>
    let nm := stackObjectSourceName g spell
    let legal := g.legalProposedTargets p spell
    if legal.isEmpty then none
    else
      let opp := g.opponent p
      let already := (g.stackEntry? spell.id).map (·.targets) |>.getD #[]
      if nm == "No More Lies" || nm == "Negate" || nm == "Spell Snare" then
        let oppLegal := legal.filter fun
          | .card oid =>
            (g.stackEntry? oid).any (·.controller != p) &&
              !isAlreadyCounteredOnStack g p oid
          | _ => false
        (bestCardTarget g oppLegal counterPriorityForCtrl).map .target
      else if nm == "Sear" then
        let oppLegal := legal.filter fun
          | .permanent oid => (g.findObject? oid).any (fun o => g.controllerOf o == some opp)
          | _ => false
        let sc (o : GameObject) : Int :=
          let kills :=
            if g.isPlaneswalker o then (o.status.loyaltyCounters : Int) <= 4
            else g.toughness o - o.status.damage <= 4
          let jaceThreat : Int :=
            if o.printed.name == "The Theorist, Jace Beleren" && o.status.loyaltyCounters >= 5 then
              180
            else 0
          (if kills then 200 else 0) + jaceThreat + threatScoreForMatchup g o
        (bestPermanentTarget g oppLegal sc).map .target
      else if nm == "Inevitable Defeat" then
        let oppLegal := legal.filter fun
          | .permanent oid => (g.findObject? oid).any (fun o => g.controllerOf o == some opp)
          | _ => false
        let oppPow := totalPower g (g.creaturesControlledBy opp)
        let inCombatLethal :=
          (g.step == .beginningOfCombat || g.step == .declareAttackers || g.step == .declareBlockers) &&
            oppPow >= playerLife g p
        let sc (o : GameObject) : Int :=
          if o.printed.name == "The Theorist, Jace Beleren" && !inCombatLethal then
            250 + (o.status.loyaltyCounters : Int) * 15
          else if g.hasDoubleStrike o then
            280 + threatScoreForMatchup g o
          else
            threatScoreForMatchup g o
        (bestPermanentTarget g oppLegal sc).map .target
      else if nm == "Jeskai Revelation" then
        if already.isEmpty then
          let oppStackLegal := legal.filter fun
            | .card oid =>
              (g.stackEntry? oid).any (·.controller != p) &&
                !isAlreadyCounteredOnStack g p oid &&
                (g.findObject? oid).any (fun o =>
                  o.printed.name != "Practiced Offense" && o.printed.name != "Daydream" &&
                    (g.isCreature o || g.isPlaneswalker o))
            | _ => false
          let oppSpell? := bestCardTarget g oppStackLegal counterPriorityForCtrl
          let oppPermLegal := legal.filter fun
            | .permanent oid =>
              (g.findObject? oid).any (fun o => g.controllerOf o == some opp && !g.isLand o)
            | _ => false
          let oppPerm? := bestPermanentTarget g oppPermLegal (threatScoreForMatchup g)
          let oppAnyLegal := legal.filter fun
            | .permanent oid =>
              (g.findObject? oid).any (fun o => g.controllerOf o == some opp)
            | _ => false
          let oppAny? := bestPermanentTarget g oppAnyLegal (threatScoreForMatchup g)
          match oppSpell?, oppPerm?, oppAny? with
          | some st, _, _ => some (.target st)
          | none, some pt, _ => some (.target pt)
          | none, none, some lt => some (.target lt)
          | none, none, none => none
        else
          -- Target 2: 4 damage to any target. Always finish opponent for lethal first,
          -- and burn face aggressively when opponent is low on life!
          if opponentLife g p <= 4 && legal.contains (.player opp) then
            some (.target (.player opp))
          else
            let bounced := already[0]?
            let oppKillLegal := legal.filter fun
              | .permanent oid =>
                bounced != some (.permanent oid) &&
                (g.findObject? oid).any (fun o =>
                  g.controllerOf o == some opp &&
                  ((g.isCreature o && g.toughness o - o.status.damage <= 4) ||
                    g.isPlaneswalker o))
              | _ => false
            let hasUrgentTarget := oppKillLegal.any fun
              | .permanent oid =>
                (g.findObject? oid).any fun o =>
                  g.isPlaneswalker o || g.power o >= 3 || g.hasDoubleStrike o ||
                    o.printed.name == "Sage of the Skies"
              | _ => false
            if opponentLife g p <= 10 && !hasUrgentTarget && legal.contains (.player opp) then
              some (.target (.player opp))
            else
              match bestPermanentTarget g oppKillLegal (threatScoreForMatchup g) with
              | some pt => some (.target pt)
              | none =>
                if legal.contains (.player opp) then some (.target (.player opp))
                else none
      else if nm == "Together as One" then
        if already.isEmpty then
          if legal.contains (.player p) then some (.target (.player p)) else none
        else if opponentLife g p <= 4 && legal.contains (.player opp) then
          some (.target (.player opp))
        else
          let oppLegal := legal.filter fun
            | .permanent oid =>
              (g.findObject? oid).any (fun o =>
                g.controllerOf o == some opp &&
                ((g.isCreature o && g.toughness o - o.status.damage <= 4) ||
                  g.isPlaneswalker o))
            | _ => false
          match bestPermanentTarget g oppLegal (threatScoreForMatchup g) with
          | some pt => some (.target pt)
          | none =>
            if legal.contains (.player opp) then some (.target (.player opp))
            else none
      else if nm == "Flashback" then
        let oppCs := g.creaturesControlledBy opp
        let om := estimatedOpenMana g p true
        let sc (o : GameObject) : Int :=
          match o.printed.name with
          | "Jeskai Revelation" => if om >= 8 then 100 else 10
          | "Day of Judgment" =>
            if om >= 5 && (oppCs.size >= 2 || oppCs.any (·.printed.name == "Quantum Riddler")) then
              98
            else 15
          | "Inevitable Defeat" => if om >= 5 && !oppCs.isEmpty then 92 else 15
          | "Strategic Betrayal" => if om >= 3 && !oppCs.isEmpty then 84 else 10
          | "Sear" => if om >= 3 && oppCs.any (fun c => g.toughness c <= 4) then 82 else 10
          | "Fire Magic" => if !oppCs.isEmpty then 80 else 10
          | "Stock Up" => if om >= 4 then 75 else 15
          | "Consult the Star Charts" => if om >= 3 then 70 else 10
          | "Twinned Vision" => if om >= 3 then 65 else 10
          | _ => 5
        (bestCardTarget g legal sc).map .target
      else if nm == "Ancestral Recall" then
        if legal.contains (.player p) then some (.target (.player p)) else none
      else if nm == "Thor, God of Thunder" || nm == "Thor, God of Thunder's ability" then
        let sc (o : GameObject) : Int :=
          match o.printed.name with
          | "Jeskai Revelation" => 100
          | "Inevitable Defeat" => 95
          | "Day of Judgment" => 90
          | "Stock Up" => 85
          | "Consult the Star Charts" => 80
          | "Sear" => 75
          | "Fire Magic" => 72
          | _ => 40
        match bestCardTarget g legal sc with
        | some ct => some (.target ct)
        | none =>
          if opponentLife g p <= 8 && legal.contains (.player opp) then
            some (.target (.player opp))
          else
            let oppPermLegal := legal.filter fun
              | .permanent oid => (g.findObject? oid).any (fun o => g.controllerOf o == some opp)
              | _ => false
            (bestPermanentTarget g oppPermLegal (threatScoreForMatchup g)).map .target <|>
              (if legal.contains (.player opp) then some (.target (.player opp)) else none)
      else none

private def cardPickScoreFourColorControl (g : Game) (p : PlayerId) (o : GameObject) : Int :=
  let lc := (playerLands g p).size
  let opp := g.opponent p
  let oppCs := g.creaturesControlledBy opp
  let oppLands := (playerLands g opp).size
  let wCnt := countLandManaColor g p (.colored .white)
  let uCnt := countLandManaColor g p (.colored .blue)
  let bCnt := countLandManaColor g p (.colored .black)
  let rCnt := countLandManaColor g p (.colored .red)
  let n := o.printed.name
  if isCtrlLandName n then
    let cols := ctrlLandColors n
    let fixBonus : Int :=
      (if bCnt == 0 && cols.contains .black &&
          (handHasNamed g p "Inevitable Defeat" || handHasNamed g p "Strategic Betrayal") then 30
       else if bCnt == 0 && cols.contains .black then 14 else 0) +
      (if wCnt < 2 && cols.contains .white && handHasNamed g p "Day of Judgment" then 30
       else if wCnt == 0 && cols.contains .white then 16 else 0) +
      (if uCnt == 0 && cols.contains .blue then 16 else 0) +
      (if rCnt == 0 && cols.contains .red then 14 else 0)
    let base : Int :=
      if lc < 4 then 96
      else if lc == 4 then 80
      else if lc == 5 then 52
      else if n == "Mistrise Village" then 26
      else 14
    base + (if lc < 6 then fixBonus else 0)
  else if n == "Day of Judgment" then
    if oppCs.size >= 2 || oppCs.any (·.printed.name == "Quantum Riddler") then 108 else 94
  else if n == "Inevitable Defeat" then
    let base :=
      if !oppCs.isEmpty || controlsNamed g opp "The Theorist, Jace Beleren" then 100 else 86
    if bCnt == 0 && handHasNamed g p "Inevitable Defeat" then base - 20 else base
  else if n == "Jeskai Revelation" then
    if lc >= 5 || controlsNamed g p "Tablet of Discovery" then 102 else 70
  else if n == "Emeritus of Ideation" then
    if lc >= 4 && !handHasNamed g p "Emeritus of Ideation" then 106
    else if lc >= 4 then 94
    else 80
  else if n == "Fire Magic" then
    if oppCs.any (fun c => g.toughness c <= 2) then 96 else 74
  else if n == "Strategic Betrayal" then
    if !oppCs.isEmpty then 90 else 68
  else if n == "No More Lies" then
    if oppLands >= 3 then 90 else 85
  else if n == "Negate" then
    if oppLands >= 3 then 84 else 74
  else if n == "Tablet of Discovery" then
    if lc <= 4 && !controlsNamed g p "Tablet of Discovery" then 90 else 50
  else if n == "Sear" then 84
  else if n == "Stock Up" then 82
  else if n == "Consult the Star Charts" then 80
  else if n == "Thor, God of Thunder" then 76
  else if n == "Together as One" then 66
  else if n == "Flashback" then 54
  else if n == "Twinned Vision" then 48
  else if n == "Spell Snare" then 5
  else 35

private def discardScoreFourColorControl (g : Game) (p : PlayerId) (o : GameObject) : Int :=
  let n := o.printed.name
  if n == "Spell Snare" then 100
  else if isCtrlLandName n then if (playerLands g p).size >= 7 then 85 else 15
  else if n == "Together as One" then 65
  else if n == "Twinned Vision" then 62
  else if n == "Flashback" then 55
  else if n == "Fire Magic" then 40
  else if n == "Sear" then 38
  else if n == "Jeskai Revelation" then 25
  else 20

private def chooseResolutionFourColorControl (g : Game) (p : PlayerId)
    (choice : ResolutionChoice) : Option Action :=
  match choice with
  | .chooseObjects spec =>
    let sacVal (o : GameObject) : Int :=
      if o.printed.isToken && g.power o <= 1 then 10 else threatScoreForMatchup g o
    let bounceScore (o : GameObject) : Int := 50 - threatScoreForMatchup g o
    chooseScoredObjects g p spec
      (discardScoreFourColorControl g p) sacVal bounceScore (cardPickScoreFourColorControl g p)
  | .chooseBool prompt cost? _ _ kind _ _ =>
    let pr := prompt.map Char.toLower
    match kind with
    | .interp true _ =>
      match cost? with
      | some c =>
        if c.mana.includesManaPayment then payManaOrTapWithExtras g p c.mana
        else some .accept
      | none => some .accept
    | _ =>
      if hasSubstr pr "exile eight" || hasSubstr pr "prepared" then some .accept
      else if hasSubstr pr "search your library for a basic land" then some .accept
      else none
  | _ => none

private def shouldUseMistrise (g : Game) (p : PlayerId) (spell : GameObject) : Option Action :=
  let opp := g.opponent p
  if g.nextSpellCantBeCountered p || !hasOpenManaColor g opp (.colored .blue) then none
  else
    match (g.permanentsOf p).find? (fun o =>
        o.printed.name == "Mistrise Village" && !o.status.tapped) with
    | none => none
    | some mv =>
      match findActivatableAbilityIdx g p mv with
      | none => none
      | some idx =>
        if canPaySpellAfterActivation g p mv idx spell
            (preserveSource := preserveSourceFourColorControl g p) then
          some (.activate mv.id idx)
        else none

private def choosePriorityFourColorControl (g : Game) (p : PlayerId) : Option Action := Id.run do
  let isMyTurn := g.activePlayer == p
  let isMain := g.step == .precombatMain || g.step == .postcombatMain
  let stackEmpty := g.stack.isEmpty
  let opp := g.opponent p
  let oppJaceObj? := (g.permanentsOf opp).find? (·.printed.name == "The Theorist, Jace Beleren")
  let oppJace := oppJaceObj?.isSome
  if stackEmpty then
    if isMyTurn then
      if !isMain then return some .pass
    else
      let allowUpkeepDraw :=
        (g.step == .upkeep || g.step == .draw) && (oppJace || opponentLife g p <= 4)
      if !allowUpkeepDraw && g.step != Step.end && g.step != .beginningOfCombat &&
          g.step != .declareAttackers && g.step != .declareBlockers then
        return some .pass
  let oppCs := g.creaturesControlledBy opp
  let myCs := g.creaturesControlledBy p
  let om := estimatedOpenMana g p true
  let oppOm := estimatedOpenMana g opp false
  let oppHasBlue := hasOpenManaColor g opp (.colored .blue)
  let oppHasCounterMana := oppHasBlue && oppOm >= 2

  -- A. Stack non-empty: respond only when the top entry belongs to the opponent.
  if !stackEmpty then
    match topStackEntry? g with
    | none => return some .pass
    | some (se, so) =>
      if se.controller == p then return some .pass
      let sn := so.printed.name
      let prio := counterPriorityForCtrl so
      let nmlCards := (g.handObjects p).filter (·.printed.name == "No More Lies")
      let canDoubleNml :=
        match nmlCards[0]? with
        | some nml =>
          nmlCards.size >= 2 &&
            canPaySpellWithExtraMana g p nml
              ⟨#[.colored .white, .colored .blue, .colored .white, .colored .blue]⟩
              true (some .hand)
        | none => false
      let nmlCanTax := oppOm < 3 || (oppOm < 6 && canDoubleNml)
      -- 0. Fire Ancestral Recall in response if opponent targets our Emeritus of Ideation.
      if let some ar := (g.exiledPlayable p).find? (fun o =>
          o.printed.name == "Ancestral Recall" && canPayFrontSpellWithExtras g p o) then
        let hitsMyEmeritus := se.targets.any fun
          | .permanent tid =>
            (g.findObject? tid).any fun o =>
              o.printed.name == "Emeritus of Ideation" && g.controllerOf o == some p
          | _ => false
        if hitsMyEmeritus then
          return some (.cast ar.id)
      -- 1. Respond to Daydream with cheap removal for a 2-for-1 blowout, or exile it
      --    with No More Lies before using Negate so Momo cannot flash it back.
      if sn == "Daydream" then
        if let some (Target.permanent tid) := se.targets[0]? then
          if let some tgt := g.findObject? tid then
            if g.toughness tgt <= 1 then
              if let some fm := findPlayableFront g p "Fire Magic" then
                return some (.cast fm.id)
            if g.toughness tgt <= 4 then
              if let some sr := findPlayableFront g p "Sear" then
                return some (.cast sr.id)
            if !g.castViaFlashback so && nmlCanTax then
              if let some nml := findPlayableFront g p "No More Lies" then
                return some (.cast nml.id)
            if let some idef := findPlayableFront g p "Inevitable Defeat" then
              return some (.cast idef.id)
      -- 2. Practiced Offense counterplay: exile hand-cast copies with No More Lies
      --    (denying flashback), counter flashback copies with Negate, or kill the
      --    targeted creature in response before +1/+1 counters and double strike land.
      if sn == "Practiced Offense" then
        if !g.castViaFlashback so && nmlCanTax then
          if let some nml := findPlayableFront g p "No More Lies" then
            return some (.cast nml.id)
        if let some neg := findPlayableFront g p "Negate" then
          return some (.cast neg.id)
        if nmlCanTax then
          if let some nml := findPlayableFront g p "No More Lies" then
            return some (.cast nml.id)
        let tgtPerm? := se.targets.findSome? fun
          | .permanent tid => g.findObject? tid
          | _ => none
        if let some tgt := tgtPerm? then
          if g.controllerOf tgt == some opp then
            if let some idef := findPlayableFront g p "Inevitable Defeat" then
              return some (.cast idef.id)
            if g.toughness tgt - tgt.status.damage <= 4 then
              if let some sr := findPlayableFront g p "Sear" then
                return some (.cast sr.id)
            let tgh := g.toughness tgt - tgt.status.damage
            let k1 := (oppCs.filter fun c => g.toughness c - c.status.damage <= 1).size
            let k2 := (oppCs.filter fun c => g.toughness c - c.status.damage <= 2).size
            let k3 := (oppCs.filter fun c => g.toughness c - c.status.damage <= 3).size
            if tgh <= 1 || k1 >= 2 ||
                (om >= 3 && (tgh <= 2 || k2 >= 2)) ||
                (om >= 6 && (tgh <= 3 || k3 >= 2)) then
              if let some fm := findPlayableFront g p "Fire Magic" then
                return some (.cast fm.id)
      -- 3. Respond to Momo's +1/+1 trigger with 1-mana Fire Magic while Momo is still 1/1.
      if so.triggeredAbility.isSome &&
          oppCs.any (fun c => c.printed.name == "Momo, Friendly Flier" && g.toughness c <= 1) then
        if let some fm := findPlayableFront g p "Fire Magic" then
          return some (.cast fm.id)
      -- 4. Spell Snare on MV 2 (Wasp / Spider-Sense / Disdainful Stroke).
      if g.objectManaValue so == 2 then
        if let some snr := findPlayableFront g p "Spell Snare" then
          return some (.cast snr.id)
      -- 5. Negate on high-value noncreature spells (including Jace and counterwars).
      if !g.isCreature so && prio >= 45 then
        if let some neg := findPlayableFront g p "Negate" then
          return some (.cast neg.id)
      -- 6. No More Lies on high-value spells strictly when opponent cannot pay {3}
      --    (or cannot pay {6} against two castable copies on a game-deciding spell),
      --    skipping low-value Warped Starfield Shepherd so No More Lies catches Jace/Daydream.
      let skipWarped :=
        isWarpedSpell g so &&
          (sn == "Starfield Shepherd" ||
            (sn == "Quantum Riddler" && (playerLands g opp).size >= 3 &&
              ((g.handObjects p).filter fun c =>
                c.printed.name == "No More Lies" || c.printed.name == "Negate").size <= 1))
      if ((prio >= 58 && oppOm < 3) || (prio >= 68 && oppOm < 6 && canDoubleNml)) && !skipWarped then
        if let some nml := findPlayableFront g p "No More Lies" then
          return some (.cast nml.id)
      -- 7. Stack Jeskai Revelation to bounce a massive creature or planeswalker on the
      --    stack (never bouncing Practiced Offense / Daydream), respecting open blue.
      if prio >= 80 && (g.isCreature so || g.isPlaneswalker so) &&
          !isAlreadyCounteredOnStack g p so.id then
        if let some jr := findPlayableFront g p "Jeskai Revelation" then
          if let some mAct := shouldUseMistrise g p jr then return some mAct
          if !oppHasCounterMana || g.nextSpellCantBeCountered p then
            return some (.cast jr.id)
      return some .pass

  -- B. Opponent's turn, stack empty: Jace upkeep/draw kills, combat interaction, end-step value.
  else if !isMyTurn then
    -- B0. Upkeep / draw step: kill Jace BEFORE opponent gets main-phase priority to
    --     activate +1 / -2 / -6, or burn opponent out for lethal when safe from Spell Pierce.
    if g.step == .upkeep || g.step == .draw then
      if opponentLife g p <= 4 && (!oppHasBlue || g.nextSpellCantBeCountered p || om >= 9) then
        if let some jr := findPlayableFront g p "Jeskai Revelation" then
          if let some mAct := shouldUseMistrise g p jr then return some mAct
          return some (.cast jr.id)
      if opponentLife g p <= 3 && (g.permanentsOf opp).any (fun o => !g.isLand o) then
        if let some idef := findPlayableFront g p "Inevitable Defeat" then
          return some (.cast idef.id)
      if let some jace := oppJaceObj? then
        if let some idef := findPlayableFront g p "Inevitable Defeat" then
          return some (.cast idef.id)
        if jace.status.loyaltyCounters <= 4 || jace.status.loyaltyCounters >= 5 then
          if let some sr := findPlayableFront g p "Sear" then
            return some (.cast sr.id)
      return some .pass

    if g.step == .beginningOfCombat || g.step == .declareAttackers || g.step == .declareBlockers then
      let oppPow := totalPower g oppCs
      let wantDefeat :=
        oppJace ||
        (opponentLife g p <= 3 && (g.permanentsOf opp).any (fun o => !g.isLand o)) ||
        oppCs.any (fun c =>
          !isWarpedPermanent g c &&
          (c.printed.name == "Quantum Riddler" || c.printed.name == "Clarion Conqueror" ||
            c.printed.name == "Sage of the Skies" ||
            g.power c >= 3 || g.hasDoubleStrike c ||
            (c.printed.name == "Steamcore Scholar" &&
              (oppPow >= 4 || playerLife g p <= 14 || oppHasCounterMana)))) ||
        (oppPow >= 4 && playerLife g p <= 12)
      -- When opponent holds open blue for Spider-Sense / Disdainful Stroke, fire
      -- uncounterable Inevitable Defeat before counterable Jeskai Revelation / Fire Magic.
      if oppHasCounterMana && wantDefeat then
        if let some idef := findPlayableFront g p "Inevitable Defeat" then
          return some (.cast idef.id)
      if opponentLife g p <= 4 || !oppCs.isEmpty || oppJace then
        if let some jr := findPlayableFront g p "Jeskai Revelation" then
          if let some mAct := shouldUseMistrise g p jr then return some mAct
          let jrSafe :=
            opponentLife g p <= 4 || !oppHasCounterMana || g.nextSpellCantBeCountered p ||
              oppPow >= playerLife g p || om >= 9
          if jrSafe then
            return some (.cast jr.id)
      if !oppCs.isEmpty then
        let k1 := (oppCs.filter fun c => g.toughness c - c.status.damage <= 1).size
        let k2 := (oppCs.filter fun c => g.toughness c - c.status.damage <= 2).size
        let k3 := (oppCs.filter fun c => g.toughness c - c.status.damage <= 3).size
        let hasKillable2 := oppCs.any fun c =>
          !isWarpedPermanent g c && g.toughness c - c.status.damage <= 2 &&
          (c.printed.name == "Starfield Shepherd" || c.printed.name == "Steamcore Scholar" ||
            c.printed.name == "Momo, Friendly Flier" || c.printed.name == "The Wondrous Wasp")
        let hasKillable3 := oppCs.any fun c =>
          !isWarpedPermanent g c && g.toughness c - c.status.damage <= 3 &&
          (c.printed.name == "Sage of the Skies" || c.printed.name == "Clarion Conqueror")
        let wantFm :=
          (k1 >= 1 && oppCs.any (fun c =>
            (c.printed.name == "Momo, Friendly Flier" || c.printed.name == "The Wondrous Wasp") &&
            g.toughness c <= 1)) ||
          (k1 >= 2) ||
          (om >= 3 && (k2 >= 2 || (hasKillable2 && (!oppHasCounterMana || playerLife g p <= 14)))) ||
          (om >= 6 && (k3 >= 2 || (hasKillable3 && (!oppHasCounterMana || playerLife g p <= 14)))) ||
          (oppPow >= playerLife g p && (k1 >= 1 || (om >= 3 && k2 >= 1) || (om >= 6 && k3 >= 1)))
        if wantFm then
          if let some fm := findPlayableFront g p "Fire Magic" then
            return some (.cast fm.id)
      if wantDefeat then
        if let some idef := findPlayableFront g p "Inevitable Defeat" then
          return some (.cast idef.id)
      let hasSearTgt :=
        oppCs.any (fun c => g.toughness c - c.status.damage <= 4 && !isWarpedPermanent g c) ||
        (g.permanentsOf opp).any (fun o => g.isPlaneswalker o)
      if hasSearTgt then
        if let some sr := findPlayableFront g p "Sear" then
          return some (.cast sr.id)

    if g.step == Step.end then
      if let some ar := (g.exiledPlayable p).find? (fun o =>
          o.printed.name == "Ancestral Recall" && canPayFrontSpellWithExtras g p o) then
        return some (.cast ar.id)
      if let some jr := findPlayableFront g p "Jeskai Revelation" then
        if let some mAct := shouldUseMistrise g p jr then return some mAct
        let jrCount := ((g.handObjects p).filter (·.printed.name == "Jeskai Revelation")).size
        let hasCounterBackup :=
          om >= 9 && (handHasNamed g p "Negate" || handHasNamed g p "No More Lies")
        let endJrSafe :=
          opponentLife g p <= 4 || !oppHasCounterMana || g.nextSpellCantBeCountered p ||
            jrCount >= 2 || hasCounterBackup || om >= 9
        if endJrSafe then
          return some (.cast jr.id)
      if oppJace ||
          (opponentLife g p <= 3 && (g.permanentsOf opp).any (fun o => !g.isLand o)) ||
          oppCs.any (fun c =>
            !isWarpedPermanent g c &&
            (c.printed.name == "Quantum Riddler" || c.printed.name == "Clarion Conqueror" ||
              ((c.printed.name == "Sage of the Skies" || c.printed.name == "Steamcore Scholar" ||
                g.power c >= 2) && (playerLife g p <= 14 || om >= 6)))) then
        if let some idef := findPlayableFront g p "Inevitable Defeat" then
          return some (.cast idef.id)
      if oppJace || oppCs.any (fun c => !isWarpedPermanent g c && g.toughness c <= 4) then
        if let some sr := findPlayableFront g p "Sear" then
          return some (.cast sr.id)
      if oppCs.any (fun c => c.printed.name == "Momo, Friendly Flier" && g.toughness c <= 1) then
        if let some fm := findPlayableFront g p "Fire Magic" then
          return some (.cast fm.id)
      if let some csc := findPlayableFront g p "Consult the Star Charts" then
        if om >= 4 || (playerLands g p).size <= 3 || (g.handObjects p).size <= 3 then
          return some (.cast csc.id)
      if let some tv := (temporaryZonePlayable g p).find? (fun o =>
          o.printed.name == "Twinned Vision" && canPayFrontSpellWithExtras g p o) then
        return some (.cast tv.id)
      if let some tv := findPlayableFront g p "Twinned Vision" then
        return some (.cast tv.id)
      if (g.handObjects p).size >= 2 then
        if let some tv := findPlayableGy g p "Twinned Vision" then
          return some (.cast tv.id)
      if let some fb := findPlayableFront g p "Flashback" then
        let gy := graveyardObjects g p
        if (om >= 8 && gy.any (·.printed.name == "Jeskai Revelation")) ||
           (om >= 5 && (!oppCs.isEmpty || oppJace) && gy.any (·.printed.name == "Inevitable Defeat")) then
          return some (.cast fb.id)
      if let some cmm := (g.permanentsOf p).find? (fun o =>
          o.printed.name == "Cori Mountain Monastery" && !o.status.tapped) then
        if let some idx := findActivatableAbilityIdx g p cmm then
          return some (.activate cmm.id idx)
      -- Animate at most one Great Hall (only when we have no big flyer or animated Hall yet
      -- and opponent has no creatures to invite Day of Judgment).
      let hasAnimatedHall := (g.permanentsOf p).any fun o =>
        o.printed.name == "Great Hall of the Biblioplex" && g.isCreature o
      let myBigFlyersEnd := (myCs.filter fun c =>
        c.printed.name == "Emeritus of Ideation" || c.printed.name == "Thor, God of Thunder").size
      if oppCs.isEmpty && !hasAnimatedHall && myBigFlyersEnd == 0 && om >= 5 then
        if let some gh := (g.permanentsOf p).find? (fun o =>
            o.printed.name == "Great Hall of the Biblioplex" && !g.isCreature o) then
          if let some idx := findActivatableAbilityIdx g p gh then
            return some (.activate gh.id idx)
    return some .pass

  -- C. Own main phases: land drop, lethal burn, Ancestral Recall, sweepers, expiring spells, threats.
  else if isMain then
    -- 1. Optimal land drop (including lands milled by Tablet of Discovery or exiled by Cori).
    if g.canPlayLand p then
      let lands := playableLands g p
      if let some land := pickBestLandFourColorControl g p lands then
        return some (.playLand land.id)

    let oppPow := totalPower g oppCs
    let myBigFlyers := (myCs.filter fun c =>
      c.printed.name == "Emeritus of Ideation" || c.printed.name == "Thor, God of Thunder").size
    let oppHasRiddler := oppCs.any (·.printed.name == "Quantum Riddler")
    let oppHasNonland := (g.permanentsOf opp).any fun o => !g.isLand o
    let hasPayableRemoval :=
      (findPlayableFront g p "Inevitable Defeat").isSome ||
      (findPlayableFront g p "Sear").isSome ||
      (findPlayableFront g p "Fire Magic").isSome
    let hasPayableCounter :=
      (findPlayableFront g p "No More Lies").isSome ||
      (findPlayableFront g p "Negate").isSome

    -- 1b. Immediate main-phase lethal burn: uncounterable Inevitable Defeat at <= 3 life
    --     or protected/safe Jeskai Revelation at <= 4 life!
    if opponentLife g p <= 3 && oppHasNonland then
      if let some idef := findPlayableFront g p "Inevitable Defeat" then
        return some (.cast idef.id)
    if opponentLife g p <= 4 then
      if let some jr := findPlayableFront g p "Jeskai Revelation" then
        if let some mAct := shouldUseMistrise g p jr then return some mAct
        if !oppHasBlue || g.nextSpellCantBeCountered p || om >= 9 || !oppHasCounterMana then
          return some (.cast jr.id)

    -- 2. Cast prepared Ancestral Recall ({U}) immediately (free prepared copy: draws 3
    --    or trades 0-for-1 against an opponent's counterspell before Emeritus can die).
    if let some ar := (g.exiledPlayable p).find? (fun o =>
        o.printed.name == "Ancestral Recall" && canPayFrontSpellWithExtras g p o) then
      return some (.cast ar.id)

    -- 3. Cast any instant/sorcery already granted Flashback until end of turn.
    for gyo in graveyardObjects g p do
      if g.flashbackUntilEot gyo && canCastFlashbackWithExtras g p gyo then
        return some (.cast gyo.id)

    -- 4. Day of Judgment (protect own Emeritus/Thor from being wrathed on small boards).
    let oppHasSage := oppCs.any (·.printed.name == "Sage of the Skies")
    let wantDoJ :=
      (oppCs.size >= 2 || oppHasRiddler || oppPow >= 5 ||
        (!oppCs.isEmpty && oppPow >= playerLife g p - 2)) &&
      (myBigFlyers == 0 || oppPow >= playerLife g p ||
        (oppPow >= 9 && oppCs.size >= 3) || (oppCs.size >= 4 && oppPow >= 7) ||
        (oppHasRiddler && oppCs.size >= 3 && oppPow >= 7 && playerLife g p <= 12))
    let dojCount := ((g.handObjects p).filter (·.printed.name == "Day of Judgment")).size
    if wantDoJ then
      if let some doj := findPlayableFront g p "Day of Judgment" then
        let mistriseAct? := shouldUseMistrise g p doj
        let mustDoJNow :=
          oppCs.size >= 3 || oppPow >= 6 || oppPow >= playerLife g p - 4 ||
          (playerLife g p <= 12 && oppCs.size >= 2) ||
          (oppHasSage && oppCs.size >= 2) ||
          !oppHasBlue || om >= 6 || !hasPayableRemoval ||
          g.nextSpellCantBeCountered p || mistriseAct?.isSome || dojCount >= 2
        if mustDoJNow then
          if let some mAct := mistriseAct? then return some mAct
          return some (.cast doj.id)
      if om >= 5 && (graveyardObjects g p).any (·.printed.name == "Day of Judgment") then
        if let some fb := findPlayableFront g p "Flashback" then
          return some (.cast fb.id)

    -- 5. Strategic Betrayal ({1}{B}) on lone threat / Riddler / flashback graveyard.
    let oppGyHasFb := (graveyardObjects g opp).any fun c =>
      c.printed.name == "Daydream" || c.printed.name == "Practiced Offense"
    let bigSingle := oppCs.size == 1 && oppCs.any fun c =>
      g.toughness c >= 3 || g.power c >= 3 || c.printed.name == "Quantum Riddler"
    let safeBetrayal :=
      !oppHasBlue || om >= 4 || bigSingle || oppGyHasFb || (findPlayableFront g p "Fire Magic").isNone
    if safeBetrayal && (oppCs.size == 1 || (!oppCs.isEmpty && oppGyHasFb) || oppHasRiddler) then
      if let some sb := findPlayableFront g p "Strategic Betrayal" then
        return some (.cast sb.id)

    -- 5b. Preemptive main-phase removal before Practiced Offense or Jace ultimate:
    --     - Inevitable Defeat against Jace near ultimate (loyalty >= 5) or near-lethal board
    --     - Mode-3 Fire Magic against 3+ killable flyers before Practiced Offense pumps them
    let jaceNearUlt := oppJaceObj?.any (·.status.loyaltyCounters >= 5)
    if jaceNearUlt ||
        (oppPow >= playerLife g p && !oppCs.isEmpty) ||
        (oppPow >= playerLife g p - 4 && !oppCs.isEmpty && (!hasPayableCounter || om >= 6)) then
      if let some idef := findPlayableFront g p "Inevitable Defeat" then
        return some (.cast idef.id)
    let k3Main := (oppCs.filter fun c => g.toughness c - c.status.damage <= 3).size
    if om >= 6 && k3Main >= 3 && myBigFlyers == 0 then
      if let some fm := findPlayableFront g p "Fire Magic" then
        return some (.cast fm.id)

    -- 6. Play expiring cards from Tablet of Discovery (graveyard) or Cori Mountain
    --    Monastery / Thor (exile) before spending mana on optional non-expiring
    --    cards in hand (such as Stock Up, additional Tablets, or threats).
    let oppHasTargetable := !oppCs.isEmpty || (g.permanentsOf opp).any g.isPlaneswalker
    let oppJaceCanBounce := oppJaceObj?.any (·.status.loyaltyCounters >= 2)
    let jrCastableNow := (findPlayableFront g p "Jeskai Revelation").isSome
    let hasSavingInstant :=
      hasPayableRemoval ||
        (jrCastableNow && (!oppHasCounterMana || g.nextSpellCantBeCountered p))
    for exo in temporaryZonePlayable g p do
      if g.isLand exo || !canPayFrontSpellWithExtras g p exo then continue
      match exo.printed.name with
      | "Spell Snare" | "No More Lies" | "Negate" | "Ancestral Recall" => continue
      | "Inevitable Defeat" =>
        if oppHasNonland then return some (.cast exo.id)
      | "Sear" =>
        if oppHasTargetable then return some (.cast exo.id)
      | "Fire Magic" =>
        let killsAny :=
          oppCs.any (fun c => g.toughness c - c.status.damage <= 1) ||
          (om >= 3 && oppCs.any (fun c => g.toughness c - c.status.damage <= 2)) ||
          (om >= 6 && oppCs.any (fun c => g.toughness c - c.status.damage <= 3))
        if killsAny then return some (.cast exo.id)
      | "Day of Judgment" =>
        if !oppCs.isEmpty && (myBigFlyers == 0 || oppPow >= playerLife g p || oppCs.size >= 3) then
          if let some mAct := shouldUseMistrise g p exo then return some mAct
          return some (.cast exo.id)
      | "Strategic Betrayal" =>
        if !oppCs.isEmpty || !(graveyardObjects g opp).isEmpty then
          return some (.cast exo.id)
      | "Jeskai Revelation" =>
        if !(g.permanentsOf opp).isEmpty then
          if let some mAct := shouldUseMistrise g p exo then return some mAct
          let expJrSafe :=
            !oppHasBlue || g.nextSpellCantBeCountered p || om >= 9 ||
              (!hasPayableCounter && oppPow < playerLife g p)
          if expJrSafe then
            return some (.cast exo.id)
      | "Emeritus of Ideation" =>
        let emSafe :=
          !oppJaceCanBounce || estimatedOpenMana g p false >= 6 || oppPow >= playerLife g p
        if emSafe && (oppPow < playerLife g p || !hasSavingInstant) then
          if let some mAct := shouldUseMistrise g p exo then return some mAct
          return some (.cast exo.id)
      | "Thor, God of Thunder" =>
        if oppPow < playerLife g p || !hasSavingInstant then
          if let some mAct := shouldUseMistrise g p exo then return some mAct
          return some (.cast exo.id)
      | "Together as One" =>
        if let some mAct := shouldUseMistrise g p exo then return some mAct
        return some (.cast exo.id)
      | "Tablet of Discovery" =>
        if !controlsNamed g opp "Clarion Conqueror" && oppPow < playerLife g p then
          return some (.cast exo.id)
      | "Flashback" =>
        let gy := graveyardObjects g p
        let goodFb :=
          (om >= 8 && gy.any (·.printed.name == "Jeskai Revelation")) ||
          (om >= 5 && (!oppCs.isEmpty || oppJace) && gy.any (·.printed.name == "Inevitable Defeat")) ||
          (om >= 5 && oppCs.size >= 2 && gy.any (·.printed.name == "Day of Judgment")) ||
          (om >= 4 && gy.any (·.printed.name == "Stock Up"))
        if goodFb then return some (.cast exo.id)
      | _ =>
        return some (.cast exo.id)

    -- Compute minimum instant-speed shield mana to preserve before casting optional
    -- sorcery-speed value spells (Tablet of Discovery / Stock Up) into board pressure.
    let k2Main := (oppCs.filter fun c => g.toughness c - c.status.damage <= 2).size
    let hasThreateningBoard := oppPow >= 4 || oppJace || oppCs.size >= 2
    let shieldMana : Nat :=
      if !hasThreateningBoard then 0
      else if (findPlayableFront g p "Inevitable Defeat").isSome && hasPayableCounter then 6
      else if (findPlayableFront g p "Fire Magic").isSome && k3Main >= 2 && om >= 6 then 6
      else if jrCastableNow && om >= 7 then 7
      else if (findPlayableFront g p "Inevitable Defeat").isSome then 4
      else if (findPlayableFront g p "Fire Magic").isSome && k2Main >= 2 then 3
      else if hasPayableCounter || (findPlayableFront g p "Sear").isSome then 2
      else 0

    -- 7. Early Tablet of Discovery ({2}{R}) on turns 3-4 before we hit 5 lands.
    if (playerLands g p).size < 5 && !controlsNamed g opp "Clarion Conqueror" then
      let alreadyHasTablet := controlsNamed g p "Tablet of Discovery"
      let tabSafe :=
        oppPow < playerLife g p &&
        (!alreadyHasTablet || (oppPow <= 2 && !oppJace)) &&
        (!hasThreateningBoard || om >= shieldMana + 3)
      if tabSafe then
        if let some tab := findPlayableFront g p "Tablet of Discovery" then
          return some (.cast tab.id)

    -- 8. Emeritus of Ideation ({3}{U}{U}) — wait for 6 mana + spare {U} (or Great Hall)
    --    against active Jace -2, and always deploy as a 5/5 flying blocker against lethal.
    if let some em := findPlayableFront g p "Emeritus of Ideation" then
      let hasExtraBlueForRecall :=
        countOpenManaColor g p (.colored .blue) >= 3 ||
          (g.permanentsOf p).any (fun o =>
            o.printed.name == "Great Hall of the Biblioplex" && !o.status.tapped)
      let emSafe :=
        !oppJaceCanBounce ||
          (estimatedOpenMana g p false >= 6 && hasExtraBlueForRecall) ||
          oppPow >= playerLife g p
      if emSafe && (oppPow < playerLife g p || !hasSavingInstant) then
        if let some mAct := shouldUseMistrise g p em then return some mAct
        return some (.cast em.id)

    -- 9. Thor, God of Thunder ({3}{R}{R}) — also deploy as a 5/5 flying blocker if needed.
    if let some thor := findPlayableFront g p "Thor, God of Thunder" then
      if oppPow < playerLife g p || !hasSavingInstant then
        if let some mAct := shouldUseMistrise g p thor then return some mAct
        return some (.cast thor.id)

    -- 10. Together as One ({6}, Converge).
    if let some tao := findPlayableFront g p "Together as One" then
      if let some mAct := shouldUseMistrise g p tao then return some mAct
      return some (.cast tao.id)

    -- 10b. Late-game Tablet of Discovery (5+ lands) only when board is calm or shields stay up.
    if (playerLands g p).size >= 5 && !controlsNamed g opp "Clarion Conqueror" then
      let alreadyHasTablet := controlsNamed g p "Tablet of Discovery"
      let tabLateSafe :=
        oppPow < playerLife g p &&
        (!alreadyHasTablet || (oppPow <= 2 && !oppJace)) &&
        (!hasThreateningBoard || om >= shieldMana + 3)
      if tabLateSafe then
        if let some tab := findPlayableFront g p "Tablet of Discovery" then
          return some (.cast tab.id)

    -- 11. Stock Up ({2}{U}): preserve instant shields against threatening boards,
    --     and avoid walking T3 Stock Up into open Spell Pierce when holding instant play.
    let needDig :=
      (playerLands g p).size < 4 ||
      (!handHasNamed g p "Day of Judgment" && !handHasNamed g p "Inevitable Defeat" &&
        !handHasNamed g p "Jeskai Revelation")
    let hasInstantAlt :=
      hasPayableCounter || hasPayableRemoval ||
      (findPlayableFront g p "Consult the Star Charts").isSome
    let avoidPierceTrap := om == 3 && oppHasBlue && hasInstantAlt && oppPow <= 2
    let stockSafe :=
      !avoidPierceTrap &&
      (oppPow <= 3 || needDig || om >= 5) &&
      (oppPow < playerLife g p || !(hasPayableRemoval || hasPayableCounter)) &&
      (!hasThreateningBoard || om >= shieldMana + 3 ||
        ((playerLands g p).size < 4 && oppPow < playerLife g p - 4))
    if stockSafe then
      if let some su := findPlayableFront g p "Stock Up" then
        return some (.cast su.id)

    -- 11b. Main-phase closing Jeskai Revelation when protected/safe (also triggers Prowess
    --      before combat), or animate a single Great Hall if we have no big flyer/Hall yet.
    if (oppCs.isEmpty || opponentLife g p <= 10 || playerLife g p <= 12) &&
        (!oppHasBlue || g.nextSpellCantBeCountered p || om >= 9) then
      if let some jr := findPlayableFront g p "Jeskai Revelation" then
        if let some mAct := shouldUseMistrise g p jr then return some mAct
        return some (.cast jr.id)
    let hasAnimatedHallMain := (g.permanentsOf p).any fun o =>
      o.printed.name == "Great Hall of the Biblioplex" && g.isCreature o
    if oppCs.isEmpty && !hasAnimatedHallMain && myBigFlyers == 0 && om >= 7 then
      if let some gh := (g.permanentsOf p).find? (fun o =>
          o.printed.name == "Great Hall of the Biblioplex" && !g.isCreature o) then
        if let some idx := findActivatableAbilityIdx g p gh then
          return some (.activate gh.id idx)

    -- 12. Late-game Flashback Stock Up when ahead.
    if oppCs.isEmpty && om >= 6 && (graveyardObjects g p).any (·.printed.name == "Stock Up") then
      if let some fb := findPlayableFront g p "Flashback" then
        return some (.cast fb.id)

    return some .pass
  else
    return some .pass

/-- Optimal 4c Control decision function against Azorius Momo. Returns `none`
for prompts that should fall back to `Agent.choose`. -/
def chooseFourColorControlAction (g : Game) (actor : PlayerId) : Option Action :=
  if g.over then none
  else if g.actor != some actor then none
  else
    let p := g.rawActor.getD actor
    match g.pending with
    | .declareMulligan _ =>
      if shouldKeepFourColorControl g p then some .keep else some .takeMulligan
    | .putOnBottom _ n =>
      some (.putOnBottom (chooseBestBottomIds g p n keepScoreFourColorControl))
    | .chooseReplacement _ choices =>
      chooseReplacementBasicOrShock g p choices
        chooseBasicTypeFourColorControl (shouldPayShockLifeFourColorControl choices)
    | .activateManaAbilities _ =>
      let maximizeColors :=
        match g.proposedSpell.bind (fun prop => g.findObject? prop.spellId) with
        | some o => o.printed.name == "Together as One"
        | none => false
      chooseManaPaymentWithExtras g p (maximizeColors := maximizeColors)
        (preserveSource := if maximizeColors then (fun _ => false) else preserveSourceFourColorControl g p)
    | .payWard _ _ cost _ =>
      if cost.isManaOnly && cost.mana.includesManaPayment then
        payManaOrTapWithExtras g p cost.mana
      else none
    | .chooseKicker _ =>
      chooseKickerFourColorControl g p
    | .chooseMode _ =>
      chooseModeFourColorControl g p
    | .chooseTargets _ =>
      chooseTargetsFourColorControl g p
    | .resolutionChoice _ choice =>
      chooseResolutionFourColorControl g p choice
    | .declareAttackers =>
      -- Hold back one 5/5 flying wall (Emeritus / Thor) on defense when opponent has
      -- substantial flying pressure and we don't have lethal or a spare big flying blocker.
      let opp := g.opponent p
      let oppCs := g.creaturesControlledBy opp
      let oppPow := totalPower g oppCs
      let oppFlyPow := totalPower g (oppCs.filter g.hasFlying)
      let myCands := (g.creaturesControlledBy p).filter g.canAttack
      let myWalls := (g.creaturesControlledBy p).filter fun c =>
        !c.status.tapped && g.hasFlying c && g.toughness c >= 5
      let holdBackId? : Option ObjectId :=
        if myWalls.size == 1 && (oppFlyPow >= 3 || oppPow >= 4) &&
            totalPower g myCands < opponentLife g p &&
            playerLife g p <= oppPow * 2 + 2 then
          myWalls[0]?.map (·.id)
        else none
      chooseCombatAttackers g p (holdBackId? := holdBackId?) (attackPlaneswalker := true)
    | .declareBlockers =>
      chooseCombatBlockers g p threatScoreForMatchup
    | .none =>
      choosePriorityFourColorControl g p
    | _ => none

/-! ### 4. Combined Matchup Strategy -/

/-- Pluggable `Agent.Strategy` for a two-player game pitting Azorius Momo
(`momoSeat`) directly against 4c Control (`ctrlSeat`). Seats other than
`momoSeat` and `ctrlSeat` return `none` and fall back to `Agent.choose`. -/
def azoriusMomoVs4cControlStrategy (momoSeat ctrlSeat : PlayerId) : Agent.Strategy :=
  Agent.Strategy.bySeat fun p =>
    if p == momoSeat then some chooseAzoriusMomoAction
    else if p == ctrlSeat then some chooseFourColorControlAction
    else none

end Mtg.Demo
