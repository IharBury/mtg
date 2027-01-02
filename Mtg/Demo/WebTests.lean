import Mtg.Demo.Web

/-!
# Compile-time tests for `Mtg.Demo.WebJson` and `Mtg.Demo.Web`

Verifies JSON round-trip parsing/escaping, live `parse_card` Oracle parsing,
game startup, CR 103.1 starting-player selection, mulligan/keep, priority
commands, visibility redaction, heuristic AI stepping, and undo through the
pure-Lean `Mtg.Demo.Web.handleRequest` entrypoint used by WebAssembly.
-/

namespace Mtg.Demo.WebTests

open Mtg.Demo.Web
open Mtg.Demo.WebJson
open Mtg.Demo.WebJson.Json

private def expectOkJson (s : String) : Json :=
  match Json.parse s with
  | .ok j => j
  | .error _ => .null

-- JSON codec round-trip & escaping guards
#guard expectOkJson "{\"a\":1,\"b\":[true,false,null,-7],\"c\":\"hi\\n\\\"world\\\"\"}" ==
  .obj #[
    ("a", .int 1),
    ("b", .arr #[.bool true, .bool false, .null, .int (-7)]),
    ("c", .str "hi\n\"world\"")
  ]
#guard expectOkJson (escapeString "line1\nline2\t\"quoted\"\\slash") ==
  .str "line1\nline2\t\"quoted\"\\slash"
#guard (Json.parse "{unterminated").isOk == false

-- `info` request returns engine rules metadata
#guard
  let (_, resp) := handleRequest initSession "{\"type\":\"info\"}"
  let j := expectOkJson resp
  j.getBool? "ok" == some true && (j.getStr? "rulesIdentification").isSome

-- `parse_card` parses and canonically renders Oracle text
#guard
  let (_, resp) := handleRequest initSession
    "{\"type\":\"parse_card\",\"oracle\":\"Grizzly Bears\\n{1}{G}\\nCreature — Bear\\n2/2\"}"
  let j := expectOkJson resp
  j.getBool? "ok" == some true &&
    j.getStr? "name" == some "Grizzly Bears" &&
    j.getStr? "pt" == some "2/2"

-- Invalid Oracle text returns clean error JSON
#guard
  let (_, resp) := handleRequest initSession
    "{\"type\":\"parse_card\",\"oracle\":\"Not A Valid Card\"}"
  let j := expectOkJson resp
  j.getBool? "ok" == some false && (j.getStr? "error").isSome

-- Full session lifecycle: start -> choose first -> keep -> pass -> agent step -> undo
private def mountainOracle : String :=
  "Mountain\nBasic Land — Mountain\n({T}: Add {R}.)"

private def bearOracle : String :=
  "Grizzly Bears\n{1}{G}\nCreature — Bear\n2/2"

private def forestOracle : String :=
  "Forest\nBasic Land — Forest\n({T}: Add {G}.)"

private def mkTestDeckJson (oracle : String) (n : Nat) : String :=
  rawArr (Array.replicate n (rawStr oracle))

private def startTestReq : String :=
  rawObj #[
    ("type", rawStr "start"),
    ("mode", rawStr "interactive"),
    ("constructed", rawBool false),
    ("visible", rawBool true),
    ("norandom", rawBool false),
    ("seed", rawStr "20260807"),
    ("decides", rawNat 0),
    ("players", rawArr #[
      rawObj #[
        ("name", rawStr "Chandra"),
        ("deckId", rawStr "red"),
        ("oracleCards", mkTestDeckJson mountainOracle 40)
      ],
      rawObj #[
        ("name", rawStr "Nissa"),
        ("deckId", rawStr "green"),
        ("oracleCards", rawArr (Array.replicate 20 (rawStr forestOracle) ++ Array.replicate 20 (rawStr bearOracle)))
      ]
    ])
  ]

#guard
  let (st1, r1) := handleRequest initSession startTestReq
  let j1 := expectOkJson r1
  let (st2, r2) := handleRequest st1 "{\"type\":\"command\",\"line\":\"first Chandra\"}"
  let j2 := expectOkJson r2
  let (st3, r3) := handleRequest st2 "{\"type\":\"command\",\"line\":\"keep\"}"
  let j3 := expectOkJson r3
  let (st4, r4) := handleRequest st3 "{\"type\":\"agent_step\",\"count\":5}"
  let j4 := expectOkJson r4
  let (_, r5) := handleRequest st4 "{\"type\":\"undo\"}"
  let j5 := expectOkJson r5
  j1.getBool? "ok" == some true &&
    j1.getStr? "phase" == some "choose_first" &&
    j2.getBool? "ok" == some true &&
    j2.getStr? "phase" == some "playing" &&
    j3.getBool? "ok" == some true &&
    j4.getBool? "ok" == some true &&
    j5.getBool? "ok" == some true &&
    j5.getStr? "phase" == some "playing"

-- Visibility redaction hides opponent hand cards in player view
#guard
  let (st1, _) := handleRequest initSession startTestReq
  let (_, r2) := handleRequest st1 "{\"type\":\"command\",\"line\":\"first Chandra\"}"
  let j2 := expectOkJson r2
  match j2.getArr? "players" with
  | some pls =>
    match pls[1]?.bind (·.getArr? "hand") with
    | some oppHand => oppHand.size == 7 && oppHand.all (fun c => c.getBool? "hidden" == some true)
    | none => false
  | none => false

-- replay_all (--check) parity: rejects unfinished game, rejects leftover commands after game over,
-- and accepts a complete game (ignoring trailing session-only commands)
private def mkReplayStartReq (script : Array String) : String :=
  rawObj #[
    ("type", rawStr "start"),
    ("mode", rawStr "multiplayer"),
    ("constructed", rawBool false),
    ("visible", rawBool false),
    ("norandom", rawBool false),
    ("seed", rawStr "20260807"),
    ("decides", rawNat 0),
    ("script", rawArr (script.map rawStr)),
    ("players", rawArr #[
      rawObj #[
        ("name", rawStr "Chandra"),
        ("deckId", rawStr "red"),
        ("oracleCards", mkTestDeckJson mountainOracle 40)
      ],
      rawObj #[
        ("name", rawStr "Nissa"),
        ("deckId", rawStr "green"),
        ("oracleCards", mkTestDeckJson forestOracle 40)
      ]
    ])
  ]

#guard
  let (st1, _) := handleRequest initSession (mkReplayStartReq #["first Chandra", "keep"])
  let (_, r) := handleRequest st1 "{\"type\":\"replay_all\"}"
  let j := expectOkJson r
  j.getBool? "ok" == some false &&
    j.getBool? "over" == some false &&
    j.getStr? "error" == some "Game is not complete"

#guard
  let (st1, _) := handleRequest initSession
    (mkReplayStartReq #["first Chandra", "keep", "keep", "concede", "pass"])
  let (_, r) := handleRequest st1 "{\"type\":\"replay_all\"}"
  let j := expectOkJson r
  j.getBool? "ok" == some false &&
    j.getBool? "over" == some true &&
    j.getNat? "pendingScriptCount" == some 1 &&
    j.getStr? "error" == some "Unused command after the game ended: pass"

#guard
  let (st1, _) := handleRequest initSession
    (mkReplayStartReq #["first Chandra", "keep", "keep", "concede", "state"])
  let (_, r) := handleRequest st1 "{\"type\":\"replay_all\"}"
  let j := expectOkJson r
  j.getBool? "ok" == some true &&
    j.getBool? "over" == some true &&
    j.getNat? "pendingScriptCount" == some 0

-- Pithing Needle ETB replacement prompt serializes text-name input & suggestions and accepts `name`
private def swampOracle : String :=
  "Swamp\nBasic Land — Swamp\n({T}: Add {B}.)"

private def pithingNeedleOracle : String :=
  "Pithing Needle\n{1}\nArtifact\nAs this permanent enters, choose any card name.\nActivated abilities of sources with the chosen name can't be activated unless they're mana abilities."

#guard
  let req := rawObj #[
    ("type", rawStr "start"),
    ("mode", rawStr "multiplayer"),
    ("constructed", rawBool false),
    ("visible", rawBool false),
    ("norandom", rawBool true),
    ("seed", rawStr "1"),
    ("decides", rawNat 0),
    ("players", rawArr #[
      rawObj #[
        ("name", rawStr "Chandra"),
        ("deckId", rawStr "custom"),
        ("oracleCards", rawArr (Array.replicate 35 (rawStr swampOracle) ++ Array.replicate 5 (rawStr pithingNeedleOracle)))
      ],
      rawObj #[
        ("name", rawStr "Nissa"),
        ("deckId", rawStr "green"),
        ("oracleCards", mkTestDeckJson forestOracle 40)
      ]
    ])
  ]
  let (s, _) := handleRequest initSession req
  let (s, _) := handleRequest s "{\"type\":\"command\",\"line\":\"first Chandra\",\"autoAdvance\":false}"
  let (s, _) := handleRequest s "{\"type\":\"command\",\"line\":\"shuffle\",\"autoAdvance\":false}"
  let (s, _) := handleRequest s "{\"type\":\"command\",\"line\":\"shuffle\",\"autoAdvance\":false}"
  let (s, _) := handleRequest s "{\"type\":\"command\",\"line\":\"keep\",\"autoAdvance\":false}"
  let (s, _) := handleRequest s "{\"type\":\"command\",\"line\":\"keep\",\"autoAdvance\":false}"
  let (s, _) := handleRequest s "{\"type\":\"command\",\"line\":\"pass\",\"autoAdvance\":false}"
  let (s, rMain) := handleRequest s "{\"type\":\"command\",\"line\":\"pass\",\"autoAdvance\":false}"
  let jMain := expectOkJson rMain
  let hand := (jMain.getArr? "players").bind (fun ps => ps[0]?.bind (·.getArr? "hand")) |>.getD #[]
  let swampId? := (hand.find? (fun c => c.getStr? "name" == some "Swamp")).bind (·.getNat? "id")
  let needleId? := (hand.find? (fun c => c.getStr? "name" == some "Pithing Needle")).bind (·.getNat? "id")
  match swampId?, needleId? with
  | some sid, some nid =>
    let (s, _) := handleRequest s (rawObj #[("type", rawStr "command"), ("line", rawStr s!"play #{sid}"), ("autoAdvance", rawBool false)])
    let (s, _) := handleRequest s (rawObj #[("type", rawStr "command"), ("line", rawStr s!"cast #{nid}"), ("autoAdvance", rawBool false)])
    let (s, _) := handleRequest s "{\"type\":\"command\",\"line\":\"autopay\",\"autoAdvance\":false}"
    let (s, _) := handleRequest s "{\"type\":\"command\",\"line\":\"pass\",\"autoAdvance\":false}"
    let (s, rPrompt) := handleRequest s "{\"type\":\"command\",\"line\":\"pass\",\"autoAdvance\":false}"
    let jPrompt := expectOkJson rPrompt
    let pObj := jPrompt.field? "prompt"
    let hasNameInput :=
      (pObj.bind (·.getStr? "kind")) == some "replacement" &&
      (pObj.bind (·.getBool? "needsText")) == some true &&
      (pObj.bind (·.getStr? "textCommandPrefix")) == some "name" &&
      (pObj.bind (·.getStr? "textKind")) == some "card_name" &&
      ((pObj.bind (·.getArr? "textSuggestions")).map (fun arr => arr.any (fun x => x.asStr? == some "Swamp")) == some true)
    let (_, rAfter) := handleRequest s "{\"type\":\"command\",\"line\":\"name Swamp\",\"autoAdvance\":false}"
    let jAfter := expectOkJson rAfter
    hasNameInput && jAfter.getBool? "ok" == some true &&
      (jAfter.field? "prompt" |>.bind (·.getStr? "kind")) == some "priority"
  | _, _ => false

-- Proliferate and Time Travel prompts expose actionable candidates and accept tabletop commands
private def fireplaceOracle : String :=
  "Rotating Fireplace\n{3}\nArtifact\n{T}: Add the number of time counters on this permanent {C}.\n{4}, {T}: Time travel. Activate only as a sorcery.\nThis permanent enters tapped.\nThis permanent enters with a time counter on it."

private def timeTravelSorceryOracle : String :=
  "Wibbly-wobbly, Timey-wimey\n{1}{U}\nSorcery\nTime travel. Draw a card."

private def islandOracle : String :=
  "Island\nBasic Land — Island\n({T}: Add {U}.)"

private def darkRitualOracle : String :=
  "Dark Ritual\n{B}\nInstant\nAdd {B}{B}{B}."

private def pyreticRitualOracle : String :=
  "Pyretic Ritual\n{1}{R}\nInstant\nAdd {R}{R}{R}."

private def simianSpiritGuideOracle : String :=
  "Simian Spirit Guide\n{2}{R}\nCreature — Ape Spirit\n2/2\nExile this card from your hand: Add {R}."

private def ichorRatsOracle : String :=
  "Ichor Rats\n{1}{B}{B}\nCreature — Phyrexian Rat\n2/1\nInfect\nWhen this permanent enters, each player gets a poison counter."

private def whisperOfTheDrossOracle : String :=
  "Whisper of the Dross\n{B}\nInstant\nTarget creature gets -1/-1 until end of turn. Proliferate."

private def webCmd (s : WebSession) (line : String) : WebSession × Json :=
  let (s', r) := handleRequest s
    (rawObj #[("type", rawStr "command"), ("line", rawStr line), ("autoAdvance", rawBool false)])
  (s', expectOkJson r)

private def findZoneId (s : WebSession) (playerIdx : Nat) (zone : String) (cardName : String) : Option Nat :=
  let (_, r) := handleRequest s "{\"type\":\"state\"}"
  let j := expectOkJson r
  let cards := (j.getArr? "players").bind (fun ps => ps[playerIdx]?.bind (·.getArr? zone)) |>.getD #[]
  (cards.find? (fun c => c.getStr? "name" == some cardName)).bind (·.getNat? "id")

-- Proliferate prompt exposes both permanents with counters and poisoned players
#guard
  let deckCards : Array String :=
    Array.replicate 33 swampOracle ++
    #[swampOracle, darkRitualOracle, darkRitualOracle, darkRitualOracle,
      fireplaceOracle, ichorRatsOracle, whisperOfTheDrossOracle]
  let req := rawObj #[
    ("type", rawStr "start"),
    ("mode", rawStr "multiplayer"),
    ("constructed", rawBool false),
    ("visible", rawBool false),
    ("norandom", rawBool true),
    ("seed", rawStr "1"),
    ("decides", rawNat 0),
    ("players", rawArr #[
      rawObj #[
        ("name", rawStr "Chandra"),
        ("deckId", rawStr "custom"),
        ("oracleCards", rawArr (deckCards.map rawStr))
      ],
      rawObj #[
        ("name", rawStr "Nissa"),
        ("deckId", rawStr "custom"),
        ("oracleCards", mkTestDeckJson forestOracle 40)
      ]
    ])
  ]
  let castAndResolve2 (s : WebSession) (cardName : String) : WebSession :=
    match findZoneId s 0 "hand" cardName with
    | some id =>
      let (s, _) := webCmd s s!"cast #{id}"
      let (s, _) := webCmd s "autopay"
      let (s, _) := webCmd s "pass"
      (webCmd s "pass").1
    | none => s
  let (s, _) := handleRequest initSession req
  let (s, _) := webCmd s "first Chandra"
  let (s, _) := webCmd s "shuffle"
  let (s, _) := webCmd s "shuffle"
  let (s, _) := webCmd s "keep"
  let (s, _) := webCmd s "keep"
  let (s, _) := webCmd s "pass"
  let (s, _) := webCmd s "pass"
  -- Play Swamp, cast 3x Dark Ritual -> {B}{B}{B}{B}{B}{B}{B}
  let s := match findZoneId s 0 "hand" "Swamp" with | some id => (webCmd s s!"play #{id}").1 | none => s
  let s := castAndResolve2 s "Dark Ritual"
  let s := castAndResolve2 s "Dark Ritual"
  let s := castAndResolve2 s "Dark Ritual"
  -- Cast Rotating Fireplace ({3}, enters with 1 time counter) and Ichor Rats ({1}{B}{B}, ETB poisons both players)
  let s := castAndResolve2 s "Rotating Fireplace"
  let s := castAndResolve2 s "Ichor Rats"
  -- Resolve Ichor Rats ETB trigger (each player gets 1 poison counter)
  let (s, _) := webCmd s "pass"
  let (s, _) := webCmd s "pass"
  -- Cast Whisper of the Dross ({B}) targeting Ichor Rats -> Proliferate prompt with Fireplace + Chandra + Nissa
  match findZoneId s 0 "hand" "Whisper of the Dross", findZoneId s 0 "battlefield" "Ichor Rats" with
  | some wId, some ratsId =>
    let (s, _) := webCmd s s!"cast #{wId}"
    let (s, _) := webCmd s s!"target #{ratsId}"
    let (s, _) := webCmd s "autopay"
    let (s, _) := webCmd s "pass"
    let (s, jProlif) := webCmd s "pass"
    let pProlif := jProlif.field? "prompt"
    let cands := (pProlif.bind (·.getArr? "candidates")).getD #[]
    let fpCand? := cands.find? (fun c => (c.getNat? "id").isSome && c.getStr? "detail" == some "time ×1")
    let nissaCand? := cands.find? (fun c => c.getStr? "label" == some "Nissa" && c.getStr? "targetArg" == some "Nissa")
    match fpCand?.bind (·.getStr? "targetArg"), nissaCand?.bind (·.getStr? "targetArg") with
    | some fpArg, some plArg =>
      let promptOk :=
        (pProlif.bind (·.getStr? "kind")) == some "proliferate" &&
        (pProlif.bind (·.getStr? "commandPrefix")) == some "proliferate" &&
        (pProlif.bind (·.getStr? "emptyCommand")) == some "proliferate" &&
        cands.size == 3
      let (_, jAfter) := webCmd s s!"proliferate {fpArg} {plArg}"
      let nissaPoison :=
        (jAfter.getArr? "players").bind (fun ps => ps[1]?.bind (·.getNat? "poison"))
      promptOk && jAfter.getBool? "ok" == some true && nissaPoison == some 2
    | _, _ => false
  | _, _ => false

-- Time Travel prompt exposes actionable permanents with canAdd/canRemove and accepts `timetravel add/remove`
#guard
  let deckCards : Array String :=
    Array.replicate 33 mountainOracle ++
    #[islandOracle, simianSpiritGuideOracle, simianSpiritGuideOracle, simianSpiritGuideOracle,
      pyreticRitualOracle, fireplaceOracle, timeTravelSorceryOracle]
  let req := rawObj #[
    ("type", rawStr "start"),
    ("mode", rawStr "multiplayer"),
    ("constructed", rawBool false),
    ("visible", rawBool false),
    ("norandom", rawBool true),
    ("seed", rawStr "1"),
    ("decides", rawNat 0),
    ("players", rawArr #[
      rawObj #[
        ("name", rawStr "Chandra"),
        ("deckId", rawStr "custom"),
        ("oracleCards", rawArr (deckCards.map rawStr))
      ],
      rawObj #[
        ("name", rawStr "Nissa"),
        ("deckId", rawStr "custom"),
        ("oracleCards", mkTestDeckJson forestOracle 40)
      ]
    ])
  ]
  let castAndResolve2 (s : WebSession) (cardName : String) : WebSession :=
    match findZoneId s 0 "hand" cardName with
    | some id =>
      let (s, _) := webCmd s s!"cast #{id}"
      let (s, _) := webCmd s "autopay"
      let (s, _) := webCmd s "pass"
      (webCmd s "pass").1
    | none => s
  let (s, _) := handleRequest initSession req
  let (s, _) := webCmd s "first Chandra"
  let (s, _) := webCmd s "shuffle"
  let (s, _) := webCmd s "shuffle"
  let (s, _) := webCmd s "keep"
  let (s, _) := webCmd s "keep"
  let (s, _) := webCmd s "pass"
  let (s, _) := webCmd s "pass"
  let s := match findZoneId s 0 "hand" "Island" with | some id => (webCmd s s!"play #{id}").1 | none => s
  let s := match findZoneId s 0 "hand" "Simian Spirit Guide" with | some id => (webCmd s s!"activate #{id}").1 | none => s
  let s := match findZoneId s 0 "hand" "Simian Spirit Guide" with | some id => (webCmd s s!"activate #{id}").1 | none => s
  let s := match findZoneId s 0 "hand" "Simian Spirit Guide" with | some id => (webCmd s s!"activate #{id}").1 | none => s
  let s := castAndResolve2 s "Pyretic Ritual"
  let s := castAndResolve2 s "Rotating Fireplace"
  match findZoneId s 0 "hand" "Wibbly-wobbly, Timey-wimey" with
  | none => false
  | some tt =>
    let (s, _) := webCmd s s!"cast #{tt}"
    let (s, _) := webCmd s "autopay"
    let (s, _) := webCmd s "pass"
    let (s, jTT) := webCmd s "pass"
    let pTT := jTT.field? "prompt"
    let cands := (pTT.bind (·.getArr? "candidates")).getD #[]
    match cands[0]?.bind (·.getNat? "id") with
    | none => false
    | some oid =>
      let promptOk :=
        (pTT.bind (·.getStr? "kind")) == some "time_travel" &&
        cands.size == 1 &&
        (cands[0]?.bind (·.getBool? "canAdd")) == some true &&
        (cands[0]?.bind (·.getBool? "canRemove")) == some true &&
        (cands[0]?.bind (·.getNat? "timeCounters")) == some 1
      let (_, jAfter) := webCmd s s!"timetravel add #{oid}"
      promptOk && jAfter.getBool? "ok" == some true

-- 3-player attack builder emits per-defender `at <player>` destinations and `exert #id`
private def ahnCropCrasherOracle : String :=
  "Ahn-Crop Crasher\n{2}{R}\nCreature — Minotaur Warrior\n3/2\nHaste\nYou may exert this creature as it attacks.\nWhenever you exert this permanent as it attacks, target creature can't block this turn."

private def ragingGoblinOracle : String :=
  "Raging Goblin\n{R}\nCreature — Goblin Berserker\n1/1\nHaste"

#guard
  let deckCards : Array String :=
    Array.replicate 33 mountainOracle ++
    #[mountainOracle, mountainOracle, simianSpiritGuideOracle, simianSpiritGuideOracle,
      pyreticRitualOracle, ahnCropCrasherOracle, ragingGoblinOracle]
  let req := rawObj #[
    ("type", rawStr "start"),
    ("mode", rawStr "multiplayer"),
    ("constructed", rawBool false),
    ("visible", rawBool false),
    ("norandom", rawBool true),
    ("seed", rawStr "1"),
    ("decides", rawNat 0),
    ("players", rawArr #[
      rawObj #[
        ("name", rawStr "Chandra"),
        ("deckId", rawStr "custom"),
        ("oracleCards", rawArr (deckCards.map rawStr))
      ],
      rawObj #[
        ("name", rawStr "Nissa"),
        ("deckId", rawStr "custom"),
        ("oracleCards", mkTestDeckJson forestOracle 40)
      ],
      rawObj #[
        ("name", rawStr "Liliana"),
        ("deckId", rawStr "custom"),
        ("oracleCards", mkTestDeckJson swampOracle 40)
      ]
    ])
  ]
  let pass3 (s : WebSession) : WebSession × Json :=
    let (s, _) := webCmd s "pass"
    let (s, _) := webCmd s "pass"
    webCmd s "pass"
  let castAndResolve3 (s : WebSession) (cardName : String) : WebSession :=
    match findZoneId s 0 "hand" cardName with
    | some id =>
      let (s, _) := webCmd s s!"cast #{id}"
      let (s, _) := webCmd s "autopay"
      (pass3 s).1
    | none => s
  let (s, _) := handleRequest initSession req
  let (s, _) := webCmd s "first Chandra"
  let (s, _) := webCmd s "shuffle"
  let (s, _) := webCmd s "shuffle"
  let (s, _) := webCmd s "shuffle"
  let (s, _) := webCmd s "keep"
  let (s, _) := webCmd s "keep"
  let (s, _) := webCmd s "keep"
  -- Upkeep -> Draw -> Precombat Main (CR 103.8a: 3+ player games draw on Turn 1)
  let (s, _) := pass3 s
  let (s, _) := pass3 s
  -- Play Mountain, exile 2x Simian Spirit Guide, cast Pyretic Ritual -> {R}{R}{R}{R}
  let s := match findZoneId s 0 "hand" "Mountain" with | some id => (webCmd s s!"play #{id}").1 | none => s
  let s := match findZoneId s 0 "hand" "Simian Spirit Guide" with | some id => (webCmd s s!"activate #{id}").1 | none => s
  let s := match findZoneId s 0 "hand" "Simian Spirit Guide" with | some id => (webCmd s s!"activate #{id}").1 | none => s
  let s := castAndResolve3 s "Pyretic Ritual"
  -- Cast Ahn-Crop Crasher ({2}{R}, Haste) and Raging Goblin ({R}, Haste)
  let s := castAndResolve3 s "Ahn-Crop Crasher"
  let s := castAndResolve3 s "Raging Goblin"
  -- Precombat Main -> Beginning of Combat -> Declare Attackers
  let (s, _) := pass3 s
  let (s, jAtk) := pass3 s
  let pAtk := jAtk.field? "prompt"
  let attackers := (pAtk.bind (·.getArr? "attackers")).getD #[]
  let dests := (pAtk.bind (·.getArr? "destinations")).getD #[]
  let crasherAtt? := attackers.find? (fun a => a.getStr? "name" == some "Ahn-Crop Crasher")
  let goblinAtt? := attackers.find? (fun a => a.getStr? "name" == some "Raging Goblin")
  let dest0? := dests[0]?.bind (·.getStr? "arg")
  let dest1? := dests[1]?.bind (·.getStr? "arg")
  match crasherAtt?.bind (·.getNat? "id"), goblinAtt?.bind (·.getNat? "id"), dest0?, dest1? with
  | some caId, some gaId, some d0, some d1 =>
    let hasMeta :=
      (pAtk.bind (·.getStr? "kind")) == some "declare_attackers" &&
      (crasherAtt?.bind (·.getBool? "canExert")) == some true &&
      d0 == "at Nissa" && d1 == "at Liliana"
    let (_, jDecl) := webCmd s s!"attack #{caId} {d0} #{gaId} {d1} exert #{caId}"
    hasMeta && jDecl.getBool? "ok" == some true
  | _, _, _, _ => false

-- Graveyard Flashback: Daydream exposes `Flashback {2}{W}` when castable and `cannotCastReason` when no target exists
private def plainsOracle : String :=
  "Plains\nBasic Land — Plains\n({T}: Add {W}.)"

private def memniteOracle : String :=
  "Memnite\n{0}\nArtifact Creature — Construct\n1/1"

private def lightningBoltOracle : String :=
  "Lightning Bolt\n{R}\nInstant\nThis spell deals 3 damage to any target."

private def daydreamOracle : String :=
  "Daydream\n{W}\nSorcery\nFlashback {2}{W}\nExile target creature you control. Return those cards onto the battlefield under its owner's control with a +1/+1 counter on it."

#guard
  let deckCards : Array String :=
    Array.replicate 33 plainsOracle ++
    #[plainsOracle, memniteOracle, daydreamOracle, simianSpiritGuideOracle,
      lightningBoltOracle, plainsOracle, plainsOracle]
  let req := rawObj #[
    ("type", rawStr "start"),
    ("mode", rawStr "multiplayer"),
    ("constructed", rawBool false),
    ("visible", rawBool false),
    ("norandom", rawBool true),
    ("seed", rawStr "1"),
    ("decides", rawNat 0),
    ("players", rawArr #[
      rawObj #[
        ("name", rawStr "Elspeth"),
        ("deckId", rawStr "custom"),
        ("oracleCards", rawArr (deckCards.map rawStr))
      ],
      rawObj #[
        ("name", rawStr "Nissa"),
        ("deckId", rawStr "custom"),
        ("oracleCards", mkTestDeckJson forestOracle 40)
      ]
    ])
  ]
  let (s, _) := handleRequest initSession req
  let (s, _) := webCmd s "first Elspeth"
  let (s, _) := webCmd s "shuffle"
  let (s, _) := webCmd s "shuffle"
  let (s, _) := webCmd s "keep"
  let (s, _) := webCmd s "keep"
  let (s, _) := webCmd s "pass"
  let (s, _) := webCmd s "pass"
  -- Play Plains, cast Memnite ({0}), cast Daydream ({W}) targeting Memnite -> Daydream resolves to GY
  let s := match findZoneId s 0 "hand" "Plains" with | some id => (webCmd s s!"play #{id}").1 | none => s
  let s := match findZoneId s 0 "hand" "Memnite" with
    | some id =>
      let (s, _) := webCmd s s!"cast #{id}"
      let (s, _) := webCmd s "autopay"
      let (s, _) := webCmd s "pass"
      (webCmd s "pass").1
    | none => s
  match findZoneId s 0 "hand" "Daydream", findZoneId s 0 "battlefield" "Memnite" with
  | some ddHand, some memId =>
    let (s, _) := webCmd s s!"cast #{ddHand}"
    let (s, _) := webCmd s s!"target #{memId}"
    let (s, _) := webCmd s "autopay"
    let (s, _) := webCmd s "pass"
    let (s, jAfterDd) := webCmd s "pass"
    let gy1 := (jAfterDd.getArr? "players").bind (fun ps => ps[0]?.bind (·.getArr? "graveyard")) |>.getD #[]
    let ddGy1? := gy1.find? (fun c => c.getStr? "name" == some "Daydream")
    let acts1 := (ddGy1?.bind (·.getArr? "actions")).getD #[]
    let castCmd? := acts1[0]?.bind (·.getStr? "command")
    let castableOk :=
      acts1.size == 1 &&
      (acts1[0]?.bind (·.getStr? "label")) == some "Flashback {2}{W}" &&
      (ddGy1?.bind (·.getStr? "cannotCastReason")).isNone &&
      match castCmd? with
      | some c => (webCmd s c).2.getBool? "ok" == some true
      | none => false
    -- Now remove Memnite via Simian Spirit Guide + Lightning Bolt -> Daydream has no legal target
    let s := match findZoneId s 0 "hand" "Simian Spirit Guide" with
      | some id => (webCmd s s!"activate #{id}").1
      | none => s
    match findZoneId s 0 "hand" "Lightning Bolt", findZoneId s 0 "battlefield" "Memnite" with
    | some boltId, some memId2 =>
      let (s, _) := webCmd s s!"cast #{boltId}"
      let (s, _) := webCmd s s!"target #{memId2}"
      let (s, _) := webCmd s "autopay"
      let (s, _) := webCmd s "pass"
      let (_, jNoCrea) := webCmd s "pass"
      let gy2 := (jNoCrea.getArr? "players").bind (fun ps => ps[0]?.bind (·.getArr? "graveyard")) |>.getD #[]
      let ddGy2? := gy2.find? (fun c => c.getStr? "name" == some "Daydream")
      let acts2 := (ddGy2?.bind (·.getArr? "actions")).getD #[]
      let blockedOk :=
        acts2.isEmpty &&
        (ddGy2?.bind (·.getStr? "cannotCastReason")) == some "Daydream requires a target"
      castableOk && blockedOk
    | _, _ => false
  | _, _ => false

-- Foretell in exile (CR 702.143a): foretelling player sees printed identity on Turn 1 and later turns,
-- opponent sees a hidden face-down card in player view, and later-turn exile exposes cannotCastReason
-- without a legal target and `Cast from Exile` once a legal target exists.
private def ravenformOracle : String :=
  "Ravenform\n{2}{U}\nSorcery\nExile target artifact or creature. Its controller creates a 1/1 blue Bird creature token with flying.\nForetell {U} (During your turn, you may pay {2} and exile this card from your hand face down. Cast it on a later turn for its foretell cost.)"

private def advanceToTurn3Main (s : WebSession) (lastJson : Json) : Nat → WebSession × Json
  | 0 => (s, lastJson)
  | fuel + 1 =>
    let atTarget :=
      lastJson.getNat? "turnNumber" == some 3 &&
      lastJson.getStr? "step" == some "precombatMain" &&
      lastJson.getNat? "priorityPlayer" == some 0 &&
      (lastJson.field? "prompt" |>.bind (·.getStr? "kind")) == some "priority"
    if atTarget then (s, lastJson)
    else
      let cmd :=
        if (lastJson.field? "prompt" |>.bind (·.getStr? "kind")) == some "declare_attackers" then
          "noattack"
        else "pass"
      let (s', j') := webCmd s cmd
      advanceToTurn3Main s' j' fuel

private def findFaceDownExile (j : Json) : Option Json :=
  ((j.getArr? "exile").getD #[]).find? (fun c => c.getBool? "faceDown" == some true)

#guard
  let deckCards : Array String :=
    Array.replicate 33 islandOracle ++
    #[islandOracle, islandOracle, islandOracle, memniteOracle,
      simianSpiritGuideOracle, simianSpiritGuideOracle, ravenformOracle]
  let req := rawObj #[
    ("type", rawStr "start"),
    ("mode", rawStr "multiplayer"),
    ("constructed", rawBool false),
    ("visible", rawBool true),
    ("norandom", rawBool true),
    ("seed", rawStr "1"),
    ("decides", rawNat 0),
    ("players", rawArr #[
      rawObj #[
        ("name", rawStr "Elspeth"),
        ("deckId", rawStr "custom"),
        ("oracleCards", rawArr (deckCards.map rawStr))
      ],
      rawObj #[
        ("name", rawStr "Nissa"),
        ("deckId", rawStr "custom"),
        ("oracleCards", mkTestDeckJson forestOracle 40)
      ]
    ])
  ]
  let (s, _) := handleRequest initSession req
  let (s, _) := webCmd s "first Elspeth"
  let (s, _) := webCmd s "shuffle"
  let (s, _) := webCmd s "shuffle"
  let (s, _) := webCmd s "keep"
  let (s, _) := webCmd s "keep"
  let (s, _) := webCmd s "pass"
  let (s, _) := webCmd s "pass"
  -- Play Island, exile 2x Simian Spirit Guide -> {R}{R}, foretell Ravenform
  let s := match findZoneId s 0 "hand" "Island" with | some id => (webCmd s s!"play #{id}").1 | none => s
  let s := match findZoneId s 0 "hand" "Simian Spirit Guide" with | some id => (webCmd s s!"activate #{id}").1 | none => s
  let s := match findZoneId s 0 "hand" "Simian Spirit Guide" with | some id => (webCmd s s!"activate #{id}").1 | none => s
  match findZoneId s 0 "hand" "Ravenform" with
  | some rfHand =>
    let (s, jForetold) := webCmd s s!"foretell #{rfHand}"
    let rf1? := findFaceDownExile jForetold
    let hasPrintedIdentity (c? : Option Json) : Bool :=
      (c?.bind (·.getStr? "name")) == some "Ravenform" &&
      (c?.bind (·.getBool? "faceDown")) == some true &&
      (c?.bind (·.getBool? "hidden")) == some false &&
      (c?.bind (·.getStr? "manaCost")) == some "{2}{U}" &&
      (c?.bind (·.getStr? "typeLine")) == some "Sorcery" &&
      match c?.bind (·.getStr? "oracleText") with
      | some txt => (txt.splitOn "Exile target artifact or creature").length > 1 && (txt.splitOn "Emblem").length == 1
      | none => false
    let turn1OwnerOk :=
      jForetold.getBool? "ok" == some true &&
      hasPrintedIdentity rf1? &&
      ((rf1?.bind (·.getArr? "actions")).getD #[]).isEmpty
    -- Pass priority to Nissa -> player view switches to Nissa, who must see a hidden face-down exiled card
    let (s, jOpp) := webCmd s "pass"
    let oppRf? := findFaceDownExile jOpp
    let oppHiddenOk :=
      (oppRf?.bind (·.getStr? "name")) == some "Face-down Exiled Card" &&
      (oppRf?.bind (·.getBool? "faceDown")) == some true &&
      (oppRf?.bind (·.getBool? "hidden")) == some true &&
      ((oppRf?.bind (·.getArr? "actions")).getD #[]).isEmpty &&
      (oppRf?.bind (·.getStr? "cannotCastReason")).isNone
    -- Advance to Turn 3 Elspeth Precombat Main (no creatures/artifacts on battlefield)
    let (s, jTurn3) := advanceToTurn3Main s jOpp 60
    let rfNoTarget? := findFaceDownExile jTurn3
    let laterNoTargetOk :=
      jTurn3.getNat? "turnNumber" == some 3 &&
      jTurn3.getStr? "step" == some "precombatMain" &&
      hasPrintedIdentity rfNoTarget? &&
      ((rfNoTarget?.bind (·.getArr? "actions")).getD #[]).isEmpty &&
      (rfNoTarget?.bind (·.getStr? "cannotCastReason")) == some "Ravenform requires a target"
    -- Cast Memnite ({0}) so Ravenform has a legal target on the battlefield
    match findZoneId s 0 "hand" "Memnite" with
    | some memHand =>
      let (s, _) := webCmd s s!"cast #{memHand}"
      let (s, _) := webCmd s "autopay"
      let (s, _) := webCmd s "pass"
      let (s, jWithTarget) := webCmd s "pass"
      let rfWithTarget? := findFaceDownExile jWithTarget
      let acts := (rfWithTarget?.bind (·.getArr? "actions")).getD #[]
      let castCmd? := acts[0]?.bind (·.getStr? "command")
      let laterCastableOk :=
        hasPrintedIdentity rfWithTarget? &&
        acts.size == 1 &&
        (acts[0]?.bind (·.getStr? "label")) == some "Cast from Exile" &&
        (rfWithTarget?.bind (·.getStr? "cannotCastReason")).isNone &&
        match castCmd?, findZoneId s 0 "battlefield" "Memnite" with
        | some c, some memBf =>
          let (s1, jCast) := webCmd s c
          let (s2, jTgt) := webCmd s1 s!"target #{memBf}"
          let (_, jPay) := webCmd s2 "autopay"
          jCast.getBool? "ok" == some true &&
          jTgt.getBool? "ok" == some true &&
          jPay.getBool? "ok" == some true
        | _, _ => false
      turn1OwnerOk && oppHiddenOk && laterNoTargetOk && laterCastableOk
    | none => false
  | none => false

end Mtg.Demo.WebTests
