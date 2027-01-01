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

end Mtg.Demo.WebTests
