/-!
# Mtg.Demo.WebJson

Zero-dependency pure-Lean JSON value type, terminating parser, and canonical
encoder used by `Mtg.Demo.Web` so the browser WebAssembly build stays strictly
above `Init` + `Std` without linking the Lean compiler (`libLean`).
-/

namespace Mtg.Demo.WebJson

/-- Minimal JSON value representation for client-side Web Demo requests. -/
inductive Json where
  | null
  | bool (b : Bool)
  | int (n : Int)
  | str (s : String)
  | arr (xs : Array Json)
  | obj (fields : Array (String × Json))
deriving Inhabited, BEq

namespace Json

private def hexDigit (n : Nat) : Char :=
  match n % 16 with
  | 0 => '0' | 1 => '1' | 2 => '2' | 3 => '3'
  | 4 => '4' | 5 => '5' | 6 => '6' | 7 => '7'
  | 8 => '8' | 9 => '9' | 10 => 'a' | 11 => 'b'
  | 12 => 'c' | 13 => 'd' | 14 => 'e' | _ => 'f'

/-- Escape a Lean `String` as a quoted JSON string literal. -/
def escapeString (s : String) : String :=
  Id.run do
    let mut out : String := "\""
    for c in s.toList do
      match c with
      | '"' => out := out ++ "\\\""
      | '\\' => out := out ++ "\\\\"
      | '\n' => out := out ++ "\\n"
      | '\r' => out := out ++ "\\r"
      | '\t' => out := out ++ "\\t"
      | _ =>
        let code := c.toNat
        if code < 0x20 then
          out := out ++ s!"\\u00{hexDigit (code / 16)}{hexDigit (code % 16)}"
        else
          out := out.push c
    return out.push '"'

/-- Direct raw-JSON helpers for building serialized responses without an AST pass. -/
def rawNull : String := "null"
def rawBool (b : Bool) : String := if b then "true" else "false"
def rawNat (n : Nat) : String := toString n
def rawInt (n : Int) : String := toString n
def rawStr (s : String) : String := escapeString s
def rawOptStr : Option String → String
  | none => "null"
  | some s => escapeString s
def rawOptNat : Option Nat → String
  | none => "null"
  | some n => toString n
def rawOptInt : Option Int → String
  | none => "null"
  | some n => toString n
def rawArr (items : Array String) : String :=
  "[" ++ String.intercalate "," items.toList ++ "]"
def rawObj (fields : Array (String × String)) : String :=
  let pairs := fields.toList.map fun (k, v) => s!"{escapeString k}:{v}"
  "{" ++ String.intercalate "," pairs ++ "}"

/-- Serialize a `Json` value to compact UTF-8 JSON text. -/
partial def render : Json → String
  | .null => "null"
  | .bool b => rawBool b
  | .int n => toString n
  | .str s => escapeString s
  | .arr xs => rawArr (xs.map render)
  | .obj fs => rawObj (fs.map fun (k, v) => (k, render v))

/-- Look up the first matching field in a JSON object. -/
def field? (j : Json) (key : String) : Option Json :=
  match j with
  | .obj fs => (fs.find? (fun (k, _) => k == key)).map (·.2)
  | _ => none

def asStr? : Json → Option String
  | .str s => some s
  | _ => none

def asBool? : Json → Option Bool
  | .bool b => some b
  | _ => none

def asInt? : Json → Option Int
  | .int n => some n
  | _ => none

def asNat? : Json → Option Nat
  | .int n => if n >= 0 then some n.toNat else none
  | _ => none

def asArr? : Json → Option (Array Json)
  | .arr xs => some xs
  | _ => none

def getStr? (j : Json) (key : String) : Option String :=
  (j.field? key).bind asStr?

def getBool? (j : Json) (key : String) : Option Bool :=
  (j.field? key).bind asBool?

def getNat? (j : Json) (key : String) : Option Nat :=
  (j.field? key).bind asNat?

def getInt? (j : Json) (key : String) : Option Int :=
  (j.field? key).bind asInt?

def getArr? (j : Json) (key : String) : Option (Array Json) :=
  (j.field? key).bind asArr?

def getStrArray (j : Json) (key : String) : Array String :=
  match j.getArr? key with
  | none => #[]
  | some xs => xs.filterMap asStr?

/-! ### Recursive-Descent Parser -/

private def isWs (c : Char) : Bool :=
  c == ' ' || c == '\t' || c == '\n' || c == '\r'

private def skipWs (cs : Array Char) (i : Nat) : Nat :=
  if h : i < cs.size then
    if isWs (cs[i]'h) then skipWs cs (i + 1) else i
  else i
termination_by cs.size - i

private def hexVal? (c : Char) : Option Nat :=
  if '0' ≤ c && c ≤ '9' then some (c.toNat - '0'.toNat)
  else if 'a' ≤ c && c ≤ 'f' then some (10 + c.toNat - 'a'.toNat)
  else if 'A' ≤ c && c ≤ 'F' then some (10 + c.toNat - 'A'.toNat)
  else none

private def parseHex4 (cs : Array Char) (i : Nat) : Except String Nat := do
  if h : i + 3 < cs.size then
    let some d0 := hexVal? (cs[i]'(by omega)) | throw "Invalid \\u hex escape"
    let some d1 := hexVal? (cs[i + 1]'(by omega)) | throw "Invalid \\u hex escape"
    let some d2 := hexVal? (cs[i + 2]'(by omega)) | throw "Invalid \\u hex escape"
    let some d3 := hexVal? (cs[i + 3]'h) | throw "Invalid \\u hex escape"
    return d0 * 4096 + d1 * 256 + d2 * 16 + d3
  else
    throw "Truncated \\u escape in JSON string"

private def parseStringLoop (cs : Array Char) (i : Nat) (acc : String) :
    Except String (String × Nat) :=
  if h : i < cs.size then
    let c := cs[i]'h
    if c == '"' then .ok (acc, i + 1)
    else if c == '\\' then
      if h2 : i + 1 < cs.size then
        match cs[i + 1]'h2 with
        | '"' => parseStringLoop cs (i + 2) (acc.push '"')
        | '\\' => parseStringLoop cs (i + 2) (acc.push '\\')
        | '/' => parseStringLoop cs (i + 2) (acc.push '/')
        | 'b' => parseStringLoop cs (i + 2) (acc.push '\x08')
        | 'f' => parseStringLoop cs (i + 2) (acc.push '\x0c')
        | 'n' => parseStringLoop cs (i + 2) (acc.push '\n')
        | 'r' => parseStringLoop cs (i + 2) (acc.push '\r')
        | 't' => parseStringLoop cs (i + 2) (acc.push '\t')
        | 'u' =>
          match parseHex4 cs (i + 2) with
          | .error e => .error e
          | .ok code =>
            -- Handle UTF-16 surrogate pairs when present
            if 0xD800 ≤ code && code ≤ 0xDBFF then
              if hs : i + 7 < cs.size then
                if cs[i + 6]'(by omega) == '\\' && cs[i + 7]'hs == 'u' then
                  match parseHex4 cs (i + 8) with
                  | .error e => .error e
                  | .ok low =>
                    if 0xDC00 ≤ low && low ≤ 0xDFFF then
                      let cp := 0x10000 + ((code - 0xD800) * 0x400) + (low - 0xDC00)
                      parseStringLoop cs (i + 12) (acc.push (Char.ofNat cp))
                    else
                      parseStringLoop cs (i + 6) (acc.push '\uFFFD')
                else
                  parseStringLoop cs (i + 6) (acc.push '\uFFFD')
              else
                parseStringLoop cs (i + 6) (acc.push '\uFFFD')
            else
              parseStringLoop cs (i + 6) (acc.push (Char.ofNat code))
        | other => .error s!"Unknown JSON escape \\{other}"
      else
        .error "Unterminated escape in JSON string"
    else
      parseStringLoop cs (i + 1) (acc.push c)
  else
    .error "Unterminated JSON string"
termination_by cs.size - i

private def parseString (cs : Array Char) (i : Nat) : Except String (String × Nat) :=
  if h : i < cs.size then
    if cs[i]'h == '"' then parseStringLoop cs (i + 1) ""
    else .error "Expected '\"' to start JSON string"
  else
    .error "Unexpected end of input while expecting string"

private def matchKeyword (cs : Array Char) (i : Nat) (kw : List Char) : Option Nat :=
  match kw with
  | [] => some i
  | c :: rest =>
    if h : i < cs.size then
      if cs[i]'h == c then matchKeyword cs (i + 1) rest else none
    else none

private def parseDigits (cs : Array Char) (i : Nat) (acc : Nat) (seen : Bool) :
    Option (Nat × Nat) :=
  if h : i < cs.size then
    let c := cs[i]'h
    if '0' ≤ c && c ≤ '9' then
      parseDigits cs (i + 1) (acc * 10 + (c.toNat - '0'.toNat)) true
    else if seen then some (acc, i) else none
  else if seen then some (acc, i) else none
termination_by cs.size - i

private def skipNumTail (cs : Array Char) (i : Nat) : Nat :=
  if h : i < cs.size then
    let c := cs[i]'h
    if ('0' ≤ c && c ≤ '9') || c == '.' || c == 'e' || c == 'E' || c == '+' || c == '-' then
      skipNumTail cs (i + 1)
    else i
  else i
termination_by cs.size - i

private def parseNumber (cs : Array Char) (i : Nat) : Except String (Int × Nat) :=
  let (neg, i1) :=
    if h : i < cs.size then
      if cs[i]'h == '-' then (true, i + 1) else (false, i)
    else (false, i)
  match parseDigits cs i1 0 false with
  | none => .error "Invalid JSON number"
  | some (mag, i2) =>
    let i3 := skipNumTail cs i2
    let v : Int := if neg then -(Int.ofNat mag) else Int.ofNat mag
    .ok (v, i3)

private def parseValueFuel (fuel : Nat) (cs : Array Char) (i : Nat) :
    Except String (Json × Nat) :=
  match fuel with
  | 0 => .error "JSON nesting depth exceeded"
  | fuel' + 1 =>
    let i := skipWs cs i
    if h : i < cs.size then
      let c := cs[i]'h
      if c == '"' then
        (parseString cs i).map fun (s, next) => (.str s, next)
      else if c == 't' then
        match matchKeyword cs i ['t', 'r', 'u', 'e'] with
        | some next => .ok (.bool true, next)
        | none => .error "Invalid JSON token starting with 't'"
      else if c == 'f' then
        match matchKeyword cs i ['f', 'a', 'l', 's', 'e'] with
        | some next => .ok (.bool false, next)
        | none => .error "Invalid JSON token starting with 'f'"
      else if c == 'n' then
        match matchKeyword cs i ['n', 'u', 'l', 'l'] with
        | some next => .ok (.null, next)
        | none => .error "Invalid JSON token starting with 'n'"
      else if c == '-' || ('0' ≤ c && c ≤ '9') then
        (parseNumber cs i).map fun (n, next) => (.int n, next)
      else if c == '[' then
        parseArrayLoop fuel' cs (i + 1) #[]
      else if c == '{' then
        parseObjectLoop fuel' cs (i + 1) #[]
      else
        .error s!"Unexpected character '{c}' in JSON"
    else
      .error "Unexpected end of JSON input"
where
  parseArrayLoop (fuel' : Nat) (cs : Array Char) (i : Nat) (acc : Array Json) :
      Except String (Json × Nat) :=
    let i := skipWs cs i
    if h : i < cs.size then
      if cs[i]'h == ']' then .ok (.arr acc, i + 1)
      else
        match fuel' with
        | 0 => .error "JSON array size/depth exceeded"
        | f + 1 =>
          match parseValueFuel f cs i with
          | .error e => .error e
          | .ok (v, next) =>
            let next := skipWs cs next
            if hn : next < cs.size then
              let sep := cs[next]'hn
              if sep == ',' then parseArrayLoop f cs (next + 1) (acc.push v)
              else if sep == ']' then .ok (.arr (acc.push v), next + 1)
              else .error s!"Expected ',' or ']' in JSON array, got '{sep}'"
            else
              .error "Unterminated JSON array"
    else
      .error "Unterminated JSON array"

  parseObjectLoop (fuel' : Nat) (cs : Array Char) (i : Nat) (acc : Array (String × Json)) :
      Except String (Json × Nat) :=
    let i := skipWs cs i
    if h : i < cs.size then
      if cs[i]'h == '}' then .ok (.obj acc, i + 1)
      else
        match fuel' with
        | 0 => .error "JSON object size/depth exceeded"
        | f + 1 =>
          match parseString cs i with
          | .error e => .error e
          | .ok (k, afterKey) =>
            let afterKey := skipWs cs afterKey
            if hc : afterKey < cs.size then
              if cs[afterKey]'hc != ':' then
                .error "Expected ':' after JSON object key"
              else
                match parseValueFuel f cs (afterKey + 1) with
                | .error e => .error e
                | .ok (v, next) =>
                  let next := skipWs cs next
                  if hn : next < cs.size then
                    let sep := cs[next]'hn
                    if sep == ',' then parseObjectLoop f cs (next + 1) (acc.push (k, v))
                    else if sep == '}' then .ok (.obj (acc.push (k, v)), next + 1)
                    else .error s!"Expected ',' or '}}' in JSON object, got '{sep}'"
                  else
                    .error "Unterminated JSON object"
            else
              .error "Unexpected end of JSON object after key"
    else
      .error "Unterminated JSON object"

/-- Parse a UTF-8 JSON document. Uses structural fuel bounded by input size so
parsing is always total and terminates on arbitrary input. -/
def parse (text : String) : Except String Json := do
  let cs := text.toList.toArray
  let (val, idx) ← parseValueFuel (cs.size + 64) cs 0
  let rest := skipWs cs idx
  if rest < cs.size then
    .error "Trailing content after JSON value"
  else
    .ok val

end Json

end Mtg.Demo.WebJson
