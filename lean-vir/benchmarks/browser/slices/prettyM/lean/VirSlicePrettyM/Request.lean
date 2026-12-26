module

public import Lean.Data.Json
public import VirSlicePrettyM.Exports

/-!
Shared pure compact `Std.Format` JSON request decoder and styled trace JSON
encoder used by both `VirSlicePrettyM.NativeOracle` and
`VirSlicePrettyM.NativeBench`.
-/

public section

namespace VirSlicePrettyM

open Lean

structure DecodedRequest where
  format : Std.Format
  width : Nat
  indent : Nat
  column : Nat

private def parseBehavior (j? : Option Json) : Except String Std.Format.FlattenBehavior :=
  match j? with
  | none => .ok .allOrNone
  | some .null => .ok .allOrNone
  | some (.str "allOrNone") => .ok .allOrNone
  | some (.str "fill") => .ok .fill
  | some (.num n) =>
    if n == 0 then .ok .allOrNone
    else if n == 1 then .ok .fill
    else .error s!"unsupported group behavior number: {n}"
  | some other => .error s!"unsupported group behavior: {other}"

private def maxSafeJsInt : Int := 9007199254740991

private def isAsciiDigit (c : Char) : Bool :=
  '0' ≤ c && c ≤ '9'

private def isCanonicalNatDecimal (s : String) : Bool :=
  if s == "0" then true
  else
    match s.toList with
    | [] => false
    | c :: rest => '1' ≤ c && c ≤ '9' && rest.all isAsciiDigit

private def isCanonicalIntDecimal (s : String) : Bool :=
  if isCanonicalNatDecimal s then true
  else
    match s.toList with
    | '-' :: c :: rest => '1' ≤ c && c ≤ '9' && rest.all isAsciiDigit
    | _ => false

def parseNatField (obj : Json) (key : String) (defaultVal : Option Nat := none) :
    Except String Nat :=
  match obj.getObjVal? key with
  | .error _ =>
    match defaultVal with
    | some d => .ok d
    | none => .error s!"missing required Nat field '{key}'"
  | .ok .null =>
    match defaultVal with
    | some d => .ok d
    | none => .error s!"missing required Nat field '{key}'"
  | .ok (.num n) =>
    if n.exponent == 0 && n.mantissa >= 0 && n.mantissa <= maxSafeJsInt then
      .ok n.mantissa.toNat
    else
      .error s!"expected safe non-negative integer for '{key}', got {n}"
  | .ok (.str s) =>
    if isCanonicalNatDecimal s then
      match s.toNat? with
      | some v => .ok v
      | none => .error s!"failed to parse canonical Nat decimal for '{key}': {s}"
    else
      .error s!"expected canonical Nat decimal string for '{key}', got {s}"
  | .ok other => .error s!"expected Nat or canonical decimal string for '{key}', got {other}"

def parseIntField (obj : Json) (key : String) : Except String Int :=
  match obj.getObjVal? key with
  | .ok (.num n) =>
    if n.exponent == 0 && n.mantissa >= -maxSafeJsInt && n.mantissa <= maxSafeJsInt then
      .ok n.mantissa
    else
      .error s!"expected safe integer for '{key}', got {n}"
  | .ok (.str s) =>
    if isCanonicalIntDecimal s then
      match s.toInt? with
      | some v => .ok v
      | none => .error s!"failed to parse canonical Int decimal for '{key}': {s}"
    else
      .error s!"expected canonical Int decimal string for '{key}', got {s}"
  | .ok other => .error s!"expected Int or canonical decimal string for '{key}', got {other}"
  | .error err => .error err

partial def parseFormat (j : Json) : Except String Std.Format := do
  let kind ← j.getObjValAs? String "kind"
  match kind with
  | "nil" => .ok .nil
  | "line" => .ok .line
  | "align" =>
    let force ← match j.getObjVal? "force" with
      | .ok (.bool b) => .ok b
      | .ok .null | .error _ => .ok false
      | .ok other => .error s!"expected bool for align.force, got {other}"
    .ok (.align force)
  | "text" =>
    let text ← j.getObjValAs? String "text"
    .ok (.text text)
  | "nest" =>
    let indent ← parseIntField j "indent"
    let bodyJson ← j.getObjVal? "body"
    let body ← parseFormat bodyJson
    .ok (.nest indent body)
  | "append" =>
    let leftJson ← j.getObjVal? "left"
    let rightJson ← j.getObjVal? "right"
    let left ← parseFormat leftJson
    let right ← parseFormat rightJson
    .ok (.append left right)
  | "group" =>
    let bodyJson ← j.getObjVal? "body"
    let body ← parseFormat bodyJson
    let behavior ← parseBehavior (j.getObjVal? "behavior" |>.toOption)
    .ok (.group body behavior)
  | "tag" =>
    let tag ← parseNatField j "tag"
    let bodyJson ← j.getObjVal? "body"
    let body ← parseFormat bodyJson
    .ok (.tag tag body)
  | other => .error s!"unsupported Std.Format node kind: {other}"

def parseRequestJson (req : Json) : Except String DecodedRequest := do
  let fmtJson ← req.getObjVal? "format"
  let format ← parseFormat fmtJson
  let width ← parseNatField req "width"
  let indent ← parseNatField req "indent" (some 0)
  let column ← parseNatField req "column" (some 0)
  .ok { format, width, indent, column }

def eventToJson (ev : PrettyEvent) : Json :=
  Json.mkObj [
    ("kind", Json.num ev.kind),
    ("text", Json.str ev.text),
    ("value", Json.str (toString ev.value))
  ]

def traceToJson (t : PrettyTrace) : Json :=
  Json.mkObj [
    ("text", Json.str t.text),
    ("events", Json.arr (t.eventsRev.reverse.toArray.map eventToJson))
  ]

end VirSlicePrettyM
