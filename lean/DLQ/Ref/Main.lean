import Lean.Data.Json
import DLQ.Ref.Exec

/-
# `dlqref`: the reference evaluator as a program

    dlqref program.json

reads a program and prints its model(s) as JSON:

    {"mode": "strat" | "stable",
     "facts": [{"p": "e", "a": ["a", "b"]}, …],
     "rules": [{"h": {"p": "q", "a": ["X"]},
                "b": [{"pos": {"p": "e", "a": ["X", "Y"]}}, {"neg": {"p": "r", "a": ["Y"]}}]}, …],
     "levels": {"q": 1, …}}

An argument that starts with an upper-case letter is a variable. Before it
evaluates, it checks what the proofs assume: safe rules and ground facts, and
for `strat` that the levels stratify the program. Its answer is then, by
`Ref.stratExec_spec` and `Ref.stableExec_spec`, the model the definitions give.
-/

open Lean

namespace DLQ.Ref

def term (s : String) : Term :=
  if s.front.isUpper || s.front == '_' then .var s else .const s

def atomOf (j : Json) : Except String Atom := do
  let p ← j.getObjValAs? String "p"
  let a ← j.getObjValAs? (Array String) "a"
  return ⟨p, a.toList.map term⟩

def litOf (j : Json) : Except String Literal :=
  match j.getObjVal? "pos", j.getObjVal? "neg" with
  | .ok a, _ => return .pos (← atomOf a)
  | _, .ok a => return .neg (← atomOf a)
  | _, _ => throw "a literal is {\"pos\": atom} or {\"neg\": atom}"

def ruleOf (j : Json) : Except String Rule := do
  let h ← atomOf (← j.getObjVal? "h")
  let b ← (← j.getObjValAs? (Array Json) "b").toList.mapM litOf
  return ⟨h, b⟩

def gatomJson (g : GAtom) : Json := Json.arr #[Json.str g.pred, Json.arr (g.args.map Json.str).toArray]

def modelJson (W : List GAtom) : Json := Json.arr (W.eraseDups.map gatomJson).toArray

/-- The levels stratify the rules. -/
def stratified (S : Program) (lv : Pred → ℕ) : Bool :=
  S.rules.all fun r => r.body.all fun
    | .pos a => decide (lv a.pred ≤ lv r.head.pred)
    | .neg a => decide (lv a.pred < lv r.head.pred)

def run (input : String) : Except String Json := do
  let j ← Json.parse input
  let mode ← j.getObjValAs? String "mode"
  let facts ← (← j.getObjValAs? (Array Json) "facts").toList.mapM atomOf
  let rules ← (← j.getObjValAs? (Array Json) "rules").toList.mapM ruleOf
  let S : Program := ⟨facts, rules⟩
  unless decide (Checked S) do throw "the program is not safe or has a fact with a variable"
  match mode with
  | "strat" =>
    let levels : List (String × Nat) := match j.getObjVal? "levels" with
      | .ok (.obj kvs) => kvs.toList.filterMap fun (k, v) => (v.getNat?.toOption).map (k, ·)
      | _ => []
    let lv : Pred → ℕ := fun p => (levels.lookup p).getD 0
    unless stratified S lv do throw "the levels do not stratify the program"
    let top := (rules.map fun r => lv r.head.pred).foldr max 0
    match stratExec S lv top with
    | some W => return Json.mkObj [("ok", true), ("model", modelJson W)]
    | none => throw "out of fuel"
  | "stable" =>
    match stableExec S with
    | some Ls => return Json.mkObj [("ok", true), ("models", Json.arr (Ls.map modelJson).toArray)]
    | none => throw "out of fuel"
  | m => throw s!"unknown mode {m}"

end DLQ.Ref

def main (args : List String) : IO UInt32 := do
  let [path] := args | IO.eprintln "usage: dlqref program.json"; return 2
  let input ← IO.FS.readFile path
  match DLQ.Ref.run input with
  | .ok j => IO.println j.compress; return 0
  | .error e => IO.println (Lean.Json.mkObj [("ok", false), ("error", e)]).compress; return 1
