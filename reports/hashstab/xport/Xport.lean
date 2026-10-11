/- Role: the transport test. `xport export NAMES OUT` (old Mathlib) writes each named constant's statement,
   value and constructor types as JSON; `xport check IN OUT` (new Mathlib) rebuilds each by constant name in the
   new environment and asks whether it is definitionally equal to the constant of the same name there. -/
import Lean
open Lean Meta

def lvlJ : Level → Json
  | .zero => "z" | .succ l => Json.arr #["s", lvlJ l] | .max a b => Json.arr #["m", lvlJ a, lvlJ b]
  | .imax a b => Json.arr #["i", lvlJ a, lvlJ b] | .param n => Json.arr #["p", toJson n] | .mvar _ => "?"

partial def exJ : Expr → Json
  | .bvar i => Json.arr #["b", i] | .sort l => Json.arr #["S", lvlJ l]
  | .const n ls => Json.arr #["c", toJson n, Json.arr (ls.toArray.map lvlJ)]
  | .app f a => Json.arr #["a", exJ f, exJ a]
  | .lam _ t b bi => Json.arr #["l", exJ t, exJ b, toString (repr bi)]
  | .forallE _ t b bi => Json.arr #["f", exJ t, exJ b, toString (repr bi)]
  | .letE _ t v b _ => Json.arr #["L", exJ t, exJ v, exJ b]
  | .lit (.natVal n) => Json.arr #["n", toString n] | .lit (.strVal s) => Json.arr #["t", s]
  | .mdata _ x => exJ x | .proj s i x => Json.arr #["j", toJson s, i, exJ x]
  | _ => "?"

def getS (j : Json) (i : Nat) : Except String Json := j.getArrVal? i

partial def lvlP (ren : Name → Level) (j : Json) : Except String Level := do
  if let .str "z" := j then return .zero
  match ← (← getS j 0).getStr? with
  | "s" => return .succ (← lvlP ren (← getS j 1))
  | "m" => return .max (← lvlP ren (← getS j 1)) (← lvlP ren (← getS j 2))
  | "i" => return .imax (← lvlP ren (← getS j 1)) (← lvlP ren (← getS j 2))
  | "p" => return ren (← fromJson? (← getS j 1))
  | _ => throw "level"

def bi (s : String) : BinderInfo :=
  if s.endsWith "implicit" && s.contains 's' && (s.splitOn "strict").length > 1 then .strictImplicit
  else if (s.splitOn "instImplicit").length > 1 then .instImplicit
  else if (s.splitOn "implicit").length > 1 then .implicit else .default

partial def exP (env : Environment) (ren : Name → Level) (j : Json) : Except String Expr := do
  match ← (← getS j 0).getStr? with
  | "b" => return .bvar (← (← getS j 1).getNat?)
  | "S" => return .sort (← lvlP ren (← getS j 1))
  | "c" =>
    let n : Name ← fromJson? (← getS j 1)
    unless env.contains n do throw s!"missing {n}"
    let ls ← (← (← getS j 2).getArr?).toList.mapM (lvlP ren)
    return .const n ls
  | "a" => return .app (← exP env ren (← getS j 1)) (← exP env ren (← getS j 2))
  | "l" => return .lam `x (← exP env ren (← getS j 1)) (← exP env ren (← getS j 2)) (bi (← (← getS j 3).getStr?))
  | "f" => return .forallE `x (← exP env ren (← getS j 1)) (← exP env ren (← getS j 2)) (bi (← (← getS j 3).getStr?))
  | "L" => return .letE `x (← exP env ren (← getS j 1)) (← exP env ren (← getS j 2)) (← exP env ren (← getS j 3)) false
  | "n" => return .lit (.natVal (← (← getS j 1).getStr?).toNat!)
  | "t" => return .lit (.strVal (← (← getS j 1).getStr?))
  | "j" => return .proj (← fromJson? (← getS j 1)) (← (← getS j 2).getNat?) (← exP env ren (← getS j 3))
  | s => throw s!"expr {s}"

def parts (env : Environment) (ci : ConstantInfo) : Array (String × Expr) := Id.run do
  let mut ps := #[("type", ci.type)]
  match ci with
  | .defnInfo v => ps := ps.push ("value", v.value)
  | .inductInfo v => for c in v.ctors do if let some cc := env.find? c then ps := ps.push (s!"ctor{ps.size}", cc.type)
  | _ => pure ()
  return ps

def load (args : List String) : IO Environment := do
  initSearchPath (← findSysroot)
  importModules #[{ module := `Mathlib }] {} (trustLevel := 1024)

def main (args : List String) : IO Unit := do
  let env ← load args
  match args with
  | ["export", names, out] =>
    let h ← IO.FS.Handle.mk out .write
    for line in (← IO.FS.lines names) do
      let n := line.toName
      let some ci := env.find? n | continue
      let ps := (parts env ci).map fun (k, e) => Json.arr #[k, exJ e]
      h.putStrLn (Json.mkObj [("name", toJson n), ("lparams", toJson ci.levelParams), ("parts", Json.arr ps)]).compress
  | ["check", inp, out] =>
    let h ← IO.FS.Handle.mk out .write
    for line in (← IO.FS.lines inp) do
      let .ok j := Json.parse line | continue
      let .ok (n : Name) := j.getObjValAs? Name "name" | continue
      let .ok (olps : List Name) := j.getObjValAs? (List Name) "lparams" | continue
      let res ← do
        let some ci := env.find? n | pure "gone"
        if ci.levelParams.length != olps.length then pure "universe-arity" else
        let ren : Name → Level := fun p => match olps.idxOf? p with
          | some i => .param ci.levelParams[i]! | none => .param p
        let .ok (ps : Array Json) := (j.getObjVal? "parts" >>= Json.getArr?) | pure "bad-json"
        let newParts := parts env ci
        if newParts.size != ps.size then pure "shape" else
        let mut verdict := "defeq"
        for i in [0:ps.size] do
          match (do exP env ren (← getS ps[i]! 1)) with
          | .error e => verdict := if (e.splitOn "missing").length > 1 then "missing-name" else "parse"; break
          | .ok old =>
            let ctx : Core.Context := { fileName := "", fileMap := default, maxHeartbeats := 20000000, initHeartbeats := (← IO.getNumHeartbeats) }
            let r ← (((isDefEq old newParts[i]!.2).run' {}).run' ctx { env }).toBaseIO
            match r with
            | .ok true => pure ()
            | .ok false => verdict := s!"not-defeq:{newParts[i]!.1}"; break
            | .error e => verdict := s!"error:{newParts[i]!.1}:{(← e.toMessageData.toString).take 160}"; break
        pure verdict
      h.putStrLn s!"{n}\t{res}"
  | _ => throw (IO.userError "usage: xport export NAMES OUT | xport check IN OUT")
