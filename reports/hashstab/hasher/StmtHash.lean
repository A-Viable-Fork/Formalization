/- Role: statement hashes for every constant of an environment, for the hash-stability test.
   Contract: `stmthash OUT` imports Mathlib (LEAN_PATH must reach its oleans) and writes OUT, one line per
   constant: name, kind, module, deep hash, shallow hash, and the names it uses directly. The deep hash
   replaces each constant by its own deep hash, hashes a theorem by its statement alone, and ignores binder
   names, binder info and metadata; the shallow hash keeps constants by name. Both use only UInt64 arithmetic
   written here, so two toolchains compute the same function. -/
import Lean
open Lean

def mix (a b : UInt64) : UInt64 :=
  let k1 : UInt64 := 0x9E3779B97F4A7C15
  let k2 : UInt64 := 0xBF58476D1CE4E5B9
  let k3 : UInt64 := 0x94D049BB133111EB
  let s1 : UInt64 := 31
  let s2 : UInt64 := 29
  let x : UInt64 := (a ^^^ (b * k1)) * k2
  let y : UInt64 := x ^^^ (x >>> s1)
  (y * k3) ^^^ (y >>> s2)

def hStr (s : String) : UInt64 := s.foldl (fun h c => mix h c.toNat.toUInt64) 0x51ED

partial def hNat (n : Nat) : UInt64 :=
  if n < 2^63 then mix 7 n.toUInt64 else mix (hNat (n / 2^63)) (n % 2^63).toUInt64

def hName (n : Name) : UInt64 := hStr n.toString

def hList (t : UInt64) (xs : List UInt64) : UInt64 := xs.foldl mix (mix t xs.length.toUInt64)

partial def hLvl (ps : List Name) : Level → UInt64
  | .zero => 20
  | .succ l => mix 21 (hLvl ps l)
  | .max a b => mix (mix 22 (hLvl ps a)) (hLvl ps b)
  | .imax a b => mix (mix 23 (hLvl ps a)) (hLvl ps b)
  | .param n => mix 24 (match ps.idxOf? n with | some i => i.toUInt64 | none => hName n)
  | .mvar _ => 99

structure St where
  deep : Std.HashMap Name UInt64 := {}
  busy : Std.HashSet Name := {}

abbrev M := ReaderT Environment (StateT St IO)

mutual
partial def hExpr (shallow : Bool) (ps : List Name) (e : Expr) : M UInt64 := do
  match e with
  | .bvar i => return mix 1 i.toUInt64
  | .fvar _ | .mvar _ => return 98
  | .sort l => return mix 3 (hLvl ps l)
  | .const n ls =>
    let c ← if shallow then pure (hName n) else hConst n
    return hList (mix 4 c) (ls.map (hLvl ps))
  | .app f a => return mix (mix 5 (← hExpr shallow ps f)) (← hExpr shallow ps a)
  | .lam _ t b _ => return mix (mix 6 (← hExpr shallow ps t)) (← hExpr shallow ps b)
  | .forallE _ t b _ => return mix (mix 7 (← hExpr shallow ps t)) (← hExpr shallow ps b)
  | .letE _ t v b _ => return mix (mix (mix 8 (← hExpr shallow ps t)) (← hExpr shallow ps v)) (← hExpr shallow ps b)
  | .lit (.natVal n) => return mix 9 (hNat n)
  | .lit (.strVal s) => return mix 10 (hStr s)
  | .mdata _ x => hExpr shallow ps x
  | .proj s i x =>
    let c ← if shallow then pure (hName s) else hConst s
    return mix (mix (mix 11 c) i.toUInt64) (← hExpr shallow ps x)

partial def hInfo (shallow : Bool) (ci : ConstantInfo) : M UInt64 := do
  let ps := ci.levelParams
  let n := ps.length.toUInt64
  let ty ← hExpr shallow ps ci.type
  match ci with
  | .thmInfo _ => return mix (mix 30 n) ty
  | .defnInfo v => return mix (mix (mix 31 n) ty) (← hExpr shallow ps v.value)
  | .opaqueInfo v => return mix (mix (mix 32 n) ty) (← hExpr shallow ps v.value)
  | .axiomInfo _ => return mix (mix 33 n) ty
  | .quotInfo _ => return mix 34 (hName ci.name)
  | .inductInfo v =>
    let env ← read
    let mut h := mix (mix (mix (mix 35 n) ty) v.numParams.toUInt64) v.numIndices.toUInt64
    for c in v.ctors do
      if let some cc := env.find? c then h := mix h (← hExpr shallow ps cc.type)
    return h
  | .ctorInfo v =>
    let i ← if shallow then pure (hName v.induct) else hConst v.induct
    return mix (mix 36 i) v.cidx.toUInt64
  | .recInfo v =>
    let i ← if shallow then pure (hName v.getMajorInduct) else hConst v.getMajorInduct
    return mix (mix 37 i) (hStr (v.name.componentsRev.headD .anonymous).toString)

partial def hConst (n : Name) : M UInt64 := do
  if let some h := (← get).deep[n]? then return h
  if (← get).busy.contains n then return 97
  let some ci := (← read).find? n | return mix 96 (hName n)
  modify fun s => { s with busy := s.busy.insert n }
  let h ← hInfo false ci
  modify fun s => { s with deep := s.deep.insert n h, busy := s.busy.erase n }
  return h
end

def kind : ConstantInfo → String
  | .thmInfo _ => "thm" | .defnInfo _ => "def" | .opaqueInfo _ => "opaque" | .axiomInfo _ => "axiom"
  | .quotInfo _ => "quot" | .inductInfo _ => "induct" | .ctorInfo _ => "ctor" | .recInfo _ => "rec"

def uses (ci : ConstantInfo) : Array Name :=
  let vs := match ci with
    | .defnInfo v => v.value.getUsedConstants | .opaqueInfo v => v.value.getUsedConstants
    | .inductInfo v => v.ctors.toArray | _ => #[]
  (ci.type.getUsedConstants ++ vs).toList.eraseDups.toArray

def hex (x : UInt64) : String := String.mk ((Nat.toDigits 16 x.toNat).leftpad 16 '0')

def main (args : List String) : IO Unit := do
  initSearchPath (← findSysroot)
  let env ← importModules #[{ module := `Mathlib }] {} (trustLevel := 1024)
  let out ← IO.FS.Handle.mk args[0]! .write
  let mut st : St := {}
  let mut n := 0
  for (name, ci) in env.constants.toList do
    let mod := match env.getModuleIdxFor? name with
      | some i => (env.header.moduleNames[i.toNat]?.getD .anonymous).toString | none => ""
    let (d, st') ← ((hConst name).run env).run st
    let (s, st'') ← ((hInfo true ci).run env).run st'
    st := st''
    out.putStrLn s!"{name}\t{kind ci}\t{mod}\t{hex d}\t{hex s}\t{" ".intercalate ((uses ci).toList.map toString)}"
    n := n + 1
  IO.eprintln s!"stmthash: {n} constants"
