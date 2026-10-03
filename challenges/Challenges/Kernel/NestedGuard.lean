/-
Challenge for Formalization/Kernel/NestedGuard.lean (#14616, `check_no_nested_aux` in
inductive.cpp at 470d5ce; drafted for TB-K-INDUCTIVE).

Written by hand. The claims: the guard accepts a term iff no subterm is a constant or projection
whose name is `_nested` or under it (`checkNoNestedAux_iff`), so the guard loop of
`add_inductive` passes iff no type or constructor type mentions a reserved name
(`guardDecl_iff`), which supplies the hypothesis of the blueprint round trip
(`guardDecl_restore_hyp`). Non-degeneracy: the pre-fix behaviour accepts the #14616 shape
(`preFix_accepts`), and a guard without the projection clause misses a projection
(`constOnly_misses`). The specification (`Subterm`, `HeadName`, `Mentions`, `Reserved`) is
stated independently of the traversal it judges. No definition holes.
-/
import Challenges.Kernel.Expr

namespace Formalization.Kernel.NestedGuard

open Formalization.Kernel.Expr

open Formalization.Kernel.Expr.Expr

def nestedPrefix : Name := ["_nested"]

def reserved (n : Name) : Bool := nestedPrefix.isPrefixOf n

def checkNoNestedAux (e : Expr) : Bool :=
  !anyName reserved e

structure IndType where
  name : Name
  type : Expr
  ctors : List (Name × Expr)

def guardDecl (ts : List IndType) : Bool :=
  ts.all fun t => checkNoNestedAux t.type && t.ctors.all fun c => checkNoNestedAux c.2

inductive Subterm : Expr → Expr → Prop
  | refl (e : Expr) : Subterm e e
  | appF {a f x : Expr} : Subterm a f → Subterm a (.app f x)
  | appA {a f x : Expr} : Subterm a x → Subterm a (.app f x)
  | lamT {a t b : Expr} : Subterm a t → Subterm a (.lam t b)
  | lamB {a t b : Expr} : Subterm a b → Subterm a (.lam t b)
  | piT {a t b : Expr} : Subterm a t → Subterm a (.pi t b)
  | piB {a t b : Expr} : Subterm a b → Subterm a (.pi t b)
  | letT {a t v b : Expr} : Subterm a t → Subterm a (.letE t v b)
  | letV {a t v b : Expr} : Subterm a v → Subterm a (.letE t v b)
  | letB {a t v b : Expr} : Subterm a b → Subterm a (.letE t v b)
  | mdata {a e : Expr} : Subterm a e → Subterm a (.mdata e)
  | proj {a e : Expr} {s : Name} {i : Nat} : Subterm a e → Subterm a (.proj s i e)

inductive HeadName : Expr → Name → Prop
  | const (n : Name) (ls : List Formalization.Kernel.Level.Level) : HeadName (.const n ls) n
  | proj (s : Name) (i : Nat) (e : Expr) : HeadName (.proj s i e) s

def Mentions (e : Expr) (n : Name) : Prop := ∃ a, Subterm a e ∧ HeadName a n

def Reserved (n : Name) : Prop := ∃ rest, n = "_nested" :: rest

theorem checkNoNestedAux_iff (e : Expr) :
    checkNoNestedAux e = true ↔ ∀ n, Mentions e n → ¬ Reserved n := sorry

theorem guardDecl_iff (ts : List IndType) :
    guardDecl ts = true ↔
      ∀ t ∈ ts, (∀ n, Mentions t.type n → ¬ Reserved n) ∧
        ∀ c ∈ t.ctors, ∀ n, Mentions c.2 n → ¬ Reserved n := sorry

theorem guardDecl_restore_hyp {ts : List IndType} (hg : guardDecl ts = true) {t : IndType}
    (ht : t ∈ ts) {c : Name × Expr} (hc : c ∈ t.ctors) :
    anyName (fun n => nestedPrefix.isPrefixOf n) c.2 = false := sorry

def guardDeclPre (_ : List IndType) : Bool := true

def checkConstOnly (e : Expr) : Bool := !anyConst reserved e

def exTree : List IndType :=
  [{ name := ["Tree"], type := .pi (.sort (.succ .zero)) (.sort (.succ .zero)),
     ctors := [(["Tree", "node"],
       .pi (.sort (.succ .zero))
         (.pi (.app (.const ["_nested", "List_1"] []) (.bvar 0))
           (.app (.const ["Tree"] []) (.bvar 1))))] }]

theorem preFix_accepts :
    guardDeclPre exTree = true ∧ guardDecl exTree = false ∧
      ∃ t ∈ exTree, ∃ c ∈ t.ctors, Mentions c.2 ["_nested", "List_1"] ∧
        Reserved ["_nested", "List_1"] := sorry

theorem constOnly_misses :
    checkConstOnly (.pi (.const ["Foo"] []) (.proj ["_nested", "List_1"] 0 (.bvar 0))) = true ∧
      checkNoNestedAux (.pi (.const ["Foo"] []) (.proj ["_nested", "List_1"] 0 (.bvar 0))) = false := sorry

end Formalization.Kernel.NestedGuard

