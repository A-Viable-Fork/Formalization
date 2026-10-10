/-
The reserved-name guard of `add_inductive`, and the #14616 fix.

Source (src/kernel/inductive.cpp at 470d5ce, blob hash matching trusted-base/kernel-inventory.json;
receipt K063 and pending receipts K168 to K172 and, for the pre-fix code, K178, in
reports/fixsites/receipts-pending.json).
`elim_nested_inductive_fn` compiles a nested occurrence `I Ds` to an auxiliary type named
`mk_unique_name(_nested + J)` (line 1105), which exists only in the temporary environment used to
check the translated declaration. `mk_unique_name` checks freshness against the environment only,
so before the fix a declaration could itself name `_nested.List_1` and be given, once the nested
types were restored, a type it does not have (ledger BUG-14616; receipts K026, K063).

The fix (#14616; present at the v4.33.0 tag and in 4.33.1, the release the ledger names; absent
at v4.32.0) is
`check_no_nested_aux` (lines 1222-1233), run on every inductive type's type and every constructor
type before anything else in `environment::add_inductive` (lines 1236-1247):

    if (find(e, [](expr const & e, unsigned) {
            return (is_constant(e) && is_prefix_of(*g_nested, const_name(e))) ||
                   (is_proj(e) && is_prefix_of(*g_nested, proj_sname(e)));
        }))
        throw kernel_exception(...)

What is proved here, against a declarative specification (`Mentions`: some subterm is a constant,
or a projection, whose name is `_nested` or under it):

* `checkNoNestedAux_iff`: the guard accepts a term iff it mentions no reserved name;
* `guardDecl_iff`: `add_inductive` passes the guard iff no type and no constructor type of the
  declaration mentions a reserved name;
* `guardDecl_restore_hyp`: an accepted constructor type meets the hypothesis that
  Formalization/Kernel/InductiveNested.lean's round trip (`restore_eliminateCtor`, formerly floor
  IND-NESTED-1) takes from this check.

Non-degeneracy. `preFix_accepts` shows the v4.32.0 behaviour (no guard) accepting the #14616 shape,
a constructor field of type `_nested.List_1 α`, which mentions a reserved name. `constOnly_misses`
shows the projection clause is needed: a guard on constants alone accepts `x.1` at structure
`_nested.List_1`.

Scope. The guard reads names in terms. It does not read the names being declared: a type or
constructor whose own name is under `_nested` is not rejected here (tests/NestedGuardDiff.lean
probes what the compiled kernel does with one). Names are modelled root first as lists of string
components (Formalization/Kernel/Expr.lean), so `is_prefix_of` is list prefix; the reserved prefix
`_nested` is one string component, so a numeric component can never match it. `find` is mirrored
by `anyName` without its cache, which does not change the result.

Crux record (CONTRACT.md). Hard step: none of depth; the content is that the guard's traversal
reaches every subterm, including projection structure names. Disposition: proved, by induction on
the term against an independent subterm relation.
-/
import Formalization.Kernel.Expr

namespace Formalization.Kernel.NestedGuard

open Formalization.Kernel.Expr
open Formalization.Kernel.Expr.Expr

/-- `*g_nested`, the name `_nested` (inductive.cpp:1384). -/
def nestedPrefix : Name := ["_nested"]

/-- `is_prefix_of(*g_nested, n)`. -/
def reserved (n : Name) : Bool := nestedPrefix.isPrefixOf n

/-- `check_no_nested_aux(env, n, e)` succeeds (does not throw). -/
def checkNoNestedAux (e : Expr) : Bool :=
  !anyName reserved e

/-- An inductive type of a declaration: its type and its constructors' types. -/
structure IndType where
  name : Name
  type : Expr
  ctors : List (Name × Expr)

/-- The guard loop at the head of `environment::add_inductive` (lines 1236-1247), as far as
`check_no_nested_aux` is concerned. -/
def guardDecl (ts : List IndType) : Bool :=
  ts.all fun t => checkNoNestedAux t.type && t.ctors.all fun c => checkNoNestedAux c.2

/-! ## Specification -/

/-- `Subterm a e`: `a` is `e` or a subterm of it. -/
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

/-- The name a node carries: a constant's name, or a projection's structure name. -/
inductive HeadName : Expr → Name → Prop
  | const (n : Name) (ls : List Formalization.Kernel.Level.Level) : HeadName (.const n ls) n
  | proj (s : Name) (i : Nat) (e : Expr) : HeadName (.proj s i e) s

/-- `e` mentions the name `n`. -/
def Mentions (e : Expr) (n : Name) : Prop := ∃ a, Subterm a e ∧ HeadName a n

/-- The reserved names: `_nested` and every name under it. -/
def Reserved (n : Name) : Prop := ∃ rest, n = "_nested" :: rest

theorem reserved_iff (n : Name) : reserved n = true ↔ Reserved n := by
  unfold reserved nestedPrefix Reserved
  cases n with
  | nil => simp [List.isPrefixOf]
  | cons c rest =>
      simp only [List.isPrefixOf, Bool.and_true, beq_iff_eq,
        List.cons.injEq]
      exact ⟨fun h => ⟨rest, h.symm, rfl⟩, fun ⟨_, h, _⟩ => h.symm⟩

/-- `anyName p e` holds iff some subterm of `e` carries a name satisfying `p`. -/
theorem anyName_iff (p : Name → Bool) :
    ∀ e : Expr, anyName p e = true ↔ ∃ a n, Subterm a e ∧ HeadName a n ∧ p n = true
  | .bvar _ | .fvar _ | .sort _ | .lit _ => by
      simp only [anyName, Bool.false_eq_true, false_iff]
      rintro ⟨a, n, hs, hh, _⟩
      cases hs; cases hh
  | .const c ls => by
      simp only [anyName]
      constructor
      · intro h; exact ⟨_, c, .refl _, .const c ls, h⟩
      · rintro ⟨a, n, hs, hh, hp⟩
        cases hs; cases hh; exact hp
  | .app f x => by
      simp only [anyName, Bool.or_eq_true, anyName_iff p f, anyName_iff p x]
      constructor
      · rintro (⟨a, n, hs, hh, hp⟩ | ⟨a, n, hs, hh, hp⟩)
        · exact ⟨a, n, .appF hs, hh, hp⟩
        · exact ⟨a, n, .appA hs, hh, hp⟩
      · rintro ⟨a, n, hs, hh, hp⟩
        cases hs with
        | refl => cases hh
        | appF hs => exact Or.inl ⟨a, n, hs, hh, hp⟩
        | appA hs => exact Or.inr ⟨a, n, hs, hh, hp⟩
  | .lam t b => by
      simp only [anyName, Bool.or_eq_true, anyName_iff p t, anyName_iff p b]
      constructor
      · rintro (⟨a, n, hs, hh, hp⟩ | ⟨a, n, hs, hh, hp⟩)
        · exact ⟨a, n, .lamT hs, hh, hp⟩
        · exact ⟨a, n, .lamB hs, hh, hp⟩
      · rintro ⟨a, n, hs, hh, hp⟩
        cases hs with
        | refl => cases hh
        | lamT hs => exact Or.inl ⟨a, n, hs, hh, hp⟩
        | lamB hs => exact Or.inr ⟨a, n, hs, hh, hp⟩
  | .pi t b => by
      simp only [anyName, Bool.or_eq_true, anyName_iff p t, anyName_iff p b]
      constructor
      · rintro (⟨a, n, hs, hh, hp⟩ | ⟨a, n, hs, hh, hp⟩)
        · exact ⟨a, n, .piT hs, hh, hp⟩
        · exact ⟨a, n, .piB hs, hh, hp⟩
      · rintro ⟨a, n, hs, hh, hp⟩
        cases hs with
        | refl => cases hh
        | piT hs => exact Or.inl ⟨a, n, hs, hh, hp⟩
        | piB hs => exact Or.inr ⟨a, n, hs, hh, hp⟩
  | .letE t v b => by
      simp only [anyName, Bool.or_eq_true, anyName_iff p t, anyName_iff p v, anyName_iff p b]
      constructor
      · rintro ((⟨a, n, hs, hh, hp⟩ | ⟨a, n, hs, hh, hp⟩) | ⟨a, n, hs, hh, hp⟩)
        · exact ⟨a, n, .letT hs, hh, hp⟩
        · exact ⟨a, n, .letV hs, hh, hp⟩
        · exact ⟨a, n, .letB hs, hh, hp⟩
      · rintro ⟨a, n, hs, hh, hp⟩
        cases hs with
        | refl => cases hh
        | letT hs => exact Or.inl (Or.inl ⟨a, n, hs, hh, hp⟩)
        | letV hs => exact Or.inl (Or.inr ⟨a, n, hs, hh, hp⟩)
        | letB hs => exact Or.inr ⟨a, n, hs, hh, hp⟩
  | .mdata e => by
      simp only [anyName, anyName_iff p e]
      constructor
      · rintro ⟨a, n, hs, hh, hp⟩
        exact ⟨a, n, .mdata hs, hh, hp⟩
      · rintro ⟨a, n, hs, hh, hp⟩
        cases hs with
        | refl => cases hh
        | mdata hs => exact ⟨a, n, hs, hh, hp⟩
  | .proj s i e => by
      simp only [anyName, Bool.or_eq_true, anyName_iff p e]
      constructor
      · rintro (h | ⟨a, n, hs, hh, hp⟩)
        · exact ⟨_, s, .refl _, .proj s i e, h⟩
        · exact ⟨a, n, .proj hs, hh, hp⟩
      · rintro ⟨a, n, hs, hh, hp⟩
        cases hs with
        | refl => cases hh; exact Or.inl hp
        | proj hs => exact Or.inr ⟨a, n, hs, hh, hp⟩

/-- **The guard is exact.** `check_no_nested_aux` accepts a term iff the term mentions no
reserved name, as a constant or as a projection's structure. -/
theorem checkNoNestedAux_iff (e : Expr) :
    checkNoNestedAux e = true ↔ ∀ n, Mentions e n → ¬ Reserved n := by
  unfold checkNoNestedAux Mentions
  rw [Bool.not_eq_true', ← Bool.not_eq_true, anyName_iff]
  constructor
  · intro h n ⟨a, hs, hh⟩ hr
    exact h ⟨a, n, hs, hh, (reserved_iff n).mpr hr⟩
  · intro h ⟨a, n, hs, hh, hp⟩
    exact h n ⟨a, hs, hh⟩ ((reserved_iff n).mp hp)

/-- **No accepted declaration mentions a reserved name.** The guard in `add_inductive` passes iff
no inductive type's type and no constructor type mentions `_nested` or a name under it. -/
theorem guardDecl_iff (ts : List IndType) :
    guardDecl ts = true ↔
      ∀ t ∈ ts, (∀ n, Mentions t.type n → ¬ Reserved n) ∧
        ∀ c ∈ t.ctors, ∀ n, Mentions c.2 n → ¬ Reserved n := by
  unfold guardDecl
  simp only [List.all_eq_true, Bool.and_eq_true, checkNoNestedAux_iff]

/-- The hypothesis `hres` of `restore_eliminateCtor` (Formalization/Kernel/InductiveNested.lean) holds
for every constructor type of an accepted declaration. -/
theorem guardDecl_restore_hyp {ts : List IndType} (hg : guardDecl ts = true) {t : IndType}
    (ht : t ∈ ts) {c : Name × Expr} (hc : c ∈ t.ctors) :
    anyName (fun n => nestedPrefix.isPrefixOf n) c.2 = false := by
  unfold guardDecl at hg
  simp only [List.all_eq_true, Bool.and_eq_true] at hg
  have := (hg t ht).2 c hc
  unfold checkNoNestedAux at this
  show anyName reserved c.2 = false
  simpa using this

/-! ## Non-degeneracy -/

/-- The guard at v4.32.0: there was none. -/
def guardDeclPre (_ : List IndType) : Bool := true

/-- `checkNoNestedAux` without its projection clause. -/
def checkConstOnly (e : Expr) : Bool := !anyConst reserved e

/-- The #14616 shape: `Tree (α : Type) | node : _nested.List_1 α → Tree α`, the constructor field
naming the auxiliary type of `List (Tree α)` (as in Formalization/Kernel/InductiveNested.lean). -/
def exTree : List IndType :=
  [{ name := ["Tree"], type := .pi (.sort (.succ .zero)) (.sort (.succ .zero)),
     ctors := [(["Tree", "node"],
       .pi (.sort (.succ .zero))
         (.pi (.app (.const ["_nested", "List_1"] []) (.bvar 0))
           (.app (.const ["Tree"] []) (.bvar 1))))] }]

/-- Pre-fix, the #14616 shape is accepted, although its constructor type mentions a reserved
name; the fixed guard rejects it. -/
theorem preFix_accepts :
    guardDeclPre exTree = true ∧ guardDecl exTree = false ∧
      ∃ t ∈ exTree, ∃ c ∈ t.ctors, Mentions c.2 ["_nested", "List_1"] ∧
        Reserved ["_nested", "List_1"] := by
  refine ⟨rfl, by decide, _, List.mem_cons_self, _, List.mem_cons_self, ?_, ⟨["List_1"], rfl⟩⟩
  exact ⟨_, .piB (.piT (.appF (.refl _))), .const _ _⟩

/-- A guard on constants alone accepts a projection at structure `_nested.List_1`; the fixed
guard rejects it. -/
theorem constOnly_misses :
    checkConstOnly (.pi (.const ["Foo"] []) (.proj ["_nested", "List_1"] 0 (.bvar 0))) = true ∧
      checkNoNestedAux (.pi (.const ["Foo"] []) (.proj ["_nested", "List_1"] 0 (.bvar 0))) = false := by
  decide

end Formalization.Kernel.NestedGuard
