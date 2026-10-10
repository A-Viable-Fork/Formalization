/-
Teaching library, foundations rung 5: logic and proof, the first slice. Each theorem is the fact a Tutor
practice topic rests on (A-Viable-Fork/Tutor, courses/math-foundations/tutorials.json, by topic id).
Propositional facts appear twice: over `Prop`, where a proof is a construction (a function, a pair), and
over `Bool`, where `decide` checks every row of the truth table, the way Tutor's generators compute their
answers. Core Lean only.

The axiom ledger shows here first. Most theorems below use no axiom at all: they are constructive. One,
`of_contrapositive`, needs `Classical.byContradiction`, and `#print axioms` lists what it costs
(`Classical.choice`, `propext`, `Quot.sound`). The contrapositive is free in one direction and bought in
the other: that is the choices track's axiom-ledger lesson, in the calculus.

Crux record (CONTRACT.md), one per theorem below.
-/
namespace Teaching.Foundations

/-! ## logic-connectives: not, and, or (inclusive and exclusive) -/

/-- Inclusive "or": true when both parts are true.
Crux: reading "or" as exclusive. Disposition: proved by computation over `Bool`. -/
theorem or_inclusive : (true || true) = true := rfl

/-- Exclusive "or" is false when both parts are true. -/
theorem xor_exclusive : xor true true = false := rfl

/-- "And" is true only on the row where both parts are, checked over the whole table. -/
theorem and_only_both : ∀ a b : Bool, (a && b) = true ↔ a = true ∧ b = true := by decide

/-- The tutorial's example: P true, Q true, so P ⊕ Q is false (and P ∨ Q would be true). -/
example : xor true true = false ∧ (true || true) = true := ⟨xor_exclusive, or_inclusive⟩

/-! ## logic-conditional: if, then -/

/-- A conditional with a false "if" part is true, whatever the "then" part: vacuous truth.
Crux: why a promise about nothing is kept. Disposition: proved; with no proof of `p` to give, the
function has nothing to do (`absurd`). No axiom. -/
theorem imp_of_not (p q : Prop) (hp : ¬p) : p → q := fun h => absurd h hp

/-- Over `Bool` (A → B as ¬A ∨ B): false in exactly one row, A true and B false. -/
theorem imp_false_row : ∀ a b : Bool, (!a || b) = false ↔ a = true ∧ b = false := by decide

/-- The tutorial's example: P false, Q false, and P → Q is true. -/
example : (!false || false) = true := rfl

/-! ## logic-follows: does the claim follow from the premises -/

/-- Modus ponens: from "if A then B" and A, B follows. Crux: none; this is what "if" means.
Disposition: proved, by applying the function `h` to the proof `ha`. -/
theorem modus_ponens {a b : Prop} (h : a → b) (ha : a) : b := h ha

/-- Modus tollens: from "if A then B" and not B, not A follows. Crux: running the arrow backward
through a negation. Disposition: proved; a proof of A would give B, contradicting ¬B. No axiom. -/
theorem modus_tollens {a b : Prop} (h : a → b) (hnb : ¬b) : ¬a := fun ha => hnb (h ha)

/-- Disjunctive syllogism: from "A or B" and not A, B follows. -/
theorem disjunctive_syllogism {a b : Prop} (h : a ∨ b) (hna : ¬a) : b :=
  h.elim (fun ha => absurd ha hna) id

/-- Affirming the consequent is not valid: there are A and B with A → B and B true but A false.
Crux: a counterexample row. Disposition: proved by giving it (A false, B true). -/
theorem affirming_consequent_invalid : ¬ (∀ a b : Prop, (a → b) → b → a) :=
  fun h => h False True (fun _ => trivial) trivial

/-- The tutorial's example: premises P → Q and Q, claim P. Some rows where both premises hold have P
true and some have P false, so the answer is "can't know". -/
example : (∃ p q : Bool, (!p || q) = true ∧ q = true ∧ p = true) ∧
    (∃ p q : Bool, (!p || q) = true ∧ q = true ∧ p = false) :=
  ⟨⟨true, true, rfl, rfl, rfl⟩, ⟨false, true, rfl, rfl, rfl⟩⟩

/-! ## logic-contrapositive: the contrapositive and the converse -/

/-- From "if A then B", "if not B then not A". Crux: none beyond modus tollens. Disposition:
proved, constructively. -/
theorem contrapositive {a b : Prop} (h : a → b) : ¬b → ¬a := fun hnb ha => hnb (h ha)

/-- Back from the contrapositive to the original. Crux: getting B out of "not not B".
Disposition: proved, but only by `Classical.byContradiction`: this direction costs the classical
axioms, and `#print axioms` shows them. -/
theorem of_contrapositive {a b : Prop} (h : ¬b → ¬a) : a → b :=
  fun ha => Classical.byContradiction (fun hnb => h hnb ha)

/-- The converse does not follow: "if A then B" does not give "if B then A". -/
theorem converse_invalid : ¬ (∀ a b : Prop, (a → b) → (b → a)) :=
  fun h => h False True (fun _ => trivial) trivial

/-- Over `Bool`, every row: the contrapositive agrees with the original. -/
theorem contrapositive_table : ∀ a b : Bool, (!a || b) = (!(!b) || !a) := by decide

/-- The tutorial's example: P → Q gives ¬Q → ¬P. -/
example (p q : Prop) (h : p → q) : ¬q → ¬p := contrapositive h

/-! ## logic-translate: only if, unless, if and only if -/

/-- "A unless B" read as "if not B then A" is "A or B", row by row.
Crux: the everyday reading adds "and not A when B". Disposition: proved by computation. -/
theorem unless_is_or : ∀ a b : Bool, (!(!b) || a) = (a || b) := by decide

/-- The everyday reading, "A if and only if not B", is a different statement: it fails when A and B
are both true, a row logic's "unless" allows. -/
theorem unless_not_iff_not : (!(!true) || true) = true ∧ (true == !true) = false := ⟨rfl, rfl⟩

/-- "A only if B": with it and A, B follows. -/
theorem only_if_gives {a b : Prop} (h : a → b) (ha : a) : b := h ha

/-- The tutorial's example: "P only if Q" is P → Q; given P, Q. -/
example (p q : Prop) (h : p → q) (hp : p) : q := only_if_gives h hp

end Teaching.Foundations
