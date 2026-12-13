/-
Role: proves that the output encoding `gameBits` of openai/math's Model.lean is injective for each
alphabet, so the instance a machine writes is the instance the contract talks about.
Contract: `gameBits_injective` is proved with the standard axioms only (UGBlueprint/Axioms.lean).
-/
import OAI.Computability.UniqueGames.Model

namespace Formalization.Audit.UniqueGames

open OAI.UniqueGamesTheorem.Foundations
open OAI.UniqueGamesTheorem.Foundations.Complexity

theorem unary_cancel : ∀ (a b : Nat) (x y : List Bool),
    encodeWord a ++ x = encodeWord b ++ y → a = b ∧ x = y
  | 0, 0, x, y, h => by simpa [encodeWord] using h
  | 0, b + 1, x, y, h => by simp [encodeWord, List.replicate_succ] at h
  | a + 1, 0, x, y, h => by simp [encodeWord, List.replicate_succ] at h
  | a + 1, b + 1, x, y, h => by
      have := unary_cancel a b x y (by simpa [encodeWord, List.replicate_succ] using h)
      exact ⟨congrArg (· + 1) this.1, this.2⟩

theorem encodeWords_append : ∀ (ns ms : List Nat),
    encodeWords (ns ++ ms) = encodeWords ns ++ encodeWords ms
  | [], _ => rfl
  | n :: ns, ms => by simp [encodeWords, encodeWords_append ns ms]

theorem encodeWords_injective : Function.Injective encodeWords := by
  intro ns ms h
  induction ns generalizing ms with
  | nil =>
      cases ms with
      | nil => rfl
      | cons m ms => simp [encodeWords, encodeWord] at h
  | cons n ns ih =>
      cases ms with
      | nil => simp [encodeWords, encodeWord] at h
      | cons m ms =>
          obtain ⟨rfl, h2⟩ := unary_cancel n m _ _ h
          rw [ih h2]


open Target in
theorem table_ext {q : Nat} {t u : PermutationTable q} (h : t.images = u.images) : t = u := by
  have key : ∀ j : Fin q, t.inverseImages[j] = u.inverseImages[j] := by
    intro j
    have h1 := t.leftInverse (u.inverseImages[j])
    rw [h] at h1
    simp only [u.rightInverse j] at h1
    exact h1
  have hinv : t.inverseImages = u.inverseImages := by
    apply Vector.ext
    intro i hi
    simpa using key ⟨i, hi⟩
  cases t; cases u
  simp only at h hinv
  subst h hinv
  rfl

open Target in
theorem constraintWords_length {n q : Nat} (c : Constraint n q) :
    (constraintWords c).length = q + 2 := by
  simp [constraintWords, tableWords]

open Target in
theorem constraintWords_injective {n q : Nat} :
    Function.Injective (constraintWords : Constraint n q → List Nat) := by
  intro c d h
  obtain ⟨cs, ct, cp⟩ := c
  obtain ⟨ds, dt, dp⟩ := d
  simp only [constraintWords, tableWords, List.cons_append, List.nil_append, List.cons.injEq] at h
  obtain ⟨h1, h2, h3⟩ := h
  have hv : cp.images.toList = dp.images.toList :=
    List.map_injective_iff.mpr Fin.val_injective h3
  have hi : cp.images = dp.images := Vector.toList_inj.mp hv
  rw [Fin.ext h1, Fin.ext h2, table_ext hi]

open Target in
theorem flatMap_constraintWords_injective {n q : Nat} :
    Function.Injective (fun cs : List (Constraint n q) => cs.flatMap constraintWords) := by
  intro cs ds h
  induction cs generalizing ds with
  | nil =>
      cases ds with
      | nil => rfl
      | cons d ds =>
          have := congrArg List.length h
          simp [List.length_flatMap, constraintWords_length] at this
          omega
  | cons c cs ih =>
      cases ds with
      | nil =>
          have := congrArg List.length h
          simp [List.length_flatMap, constraintWords_length] at this
      | cons d ds =>
          simp only [List.flatMap_cons] at h
          obtain ⟨h1, h2⟩ := List.append_inj h
            (by rw [constraintWords_length, constraintWords_length])
          rw [constraintWords_injective h1, ih h2]

open Target in
/-- The output encoding is injective: the bits a machine writes determine the instance. -/
theorem gameBits_injective {q : Nat} : Function.Injective (gameBits : Instance q → List Bool) := by
  intro g h hb
  have hw := encodeWords_injective hb
  obtain ⟨gn, gcs, gne⟩ := g
  obtain ⟨hn, hcs, hne⟩ := h
  simp only [gameWords, List.cons_append, List.nil_append, List.cons.injEq] at hw
  obtain ⟨rfl, -, -, hw⟩ := hw
  have := flatMap_constraintWords_injective hw
  subst this
  rfl

end Formalization.Audit.UniqueGames
