import Mathlib.RingTheory.Idempotents
import Mathlib.RingTheory.Ideal.Quotient.Operations
import Mathlib.RingTheory.LocalRing.Basic
import Mathlib.Algebra.Module.Projective

/-!
# Chapter 7: Idempotent lifting

Lifting idempotents and finite orthogonal families of idempotents modulo a
nil ideal, from Section 27 of Chapter 7.
-/

namespace ModulesBook.Chapter7

section Idempotents

variable {R : Type*} [Ring R]

/-- Proposition 27.1: idempotents lift modulo a nil ideal. -/
theorem idempotents_lift_of_nil_ideal (I : Ideal R) [I.IsTwoSided]
    (hI : ∀ x ∈ I, IsNilpotent x) :
    ∀ e : R ⧸ I, IsIdempotentElem e →
      ∃ e' : R, IsIdempotentElem e' ∧ Ideal.Quotient.mk I e' = e := by
  intro e he
  -- The kernel of the quotient map is `I`, so every kernel element is nilpotent.
  have hker : ∀ x ∈ RingHom.ker (Ideal.Quotient.mk I), IsNilpotent x := by
    intro x hx
    rw [Ideal.mk_ker] at hx
    exact hI x hx
  exact exists_isIdempotentElem_eq_of_ker_isNilpotent (Ideal.Quotient.mk I) hker e
    (Ideal.Quotient.mk_surjective e) he

/-- Proposition 27.4(c), nil case: a finite orthogonal family of idempotents
lifts to an orthogonal family. -/
theorem orthogonalIdempotents_lift_of_nil_ideal
    {ι : Type*} [Finite ι] (I : Ideal R) [I.IsTwoSided]
    (hI : ∀ x ∈ I, IsNilpotent x) (g : ι → R ⧸ I)
    (hg : OrthogonalIdempotents g) :
    ∃ e : ι → R, OrthogonalIdempotents e ∧
      ∀ i, Ideal.Quotient.mk I (e i) = g i := by
  have hker : ∀ x ∈ RingHom.ker (Ideal.Quotient.mk I), IsNilpotent x := by
    intro x hx
    rw [Ideal.mk_ker] at hx
    exact hI x hx
  -- Lift the family through the quotient map with a nilpotent kernel.
  obtain ⟨e, he, hfe⟩ := OrthogonalIdempotents.lift_of_isNilpotent_ker
    (f := Ideal.Quotient.mk I) hker hg
    (fun i => Ideal.Quotient.mk_surjective (g i))
  exact ⟨e, he, fun i => congrFun hfe i⟩

end Idempotents

end ModulesBook.Chapter7
