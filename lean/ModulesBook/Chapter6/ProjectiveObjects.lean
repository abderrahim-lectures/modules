import Mathlib.CategoryTheory.Abelian.ShortExact
import Mathlib.CategoryTheory.Preadditive.Transfer
import Mathlib.CategoryTheory.Preadditive.Projective.Preserves
import Mathlib.CategoryTheory.Opposites

/-!
# Chapter 6: Projective objects

Lean companion for Chapter 6 of Anderson and Fuller's *Rings and Categories
of Modules*. This file holds the preservation and reflection of projective
objects by a category equivalence.
-/

open CategoryTheory

namespace ModulesBook.Chapter6

universe u v w

/-! ## Projective objects -/

-- Lean proof of Proposition 21.6(2) (equivalences preserve projective objects).
/-- Proposition 21.6(2): a category equivalence preserves and reflects
projective objects. -/
theorem equivalence_preserves_projective {C : Type u} {D : Type v} [Category C]
    [Category D] [Preadditive C] [Preadditive D] (e : C ≌ D) (X : C) :
    Projective (e.functor.obj X) ↔ Projective X := by
  constructor
  · intro h
    have h' : Projective (e.inverse.obj (e.functor.obj X)) :=
      Functor.projective_obj_of_projective e.inverse h
    have iso : e.inverse.obj (e.functor.obj X) ≅ X :=
      (e.unitIso.app X).symm
    exact (Projective.iso_iff iso).mp h'
  · intro h
    exact Functor.projective_obj_of_projective e.functor h

end ModulesBook.Chapter6
