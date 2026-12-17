import Mathlib.CategoryTheory.Abelian.ShortExact
import Mathlib.CategoryTheory.Preadditive.Transfer
import Mathlib.CategoryTheory.Preadditive.Projective.Preserves
import Mathlib.CategoryTheory.Opposites

/-!
# Chapter 6: Dualities

Lean companion for Chapter 6 of Anderson and Fuller's *Rings and Categories
of Modules*. This file holds dualities between categories and their
symmetry.
-/

open CategoryTheory

namespace ModulesBook.Chapter6

universe u v w

/-! ## Dualities -/

-- Lean definition: a duality between categories (Section 23).
/-- A duality between two categories is an equivalence with the opposite
category. -/
def HasDuality (C : Type u) (D : Type v) [Category C] [Category D] : Prop :=
  Nonempty (C ≌ Dᵒᵖ)

-- Lean proof: duality is symmetric.
/-- Duality between categories is a symmetric relation. -/
theorem hasDuality_comm {C : Type u} {D : Type v} [Category C] [Category D] :
    HasDuality C D ↔ HasDuality D C := by
  constructor
  · rintro ⟨e⟩
    exact ⟨(opOpEquivalence D).symm.trans e.symm.op⟩
  · rintro ⟨e⟩
    exact ⟨(opOpEquivalence C).symm.trans e.symm.op⟩

end ModulesBook.Chapter6
