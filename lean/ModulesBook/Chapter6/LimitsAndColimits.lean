import Mathlib.CategoryTheory.Abelian.ShortExact
import Mathlib.CategoryTheory.Preadditive.Transfer
import Mathlib.CategoryTheory.Preadditive.Projective.Preserves
import Mathlib.CategoryTheory.Opposites

/-!
# Chapter 6: Limits and colimits

Lean companion for Chapter 6 of Anderson and Fuller's *Rings and Categories
of Modules*. This file holds the preservation of limits and colimits by
category equivalences.
-/

open CategoryTheory

namespace ModulesBook.Chapter6

universe u v w

/-! ## Preservation of limits and colimits -/

-- Lean proof of Proposition 21.5(1) (equivalences preserve limits).
/-- Proposition 21.5(1): a category equivalence preserves all limits, and
in particular direct products. -/
theorem equivalence_preserves_limits {C : Type u} {D : Type v} [Category.{w} C]
    [Category.{w} D] (e : C ≌ D) : Limits.PreservesLimitsOfSize.{w, w} e.functor :=
  inferInstance

-- Lean proof of Proposition 21.5(2) (equivalences preserve colimits).
/-- Proposition 21.5(2): a category equivalence preserves all colimits, and
in particular direct sums. -/
theorem equivalence_preserves_colimits {C : Type u} {D : Type v}
    [Category.{w} C] [Category.{w} D] (e : C ≌ D) :
    Limits.PreservesColimitsOfSize.{w, w} e.functor :=
  inferInstance

end ModulesBook.Chapter6
