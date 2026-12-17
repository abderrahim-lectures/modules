import Mathlib.CategoryTheory.Preadditive.AdditiveFunctor
import Mathlib.Algebra.Module.Projective
import Mathlib.RingTheory.Flat.Basic
import Mathlib.LinearAlgebra.TensorProduct.Associator

/-!
# Chapter 5: Flat modules

Lean companion for Chapter 5 of Anderson and Fuller's *Rings and Categories
of Modules*. This file holds the flatness of projective modules.
-/

open CategoryTheory

namespace ModulesBook.Chapter5

universe u v

open scoped TensorProduct

/-! ## Flat modules -/

-- Lean proof of Proposition 19.16 (every projective module is flat).
/-- Proposition 19.16: over a commutative ring every projective module is
flat. -/
theorem flat_of_projective (R : Type u) [CommRing R] (M : Type u)
    [AddCommGroup M] [Module R M] [Module.Projective R M] :
    Module.Flat R M :=
  inferInstance

end ModulesBook.Chapter5
