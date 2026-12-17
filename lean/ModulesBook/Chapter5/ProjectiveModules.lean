import Mathlib.CategoryTheory.Preadditive.AdditiveFunctor
import Mathlib.Algebra.Module.Projective
import Mathlib.RingTheory.Flat.Basic
import Mathlib.LinearAlgebra.TensorProduct.Associator

/-!
# Chapter 5: Projective modules

Lean companion for Chapter 5 of Anderson and Fuller's *Rings and Categories
of Modules*. This file holds the lifting characterization of projective
modules.
-/

open CategoryTheory

namespace ModulesBook.Chapter5

universe u v

open scoped TensorProduct

/-! ## Projective modules -/

-- Lean proof of Proposition 17.1 (characterization of projective modules).
/-- Proposition 17.1: a module P is projective if and only if every map
from P lifts along every surjective linear map. -/
theorem projective_iff_lifting {R : Type u} [Ring R] {P : Type u}
    [AddCommGroup P] [Module R P] :
    Module.Projective R P ↔
      ∀ {M N : Type u} [AddCommGroup M] [Module R M] [AddCommGroup N]
        [Module R N] (f : M →ₗ[R] N) (g : P →ₗ[R] N),
          Function.Surjective f → ∃ h : P →ₗ[R] M, f.comp h = g := by
  constructor
  · intro hP M N _ _ _ _ f g hf
    exact Module.projective_lifting_property f g hf
  · intro h
    exact Module.Projective.of_lifting_property (fun f g hf => h f g hf)

end ModulesBook.Chapter5
