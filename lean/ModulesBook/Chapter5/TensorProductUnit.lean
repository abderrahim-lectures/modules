import Mathlib.CategoryTheory.Preadditive.AdditiveFunctor
import Mathlib.Algebra.Module.Projective
import Mathlib.RingTheory.Flat.Basic
import Mathlib.LinearAlgebra.TensorProduct.Associator

/-!
# Chapter 5: Tensor product unit

Lean companion for Chapter 5 of Anderson and Fuller's *Rings and Categories
of Modules*. This file holds the unit isomorphism for the tensor product
and its naturality.
-/

open CategoryTheory

namespace ModulesBook.Chapter5

universe u v

open scoped TensorProduct

/-! ## The tensor product and its unit -/

-- Lean proof of Proposition 20.1 (the unit isomorphism for tensor products).
/-- Proposition 20.1: the map r tensor m sends to r times m is an
isomorphism from R tensor M to M. -/
theorem tensor_unit_left_tmul (R : Type u) [CommRing R] (M : Type u)
    [AddCommGroup M] [Module R M] (r : R) (m : M) :
    TensorProduct.lid R M (r ⊗ₜ[R] m) = r • m :=
  TensorProduct.lid_tmul m r

-- Lean proof: the unit isomorphism for tensor products is natural.
/-- Proposition 20.1: the unit isomorphism R tensor M -> M is natural in
the module M. -/
theorem tensor_unit_left_natural {R : Type u} [CommRing R] {M N : Type u}
    [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
    (f : M →ₗ[R] N) (x : R ⊗[R] M) :
    TensorProduct.lid R N (TensorProduct.map LinearMap.id f x) =
      f (TensorProduct.lid R M x) := by
  induction x using TensorProduct.inductionOn with
  | tmul r m => simp
  | add x y hx hy => simp [hx, hy]

end ModulesBook.Chapter5
