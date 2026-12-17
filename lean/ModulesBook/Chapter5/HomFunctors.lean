import Mathlib.CategoryTheory.Preadditive.AdditiveFunctor
import Mathlib.Algebra.Module.Projective
import Mathlib.RingTheory.Flat.Basic
import Mathlib.LinearAlgebra.TensorProduct.Associator

/-!
# Chapter 5: Hom functors

Lean companion for Chapter 5 of Anderson and Fuller's *Rings and Categories
of Modules*. This file holds the left exactness of the Hom functors.
-/

open CategoryTheory

namespace ModulesBook.Chapter5

universe u v

open scoped TensorProduct

/-! ## Left exactness of the Hom functors -/

-- Lean proof of Proposition 16.6 (Hom functors are left exact).
/-- Proposition 16.6: if 0 -> K -> M -> N is exact, then the induced
sequence 0 -> Hom(U, K) -> Hom(U, M) -> Hom(U, N) is exact. -/
theorem hom_left_exact {R : Type u} [Ring R] {U K M N : Type v}
    [AddCommGroup U] [Module R U] [AddCommGroup K] [Module R K]
    [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
    (f : K →ₗ[R] M) (g : M →ₗ[R] N) (hf : Function.Injective f)
    (hfg : LinearMap.range f = LinearMap.ker g) :
    Function.Injective (fun φ : U →ₗ[R] K => f.comp φ) ∧
      ∀ ψ : U →ₗ[R] M, g.comp ψ = 0 ↔ ∃ φ : U →ₗ[R] K, f.comp φ = ψ := by
  constructor
  · intro φ₁ φ₂ h
    ext u
    exact hf (LinearMap.congr_fun h u)
  · intro ψ
    constructor
    · intro hψ
      classical
      have hmem : ∀ u : U, ψ u ∈ LinearMap.range f := fun u => by
        rw [hfg, LinearMap.mem_ker]
        exact LinearMap.congr_fun hψ u
      let g' : U →ₗ[R] LinearMap.range f :=
        LinearMap.codRestrict (LinearMap.range f) ψ hmem
      let e : K ≃ₗ[R] LinearMap.range f :=
        LinearEquiv.ofBijective f.rangeRestrict (by
          constructor
          · intro x y h
            exact hf (Subtype.ext_iff.mp h)
          · intro y
            obtain ⟨x, hx⟩ := y.2
            exact ⟨x, Subtype.ext hx⟩)
      refine ⟨e.symm.toLinearMap.comp g', ?_⟩
      ext u
      exact congrArg Subtype.val (e.apply_symm_apply (g' u))
    · rintro ⟨φ, rfl⟩
      ext u
      have hmem : f (φ u) ∈ LinearMap.ker g := by
        rw [← hfg]
        exact LinearMap.mem_range_self f (φ u)
      simpa using hmem

end ModulesBook.Chapter5
