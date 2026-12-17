import Mathlib.Algebra.Module.Pi
import Mathlib.Algebra.Module.Submodule.Basic

/-!
# Chapter 2: Products

The universal property of a direct product of modules, from Section 6 of
Chapter 2.
-/

universe u v w

namespace ModulesBook.Chapter2

open Submodule

/-- Proposition 6.1: the direct product of a family of modules satisfies the
universal property of a product. -/
theorem product_universal {R : Type u} [Ring R] {ι : Type v}
    {M : ι → Type u} [∀ i, AddCommGroup (M i)] [∀ i, Module R (M i)]
    {N : Type u} [AddCommGroup N] [Module R N]
    (f : ∀ i, N →ₗ[R] M i) :
    ∃! F : N →ₗ[R] (∀ i, M i),
      ∀ i, (LinearMap.proj (φ := M) i).comp F = f i := by
  refine ⟨LinearMap.pi f, ?_, ?_⟩
  · intro i
    apply LinearMap.ext
    intro x
    rfl
  · intro G hG
    apply LinearMap.ext
    intro x
    funext i
    have h := LinearMap.congr_fun (hG i) x
    simpa only [LinearMap.comp_apply, LinearMap.proj_apply,
      LinearMap.pi_apply] using h

end ModulesBook.Chapter2
