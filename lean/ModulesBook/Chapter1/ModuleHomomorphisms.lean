import Mathlib.Algebra.Module.Submodule.Basic
import Mathlib.Algebra.Module.Submodule.Ker
import Mathlib.Algebra.Module.Submodule.Map
import Mathlib.Algebra.Module.Submodule.Lattice
import Mathlib.LinearAlgebra.Isomorphisms

/-!
# Chapter 1: Module homomorphisms

The factor theorem, the first isomorphism theorem and the regular module as
projective generator, from Sections 3 and 4 of Chapter 1.
-/

universe u v w

namespace ModulesBook.Chapter1

/-- Theorem 3.6 (the factor theorem for modules): a linear map with a
surjective comparison map factors uniquely through the comparison map when
the kernel is contained in the kernel of the linear map. -/
theorem module_factorTheorem {R M M' N : Type u} [Ring R]
    [AddCommGroup M] [AddCommGroup M'] [AddCommGroup N]
    [Module R M] [Module R M'] [Module R N]
    (f : M →ₗ[R] N) (g : M →ₗ[R] M') (hg : Function.Surjective g)
    (hker : LinearMap.ker g ≤ LinearMap.ker f) :
    ∃! h : M' →ₗ[R] N, h.comp g = f := by
  -- The map induced by `f` on the quotient by `ker g`.
  let h : M' →ₗ[R] N := (LinearMap.liftOfSurjective (f := g) hg) ⟨f, hker⟩
  refine ⟨h, ?_, ?_⟩
  · ext x
    exact LinearMap.equivOfSurjective_apply (f := g) (hf := hg) (g := f) hker
  · intro k hk
    ext x'
    obtain ⟨x, rfl⟩ := hg x'
    -- Compare `k` and `h` on a preimage `x` of `x'`.
    have hk' : k (g x) = f x := by
      have := LinearMap.congr_fun hk x
      simpa only [LinearMap.comp_apply] using this
    have hh' : h (g x) = f x := by
      exact LinearMap.equivOfSurjective_apply (f := g) (hf := hg) (g := f) hker
    rw [hk', hh']

/-- Corollary 3.7(1) (the first isomorphism theorem for modules): a
surjective linear map induces a linear equivalence from the quotient by its
kernel onto its target. -/
theorem module_firstIso {R M N : Type u} [Ring R] [AddCommGroup M]
    [AddCommGroup N] [Module R M] [Module R N]
    (f : M →ₗ[R] N) (hf : Function.Surjective f) :
    ∃ e : (M ⧸ LinearMap.ker f) ≃ₗ[R] N,
      ∀ x : M, e (Submodule.Quotient.mk x) = f x :=
  ⟨f.quotKerEquivOfSurjective hf, fun x =>
    f.quotKerEquivOfSurjective_apply_mk hf x⟩

noncomputable section

/-- Proposition 4.5: the left regular module gives a linear equivalence
between linear maps from the ring and elements of the module. -/
def homFromRingEquiv (R M : Type u) [Ring R] [AddCommGroup M]
    [Module R M] : (R →ₗ[R] M) ≃+ M where
  toFun f := f 1
  invFun x :=
    { toFun := fun a => a • x
      map_add' := fun a b => add_smul a b x
      map_smul' := fun r a => by
        rw [RingHom.id_apply, smul_eq_mul, mul_smul] }
  map_add' f g := rfl
  left_inv f := by
    apply LinearMap.ext
    intro a
    change a • f 1 = f a
    -- `f` is linear, so `f a = a • f 1`.
    have h := f.map_smul a (1 : R)
    rw [smul_eq_mul, mul_one] at h
    exact h.symm
  right_inv x := by
    change (1 : R) • x = x
    exact one_smul R x

end

end ModulesBook.Chapter1
