import Mathlib.Algebra.Module.Submodule.Basic
import Mathlib.Algebra.Module.Submodule.Lattice
import Mathlib.Algebra.DirectSum.Module
import Mathlib.Algebra.DirectSum.Decomposition
import Mathlib.Algebra.Module.Pi

/-!
# Chapter 2: Direct sums

The universal property of external direct sums, internal direct sums and
their relation to products for finite families, from Section 6 of
Chapter 2.
-/

universe u v w

namespace ModulesBook.Chapter2

open Submodule

/-- Proposition 6.7: the external direct sum of a family of modules
satisfies the universal property of a coproduct. -/
theorem directSum_universal {R : Type u} [Ring R] {ι : Type v}
    [DecidableEq ι]
    {M : ι → Type u} [∀ i, AddCommGroup (M i)] [∀ i, Module R (M i)]
    {N : Type u} [AddCommGroup N] [Module R N]
    (f : ∀ i, M i →ₗ[R] N) :
    ∃! F : (DirectSum ι M) →ₗ[R] N,
      ∀ i, F.comp (DirectSum.lof R ι M i) = f i := by
  refine ⟨DirectSum.toModule R ι N f, ?_, ?_⟩
  · intro i
    apply LinearMap.ext
    intro x
    exact DirectSum.toModule_lof (φ := f) (i := i) (x := x)
  · intro G hG
    apply DirectSum.linearMap_ext
    intro i
    rw [hG i]
    apply LinearMap.ext
    intro x
    exact (DirectSum.toModule_lof (φ := f) (i := i) (x := x)).symm

/-- Proposition 6.10: a family of submodules gives an internal direct sum
precisely when the family is independent and spans the module. -/
theorem direct_sum_iff_independent_span {R : Type u} [Ring R] {ι : Type v}
    [DecidableEq ι] {M : Type u} [AddCommGroup M] [Module R M]
    (A : ι → Submodule R M) :
    DirectSum.IsInternal A ↔ iSupIndep A ∧ iSup A = ⊤ :=
  DirectSum.isInternal_submodule_iff_iSupIndep_and_iSup_eq_top A

noncomputable section

/-- Proposition 6.12: for a finite family of modules, the direct sum and
the direct product are linearly equivalent. -/
def finite_directSum_equiv_pi {R : Type u} [Ring R] {ι : Type v}
    [DecidableEq ι] [Fintype ι] {M : ι → Type u} [∀ i, AddCommGroup (M i)]
    [∀ i, Module R (M i)] :
    (DirectSum ι M) ≃ₗ[R] (∀ i, M i) :=
  DirectSum.linearEquivFunOnFintype R ι M

end

end ModulesBook.Chapter2
