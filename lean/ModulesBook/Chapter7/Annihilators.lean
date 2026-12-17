import Mathlib.RingTheory.Idempotents
import Mathlib.RingTheory.Ideal.Quotient.Operations
import Mathlib.RingTheory.LocalRing.Basic
import Mathlib.Algebra.Module.Projective

/-!
# Chapter 7: Annihilators

The annihilator of a subset of a module and the maps from `R` that vanish
on an ideal, from Section 25 of Chapter 7.
-/

namespace ModulesBook.Chapter7

section Annihilator

variable {R M : Type*} [Ring R] [AddCommGroup M] [Module R M]

/-- The annihilator in `R` of a subset `X` of `M`, as a left ideal. -/
def annihilatorSet (X : Set M) : Ideal R where
  carrier := {a | ∀ x ∈ X, a • x = 0}
  zero_mem' := by
    intro x _
    simp
  add_mem' := by
    intro a b ha hb x hx
    rw [add_smul, ha x hx, hb x hx, add_zero]
  smul_mem' := by
    intro r a ha x hx
    -- `(r * a) • x` agrees with `r • (a • x)`, so the set is closed.
    rw [smul_eq_mul, mul_smul, ha x hx, smul_zero]

/-- Lemma 25.2, stated with the maps from `R` that vanish on `I`. -/
theorem detectsQuotient_iff_exists_annihilator (I : Ideal R) :
    (∀ r : R, r ∉ I → ∃ f : R →ₗ[R] M, I ≤ LinearMap.ker f ∧ f r ≠ 0) ↔
      ∃ X : Set M, I = annihilatorSet X := by
  constructor
  · intro h
    -- Take `X` to be the elements that every element of `I` kills.
    refine ⟨{m : M | ∀ a ∈ I, a • m = 0}, ?_⟩
    ext a
    constructor
    · intro ha x hx
      exact hx a ha
    · intro ha
      by_contra hna
      obtain ⟨f, hfI, hfr⟩ := h a hna
      -- The vector `f 1` lies in `X`, and `a • f 1 = f a`.
      have hm : f 1 ∈ {m : M | ∀ b ∈ I, b • m = 0} := by
        intro b hb
        have hfb : f b = 0 := hfI hb
        calc
          b • f 1 = f (b • (1 : R)) := by rw [map_smul]
          _ = f b := by rw [smul_eq_mul, mul_one]
          _ = 0 := hfb
      have hzero : a • f 1 = 0 := ha (f 1) hm
      have hfa : a • f 1 = f a := by
        calc
          a • f 1 = f (a • (1 : R)) := by rw [map_smul]
          _ = f a := by rw [smul_eq_mul, mul_one]
      exact hfr (by rw [← hfa, hzero])
  · intro ⟨X, hX⟩ r hr
    have hr' : ¬ ∀ x ∈ X, r • x = 0 := by
      intro h
      exact hr (by rw [hX]; exact h)
    push Not at hr'
    obtain ⟨x, hx, hrx⟩ := hr'
    -- The map `a ↦ a • x` vanishes on `I` and sends `r` to `r • x ≠ 0`.
    refine ⟨LinearMap.toSpanSingleton R M x, ?_, ?_⟩
    · intro a ha
      rw [LinearMap.mem_ker, LinearMap.toSpanSingleton_apply]
      have ha' : a ∈ annihilatorSet X := hX ▸ ha
      exact ha' x hx
    · rw [LinearMap.toSpanSingleton_apply]
      exact hrx

end Annihilator

end ModulesBook.Chapter7
