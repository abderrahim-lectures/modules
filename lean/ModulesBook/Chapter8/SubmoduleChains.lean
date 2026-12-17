import Mathlib.Algebra.Module.Injective
import Mathlib.LinearAlgebra.Isomorphisms

/-!
# Chapter 8: Submodule chains

Submodule lattices that are chains, and a criterion on cyclic submodules,
from Exercise 32.10 of Chapter 8.
-/

namespace ModulesBook.Chapter8

section Chain

variable {R M : Type*} [Ring R] [AddCommGroup M] [Module R M]

/-- Exercise 32.10: the submodule lattice of `M` is a chain if and only if
every pair of cyclic submodules is comparable. -/
theorem isChain_submodule_iff_spans_comparable :
    (∀ L₁ L₂ : Submodule R M, L₁ ≤ L₂ ∨ L₂ ≤ L₁) ↔
      ∀ x y : M, Submodule.span R {x} ≤ Submodule.span R {y} ∨
        Submodule.span R {y} ≤ Submodule.span R {x} := by
  constructor
  · intro h x y
    exact h (Submodule.span R {x}) (Submodule.span R {y})
  · intro h L₁ L₂
    -- If `L₁` is not below `L₂`, choose an element `x` outside `L₂`.
    by_cases hL : L₁ ≤ L₂
    · exact Or.inl hL
    · right
      have hnot : ¬ ∀ x ∈ L₁, x ∈ L₂ := hL
      push Not at hnot
      obtain ⟨x, hxL₁, hxL₂⟩ := hnot
      intro y hyL₂
      -- Each case puts `x` or `y` in a span that lies in the larger submodule.
      rcases h x y with hxy | hyx
      · have hx : x ∈ Submodule.span R {y} := hxy (Submodule.subset_span rfl)
        have hspan : Submodule.span R {y} ≤ L₂ :=
          Submodule.span_le.mpr (by
            intro z hz
            rw [Set.mem_singleton_iff] at hz
            exact hz ▸ hyL₂)
        exact (hxL₂ (hspan hx)).elim
      · have hy : y ∈ Submodule.span R {x} := hyx (Submodule.subset_span rfl)
        have hspan : Submodule.span R {x} ≤ L₁ :=
          Submodule.span_le.mpr (by
            intro z hz
            rw [Set.mem_singleton_iff] at hz
            exact hz ▸ hxL₁)
        exact hspan hy

end Chain

end ModulesBook.Chapter8
