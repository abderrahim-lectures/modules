import Mathlib.Algebra.Module.Submodule.Basic
import Mathlib.Algebra.Module.Submodule.Lattice
import Mathlib.RingTheory.Ideal.Quotient.Operations

/-!
# Chapter 1: Submodules

Spans and annihilators of submodules, from Section 2 of Chapter 1.
-/

universe u v w

namespace ModulesBook.Chapter1

/-- Proposition 2.6: the submodule spanned by a subset is the intersection of
all submodules that contain the subset. -/
theorem span_eq_iInf {R M : Type u} [Ring R] [AddCommGroup M] [Module R M]
    (X : Set M) :
    Submodule.span R X =
      ⨅ (N : Submodule R M) (_ : X ⊆ N), N := by
  refine le_antisymm ?_ ?_
  -- The span lies below every submodule that contains `X`.
  · exact le_iInf fun N => le_iInf fun hX => Submodule.span_le.mpr hX
  -- The span itself is one of the submodules in the intersection.
  · exact iInf_le_of_le (Submodule.span R X)
      (iInf_le_of_le (Submodule.subset_span) le_rfl)

/-- Definition 2.14: the left annihilator of a subset of a module. -/
def leftAnnihilator (R M : Type u) [Ring R] [AddCommGroup M] [Module R M]
    (X : Set M) : Submodule R R where
  carrier := {r : R | ∀ x ∈ X, r • x = 0}
  zero_mem' := by
    intro x _hx
    exact zero_smul R x
  add_mem' := by
    intro r s hr hs x hx
    rw [add_smul, hr x hx, hs x hx, add_zero]
  smul_mem' := by
    intro a r hr x hx
    rw [smul_eq_mul, mul_smul, hr x hx, smul_zero]

/-- Proposition 2.14 (second part): the left annihilator of a submodule is a
two-sided ideal. -/
theorem leftAnnihilator_isTwoSided {R M : Type u} [Ring R] [AddCommGroup M]
    [Module R M] (N : Submodule R M) :
    Ideal.IsTwoSided (leftAnnihilator R M (N : Set M)) where
  mul_mem_of_left := by
    intro a b ha
    change ∀ x ∈ N, (a * b) • x = 0
    intro x hx
    rw [mul_smul]
    -- Since `N` is a submodule, `b • x` lies in `N`, where `a` acts as zero.
    have hbx : b • x ∈ N := N.smul_mem b hx
    exact ha (b • x) hbx

end ModulesBook.Chapter1
