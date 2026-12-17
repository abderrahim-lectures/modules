import Mathlib.RingTheory.Idempotents
import Mathlib.RingTheory.Ideal.Quotient.Operations
import Mathlib.RingTheory.LocalRing.Basic
import Mathlib.Algebra.Module.Projective

/-!
# Chapter 7: Superfluous maps and projective covers

Superfluous epimorphisms, projective covers and their behavior under
composition, from Section 27 of Chapter 7.
-/

namespace ModulesBook.Chapter7

section Superfluous

variable {R P M N : Type*} [Ring R] [AddCommGroup P] [AddCommGroup M]
  [AddCommGroup N] [Module R P] [Module R M] [Module R N]

/-- A linear map is a superfluous epimorphism when it is onto and no proper
submodule maps onto the whole target. -/
def IsSuperfluous (f : P →ₗ[R] M) : Prop :=
  LinearMap.range f = ⊤ ∧ ∀ K : Submodule R P, K.map f = ⊤ → K = ⊤

/-- A projective cover is a projective module with a superfluous epimorphism. -/
def IsProjectiveCover (p : P →ₗ[R] M) : Prop :=
  Module.Projective R P ∧ IsSuperfluous p

/-- The composition of two superfluous epimorphisms is superfluous. -/
theorem isSuperfluous_comp {f : M →ₗ[R] N} {g : P →ₗ[R] M}
    (hf : IsSuperfluous f) (hg : IsSuperfluous g) :
    IsSuperfluous (f.comp g) := by
  constructor
  · rw [LinearMap.range_comp g f, hg.1, Submodule.map_top]
    exact hf.1
  · intro K hK
    -- `K.map g` maps onto `M` because `K` maps onto `N`.
    have hmap : (K.map g).map f = ⊤ := by
      rw [← Submodule.map_comp g f K]
      exact hK
    exact hg.2 K (hf.2 (K.map g) hmap)

/-- If `f` and `f.comp g` are superfluous epimorphisms, then so is `g`. -/
theorem isSuperfluous_of_comp {f : M →ₗ[R] N} {g : P →ₗ[R] M}
    (hf : IsSuperfluous f) (h : IsSuperfluous (f.comp g)) :
    IsSuperfluous g := by
  constructor
  · by_contra hne
    -- Otherwise `range g` is a proper submodule that maps onto `N`.
    have hmap : (LinearMap.range g).map f = ⊤ := by
      rw [← LinearMap.range_comp g f, h.1]
    exact hne (hf.2 (LinearMap.range g) hmap)
  · intro K hK
    have hmap : K.map (f.comp g) = ⊤ := by
      rw [Submodule.map_comp g f K, hK, Submodule.map_top]
      exact hf.1
    exact h.2 K hmap

/-- Lemma 27.5: composing with a superfluous epimorphism does not change
whether a map is a projective cover. -/
theorem isProjectiveCover_comp_iff {f : M →ₗ[R] N}
    (hf : IsSuperfluous f) (p : P →ₗ[R] M) :
    IsProjectiveCover (f.comp p) ↔ IsProjectiveCover p := by
  constructor
  · intro h
    exact ⟨h.1, isSuperfluous_of_comp hf h.2⟩
  · intro h
    exact ⟨h.1, isSuperfluous_comp hf h.2⟩

end Superfluous

end ModulesBook.Chapter7
