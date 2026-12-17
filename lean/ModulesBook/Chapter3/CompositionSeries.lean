import Mathlib.RingTheory.SimpleModule.Basic
import Mathlib.RingTheory.SimpleRing.DivisionRing
import Mathlib.RingTheory.FiniteLength
import Mathlib.RingTheory.Jacobson.Radical
import Mathlib.RingTheory.Artinian.Module
import Mathlib.RingTheory.Noetherian.Basic
import Mathlib.RingTheory.Noetherian.Orzech
import Mathlib.RingTheory.Nilpotent.Basic
import Mathlib.RingTheory.LocalRing.Basic
import Mathlib.Algebra.Module.Equiv.Basic

/-!
# Rings and Categories of Modules — Chapter 3, Lean companion: Composition series

Lean 4 declarations for Chapter 3 of the undergraduate rewrite of Frank W. Anderson and
Kent R. Fuller's *Rings and Categories of Modules* (2nd ed., Springer, 1992). This file
covers composition series, the Jordan-Hölder theorem, and Fitting's Lemma.
-/

open Module

namespace ModulesBook.Chapter3

universe u

/-! ## Composition series and Fitting's Lemma -/

-- Lean proof of Proposition 3.58: a module has a composition series if
-- and only if it is Artinian and Noetherian.
/-- A module has a composition series if and only if it is both Artinian
and Noetherian. -/
theorem exists_compositionSeries_iff {R M : Type u} [Ring R]
    [AddCommGroup M] [Module R M] :
    (∃ s : CompositionSeries (Submodule R M), s.head = ⊥ ∧ s.last = ⊤) ↔
      IsArtinian R M ∧ IsNoetherian R M :=
  isFiniteLength_iff_exists_compositionSeries.symm.trans
    (isFiniteLength_iff_isNoetherian_isArtinian.trans and_comm)

-- Lean proof of Theorem 3.61 (Jordan-Hölder): any two composition series
-- with the same endpoints are equivalent.
/-- Two composition series of a module with the same endpoints are
equivalent (Jordan-Hölder). -/
theorem jordan_holder {R M : Type u} [Ring R] [AddCommGroup M]
    [Module R M] (s₁ s₂ : CompositionSeries (Submodule R M))
    (h₁ : s₁.head = s₂.head) (h₂ : s₁.last = s₂.last) :
    s₁.Equivalent s₂ :=
  CompositionSeries.jordan_holder s₁ s₂ h₁ h₂

-- Lean proof of Proposition 3.67 (Fitting's Lemma): on a finite-length
-- module an endomorphism gives a direct decomposition into kernel and
-- range of a power.
/-- Fitting's Lemma: for a finite-length module `M` and an endomorphism
`f`, some power gives `M = ker fⁿ ⊕ range fⁿ`. -/
theorem fitting_decomposition {R M : Type u} [Ring R] [AddCommGroup M]
    [Module R M] [IsArtinian R M] [IsNoetherian R M]
    (f : Module.End R M) :
    ∃ n : ℕ, 0 < n ∧
      IsCompl (LinearMap.ker (f ^ n)) (LinearMap.range (f ^ n)) := by
  obtain ⟨a, ha⟩ :=
    Filter.eventually_atTop.mp (f.eventually_isCompl_ker_pow_range_pow)
  refine ⟨a + 1, Nat.succ_pos a, ha (a + 1) (Nat.le_succ a)⟩

end ModulesBook.Chapter3
