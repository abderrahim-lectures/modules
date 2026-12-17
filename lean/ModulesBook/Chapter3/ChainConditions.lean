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
# Rings and Categories of Modules — Chapter 3, Lean companion: Chain conditions

Lean 4 declarations for Chapter 3 of the undergraduate rewrite of Frank W. Anderson and
Kent R. Fuller's *Rings and Categories of Modules* (2nd ed., Springer, 1992). This file
covers finite generation, the ascending and descending chain conditions, and the facts
that pass between a module, a submodule, and a quotient.
-/

open Module

namespace ModulesBook.Chapter3

universe u

/-! ## Finite generation and the chain conditions -/

-- Lean proof of Proposition 3.31, (a) implies (e): finite generation is
-- equivalent to the existence of a finite spanning set.
/-- A module is finitely generated if and only if it has a finite spanning
set. -/
theorem finitelyGenerated_iff_finset_span {R M : Type u} [Ring R]
    [AddCommGroup M] [Module R M] :
    Module.Finite R M ↔
      ∃ s : Finset M, Submodule.span R (s : Set M) = ⊤ := by
  rw [Module.finite_def, Submodule.fg_def]
  constructor
  · rintro ⟨S, hSfin, hS⟩
    refine ⟨hSfin.toFinset, ?_⟩
    simpa using hS
  · rintro ⟨s, hs⟩
    exact ⟨s, Finset.finite_toSet s, by simpa using hs⟩

-- Lean proof of Proposition 3.42: Noetherian means all submodules are
-- finitely generated.
/-- A module is Noetherian if and only if every submodule is finitely
generated. -/
theorem isNoetherian_iff_all_submodules_fg {R M : Type u} [Ring R]
    [AddCommGroup M] [Module R M] :
    IsNoetherian R M ↔ ∀ N : Submodule R M, N.FG :=
  isNoetherian_def

-- Lean proof of Proposition 3.42: Noetherian means every nonempty family
-- of submodules has a maximal element.
/-- A module is Noetherian if and only if every nonempty set of
submodules has a maximal element. -/
theorem isNoetherian_iff_set_has_maximal {R M : Type u} [Ring R]
    [AddCommGroup M] [Module R M] :
    (∀ a : Set (Submodule R M), a.Nonempty →
      ∃ N ∈ a, ∀ I ∈ a, ¬ N < I) ↔
      IsNoetherian R M :=
  set_has_maximal_iff_noetherian

-- Lean proof of Proposition 3.43: Artinian means every nonempty family of
-- submodules has a minimal element.
/-- A module is Artinian if and only if every nonempty set of submodules
has a minimal element. -/
theorem isArtinian_iff_set_has_minimal {R M : Type u} [Ring R]
    [AddCommGroup M] [Module R M] :
    (∀ a : Set (Submodule R M), a.Nonempty →
      ∃ N ∈ a, ∀ I ∈ a, ¬ I < N) ↔
      IsArtinian R M :=
  set_has_minimal_iff_artinian

-- Lean proof of Proposition 3.45 for Artinian modules: a module is
-- Artinian iff a submodule and its quotient are Artinian.
/-- For a submodule `K` of `M`, the module `M` is Artinian if and only if
`K` and `M / K` are Artinian. -/
theorem exact_artinian_iff {R M : Type u} [Ring R] [AddCommGroup M]
    [Module R M] (K : Submodule R M) :
    IsArtinian R M ↔ IsArtinian R K ∧ IsArtinian R (M ⧸ K) :=
  isArtinian_iff_submodule_quotient K

-- Lean proof of Proposition 3.45 for Noetherian modules: a module is
-- Noetherian iff a submodule and its quotient are Noetherian.
/-- For a submodule `K` of `M`, the module `M` is Noetherian if and only
if `K` and `M / K` are Noetherian. -/
theorem exact_noetherian_iff {R M : Type u} [Ring R] [AddCommGroup M]
    [Module R M] (K : Submodule R M) :
    IsNoetherian R M ↔ IsNoetherian R K ∧ IsNoetherian R (M ⧸ K) :=
  isNoetherian_iff_submodule_quotient K

-- Lean proof of Corollary 3.50: for a semisimple module, Artinian is
-- equivalent to finite length.
/-- A semisimple module is Artinian if and only if it has finite length. -/
theorem semisimple_artinian_iff_finiteLength {R M : Type u} [Ring R]
    [AddCommGroup M] [Module R M] [IsSemisimpleModule R M] :
    IsArtinian R M ↔ IsFiniteLength R M :=
  (IsSemisimpleModule.finite_tfae (R := R) (M := M)).out 3 4

end ModulesBook.Chapter3
