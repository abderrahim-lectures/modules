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
import ModulesBook.Chapter3.CompositionSeries

/-!
# Rings and Categories of Modules — Chapter 3, Lean companion: Indecomposable modules

Lean 4 declarations for Chapter 3 of the undergraduate rewrite of Frank W. Anderson and
Kent R. Fuller's *Rings and Categories of Modules* (2nd ed., Springer, 1992). This file
covers indecomposable modules, nilpotent endomorphisms, and the local endomorphism ring
of an indecomposable module of finite length.
-/

open Module

namespace ModulesBook.Chapter3

universe u

/-! ## Indecomposable modules and local endomorphism rings -/

-- Lean definition: indecomposable module.
/-- A module is indecomposable if it is nontrivial and has no nontrivial
direct summands. -/
def IsIndecomposable (R M : Type u) [Ring R] [AddCommGroup M]
    [Module R M] : Prop :=
  Nontrivial M ∧
    ∀ (N L : Submodule R M), IsCompl N L → N = ⊥ ∨ N = ⊤

-- Lean proof of Corollary 3.68: on an indecomposable finite-length
-- module, a non-automorphism is nilpotent.
/-- On a finite-length indecomposable module, every non-automorphism is
nilpotent. -/
theorem isNilpotent_of_not_isUnit {R M : Type u} [Ring R]
    [AddCommGroup M] [Module R M] [IsArtinian R M] [IsNoetherian R M]
    (hM : IsIndecomposable R M) (f : Module.End R M) (hf : ¬ IsUnit f) :
    IsNilpotent f := by
  obtain ⟨n, hnpos, hcompl⟩ := fitting_decomposition f
  rcases hM.2 (LinearMap.ker (f ^ n)) (LinearMap.range (f ^ n))
      hcompl with hK | hK
  · have hL : LinearMap.range (f ^ n) = ⊤ := by
      have h := hcompl.codisjoint.eq_top
      rw [hK, bot_sup_eq] at h
      exact h
    have hsurj : Function.Surjective (f ^ n) :=
      LinearMap.range_eq_top.mp hL
    obtain ⟨k, rfl⟩ :=
      Nat.exists_eq_succ_of_ne_zero (Nat.pos_iff_ne_zero.mp hnpos)
    have hsurjf : Function.Surjective f := by
      intro y
      obtain ⟨x, hx⟩ := hsurj y
      refine ⟨(f ^ k) x, ?_⟩
      simpa [pow_succ'] using hx
    have hb : Function.Bijective f :=
      IsNoetherian.bijective_of_surjective_endomorphism f hsurjf
    exact (hf ((Module.End.isUnit_iff f).mpr hb)).elim
  · refine ⟨n, ?_⟩
    ext x
    have hx : x ∈ LinearMap.ker (f ^ n) := by
      rw [hK]
      exact Submodule.mem_top
    simpa using hx

-- Lean proof of Lemma 3.81: the endomorphism ring of an indecomposable
-- finite-length module is local.
/-- The endomorphism ring of an indecomposable module of finite length is
a local ring. -/
theorem isLocalRing_end_of_finiteLength_indecomposable {R M : Type u}
    [Ring R] [AddCommGroup M] [Module R M] [IsArtinian R M]
    [IsNoetherian R M] (hM : IsIndecomposable R M) :
    IsLocalRing (Module.End R M) := by
  have hMn : Nontrivial M := hM.1
  have : Nontrivial (Module.End R M) := by
    refine ⟨⟨LinearMap.id, 0, ?_⟩⟩
    intro h
    obtain ⟨x, hx⟩ := exists_ne (0 : M)
    have := congrArg (fun f : Module.End R M => f x) h
    simp at this
    exact hx this
  apply IsLocalRing.of_nonunits_add
  intro f g hf hg
  rw [mem_nonunits_iff] at hf hg
  rw [mem_nonunits_iff]
  intro hfg
  have hfN : IsNilpotent f := isNilpotent_of_not_isUnit hM f hf
  have hgN : IsNilpotent g := isNilpotent_of_not_isUnit hM g hg
  obtain ⟨u, hu⟩ := hfg
  let h : Module.End R M := ↑u⁻¹
  have h_inv_mul : h * (u : Module.End R M) = 1 := by
    simp [h, u.inv_mul]
  have humul : (u : Module.End R M) * h = 1 := by
    simp [h, u.mul_inv]
  have hsum : f * h + g * h = 1 := by
    rw [← add_mul, ← hu, humul]
  have hfh_nu : ¬ IsUnit (f * h) := by
    intro hfh
    apply hf
    have : (f * h) * u = f := by
      rw [mul_assoc, h_inv_mul, mul_one]
    rw [← this]
    exact hfh.mul ⟨u, rfl⟩
  have hfhN : IsNilpotent (f * h) :=
    isNilpotent_of_not_isUnit hM (f * h) hfh_nu
  have hgh_unit : IsUnit (g * h) := by
    have hgh : g * h = 1 - f * h := by
      rw [← hsum, add_sub_cancel_left]
    rw [hgh]
    exact hfhN.isUnit_one_sub
  apply hg
  have : (g * h) * u = g := by
    rw [mul_assoc, h_inv_mul, mul_one]
  rw [← this]
  exact hgh_unit.mul ⟨u, rfl⟩

end ModulesBook.Chapter3
