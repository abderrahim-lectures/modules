import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.RingTheory.SimpleModule.Basic
import Mathlib.RingTheory.SimpleRing.DivisionRing
import Mathlib.RingTheory.SimpleModule.WedderburnArtin
import Mathlib.RingTheory.SimpleRing.Defs
import Mathlib.RingTheory.Jacobson.Radical
import Mathlib.RingTheory.Jacobson.Semiprimary
import Mathlib.RingTheory.Artinian.Module
import Mathlib.RingTheory.HopkinsLevitzki
import Mathlib.RingTheory.Nilpotent.Basic

/-!
# Rings and Categories of Modules — Chapter 4, Lean companion: The density theorem

Lean 4 declarations for Chapter 4 of the undergraduate rewrite of Frank W. Anderson and
Kent R. Fuller's *Rings and Categories of Modules* (2nd ed., Springer, 1992). This file
covers the density theorem for semisimple modules, left primitive rings, and
the density theorem for primitive rings.
-/

open Module

namespace ModulesBook.Chapter4

universe u

/-! ## The density theorem -/

-- Lean proof of Theorem 4.16 (Density Theorem): a biendomorphism of a
-- semisimple module agrees on any finite set with multiplication by an
-- element of the ring.
/-- The Density Theorem: for a semisimple left `R`-module `M`, every
biendomorphism `b` and every finite set `s` satisfy `b m = r • m` for some
`r : R` and all `m ∈ s`. -/
theorem density_theorem {R M : Type u} [Ring R] [AddCommGroup M] [Module R M]
    [IsSemisimpleModule R M] (b : Module.End (Module.End R M) M)
    (s : Finset M) :
    ∃ r : R, ∀ m ∈ s, b m = r • m :=
  jacobson_density b s

-- Lean definition: left primitive ring (Definition 4.18).
/-- A ring is left primitive if it has a simple faithful left module. -/
def IsLeftPrimitive (R : Type u) [Ring R] : Prop :=
  ∃ (T : Type u) (_ : AddCommGroup T) (_ : Module R T),
    IsSimpleModule R T ∧ Module.annihilator R T = ⊥

-- Lean proof of Theorem 4.19 (Density Theorem for primitive rings):
-- every D-linearly independent finite set can be mapped to any chosen
-- values by an element of the ring.
/-- Let `T` be a simple left `R`-module and `D = End_R(T)`. For every
`D`-linearly independent family `x` and every family `y`, there is `r : R`
with `r • x i = y i` for all `i`. -/
theorem density_theorem_primitive {R T : Type u} [Ring R] [AddCommGroup T]
    [Module R T] [IsSimpleModule R T] (_ : Module.annihilator R T = ⊥)
    {n : ℕ} (x : Fin n → T) (hx : LinearIndependent (Module.End R T) x)
    (y : Fin n → T) :
    ∃ r : R, ∀ i, r • x i = y i := by
  classical
  let p : Submodule (Module.End R T) T :=
    Submodule.span (Module.End R T) (Set.range x)
  let g : p →ₗ[Module.End R T] T :=
    (Finsupp.linearCombination (Module.End R T) y).comp hx.repr
  have hgx : ∀ i : Fin n, g ⟨x i, Submodule.subset_span ⟨i, rfl⟩⟩ = y i := by
    intro i
    have h := hx.repr_eq_single i ⟨x i, Submodule.subset_span ⟨i, rfl⟩⟩ rfl
    change (Finsupp.linearCombination (Module.End R T) y)
      (hx.repr ⟨x i, _⟩) = y i
    rw [h]
    simp only [Finsupp.linearCombination_single, one_smul]
  obtain ⟨b, hb⟩ :=
    LinearMap.exists_extend (K := Module.End R T) (V := T) (V' := T) g
  have hbapply : ∀ i : Fin n, b (x i) = y i := by
    intro i
    have h := congrArg (fun f : p →ₗ[Module.End R T] T =>
      f ⟨x i, Submodule.subset_span ⟨i, rfl⟩⟩) hb
    simpa [g] using h.trans (hgx i)
  obtain ⟨r, hr⟩ := jacobson_density (R := R) (M := T) b (Finset.univ.image x)
  refine ⟨r, fun i => ?_⟩
  have hmem : x i ∈ Finset.univ.image x :=
    Finset.mem_image.mpr ⟨i, Finset.mem_univ i, rfl⟩
  rw [← hbapply i]
  exact (hr (x i) hmem).symm

end ModulesBook.Chapter4
