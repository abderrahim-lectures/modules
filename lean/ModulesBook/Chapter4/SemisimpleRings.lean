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
# Rings and Categories of Modules — Chapter 4, Lean companion: Semisimple rings

Lean 4 declarations for Chapter 4 of the undergraduate rewrite of Frank W. Anderson and
Kent R. Fuller's *Rings and Categories of Modules* (2nd ed., Springer, 1992). This file
covers semisimple rings, matrix rings, Schur's Lemma, Wedderburn's Theorem, and the
Wedderburn-Artin Theorem.
-/

open Module

namespace ModulesBook.Chapter4

universe u

/-! ## Semisimple rings and matrix rings -/

-- Lean definition: End(Mⁿ) ≅ Mₙ(End M) (Proposition 4.3).
/-- Endomorphisms of a finite power `Mⁿ` form the matrix ring over the
endomorphism ring of `M`. -/
def endFinMatrixEnd (R M : Type u) [Ring R] [AddCommGroup M]
    [Module R M] (n : ℕ) :
    Module.End R (Fin n → M) ≃+* Matrix (Fin n) (Fin n) (Module.End R M) :=
  endVecRingEquivMatrixEnd (Fin n) R M

-- Lean proof of Schur's Lemma (Lemma 4.4): the endomorphism ring of a
-- simple module is a division ring.
noncomputable section

/-- Schur's Lemma: the endomorphism ring of a simple module is a division
ring. -/
abbrev schurDivisionRing {R T : Type u} [Ring R] [AddCommGroup T]
    [Module R T] [IsSimpleModule R T] : DivisionRing (Module.End R T) :=
  inferInstance

end

-- Lean proof of Theorem 4.5 (Wedderburn): a simple Artinian ring is a
-- full matrix ring over a division ring.
/-- Wedderburn's Theorem: a simple Artinian ring is isomorphic to a full
matrix ring over a division ring. -/
theorem wedderburn_simpleArtinian_matrix {R : Type u} [Ring R] [IsSimpleRing R]
    [IsArtinianRing R] :
    ∃ (n : ℕ) (_ : NeZero n) (D : Type u) (_ : DivisionRing D),
      Nonempty (R ≃+* Matrix (Fin n) (Fin n) D) :=
  IsSimpleRing.exists_ringEquiv_matrix_divisionRing R

-- Lean proof of Proposition 4.6: a simple ring is semisimple iff it is
-- left Artinian.
/-- A simple ring is semisimple if and only if it is left Artinian. -/
theorem simpleRing_semisimple_iff_artinian {R : Type u} [Ring R] [IsSimpleRing R] :
    IsSemisimpleRing R ↔ IsArtinianRing R :=
  IsSimpleRing.isSemisimpleRing_iff_isArtinianRing

-- Lean proof of Theorem 4.9 (Wedderburn-Artin, matrix form): a
-- semisimple ring is a finite product of matrix rings over division rings.
/-- Wedderburn-Artin Theorem: a ring is semisimple if and only if it is a
finite product of matrix rings over division rings. -/
theorem wedderburn_artin_matrix {R : Type u} [Ring R] :
    IsSemisimpleRing R ↔
      ∃ (n : ℕ) (D : Fin n → Type u) (d : Fin n → ℕ)
        (_ : ∀ i, DivisionRing (D i)),
          Nonempty (R ≃+* ∀ i : Fin n,
            Matrix (Fin (d i)) (Fin (d i)) (D i)) :=
  isSemisimpleRing_iff_pi_matrix_divisionRing

-- Lean proof of Proposition 4.12: a ring is semisimple if and only if
-- every left module over it is semisimple.
/-- A ring is semisimple if and only if every left module over it is
semisimple. -/
theorem semisimpleRing_iff_all_modules_semisimple {R : Type u} [Ring R] :
    IsSemisimpleRing R ↔
      ∀ (M : Type u) [AddCommGroup M] [Module R M], IsSemisimpleModule R M := by
  constructor
  · intro _ M _ _
    infer_instance
  · intro h
    exact h R

-- Lean proof of Corollary 4.13: over a semisimple ring every short exact
-- sequence splits, that is, every submodule has a complement.
/-- A ring is semisimple if and only if every submodule of every module
has a complement. -/
theorem semisimpleRing_iff_all_complemented {R : Type u} [Ring R] :
    IsSemisimpleRing R ↔
      ∀ (M : Type u) [AddCommGroup M] [Module R M] (K : Submodule R M),
        ∃ L : Submodule R M, IsCompl K L := by
  rw [semisimpleRing_iff_all_modules_semisimple]
  constructor
  · intro h M _ _ K
    exact ((isSemisimpleModule_iff R M).mp (h M)).exists_isCompl K
  · intro h M _ _
    rw [isSemisimpleModule_iff, complementedLattice_iff]
    exact h M

end ModulesBook.Chapter4
