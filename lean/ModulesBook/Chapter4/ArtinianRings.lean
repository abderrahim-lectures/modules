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
# Rings and Categories of Modules — Chapter 4, Lean companion: Artinian rings

Lean 4 declarations for Chapter 4 of the undergraduate rewrite of Frank W. Anderson and
Kent R. Fuller's *Rings and Categories of Modules* (2nd ed., Springer, 1992). This file
covers nilpotence of the Jacobson radical of a left Artinian ring, the Hopkins-Levitzki
Theorem, and equivalent finiteness conditions over a left Artinian ring.
-/

open Module

namespace ModulesBook.Chapter4

universe u

/-! ## Artinian rings, Hopkins-Levitzki, and finiteness conditions -/

-- Lean proof of Theorem 4.46: the Jacobson radical of a left Artinian
-- ring is nilpotent.
/-- The Jacobson radical of a left Artinian ring is nilpotent. -/
theorem artinian_jacobson_nilpotent {R : Type u} [Ring R]
    [IsArtinianRing R] :
    IsNilpotent (Ring.jacobson R) :=
  IsArtinianRing.isNilpotent_jacobson R

-- Lean proof of Theorem 4.47 (Hopkins): a ring is left Artinian if and
-- only if it is left Noetherian, its radical is nilpotent, and its
-- quotient by the radical is semisimple.
/-- Hopkins' Theorem: a ring `R` is left Artinian if and only if `R` is
left Noetherian, `J(R)` is nilpotent, and `R / J(R)` is semisimple. -/
theorem hopkins_levitzki {R : Type u} [Ring R] :
    IsArtinianRing R ↔ IsNoetherianRing R ∧ IsNilpotent (Ring.jacobson R) ∧
      IsSemisimpleRing (R ⧸ Ring.jacobson R) := by
  constructor
  · intro _
    have hN : IsNoetherianRing R := inferInstance
    have hJ : IsNilpotent (Ring.jacobson R) :=
      IsArtinianRing.isNilpotent_jacobson R
    have hQ : IsSemisimpleRing (R ⧸ Ring.jacobson R) := by
      have : IsSemiprimaryRing R := inferInstance
      exact IsSemiprimaryRing.isSemisimpleRing
    exact ⟨hN, hJ, hQ⟩
  · rintro ⟨hN, hJ, hQ⟩
    have : IsSemiprimaryRing R := ⟨hQ, hJ⟩
    exact (IsSemiprimaryRing.isNoetherian_iff_isArtinian
      (R := R) (M := R)).mp hN

-- Lean proof of Theorem 4.47 / Corollary 4.48: over a left Artinian
-- ring, finite generation, Noetherian, Artinian and finite length agree.
/-- Over a left Artinian ring, the conditions finitely generated,
Noetherian, Artinian and finite length are equivalent for a module. -/
theorem artinian_ring_tfae (R M : Type u) [Ring R] [AddCommGroup M]
    [Module R M] [IsArtinianRing R] :
    List.TFAE [Module.Finite R M, IsNoetherian R M, IsArtinian R M,
      IsFiniteLength R M] :=
  IsArtinianRing.tfae R M

-- Lean proof of Corollary 15.23 / Theorem 4.47: a ring is left Artinian
-- iff it has finite length as a left module over itself.
/-- A ring is left Artinian if and only if it has finite length as a left
module over itself. -/
theorem artinianRing_iff_finiteLength {R : Type u} [Ring R] :
    IsArtinianRing R ↔ IsFiniteLength R R :=
  isArtinianRing_iff_isFiniteLength (R := R)

end ModulesBook.Chapter4
