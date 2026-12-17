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
# Rings and Categories of Modules — Chapter 4, Lean companion: The Jacobson radical

Lean 4 declarations for Chapter 4 of the undergraduate rewrite of Frank W. Anderson and
Kent R. Fuller's *Rings and Categories of Modules* (2nd ed., Springer, 1992). This file
covers the Jacobson radical of a ring, its image under ring homomorphisms, and its
relation to semisimple rings.
-/

open Module

namespace ModulesBook.Chapter4

universe u

/-! ## The Jacobson radical of a ring -/

-- Lean proof of Theorem 4.28 (J1): the Jacobson radical is the
-- intersection of all maximal left ideals.
/-- The Jacobson radical of a ring is the intersection of all its maximal
left ideals. -/
theorem jacobson_eq_sInf_maximal {R : Type u} [Ring R] :
    Ring.jacobson R = sInf {K : Ideal R | K.IsMaximal} :=
  Ring.jacobson_eq_sInf_isMaximal R

-- Lean proof of Corollary 4.33, first part: a surjective ring
-- homomorphism sends the Jacobson radical into the Jacobson radical.
/-- A surjective ring homomorphism maps the Jacobson radical into the
Jacobson radical of the target. -/
theorem map_jacobson_le {R S : Type u} [Ring R] [Ring S] (f : R →+* S)
    [RingHomSurjective f] :
    Submodule.map f.toSemilinearMap (Ring.jacobson R) ≤ Ring.jacobson S :=
  Ring.map_jacobson_le f

-- Lean proof of Corollary 4.33, equality case: if the kernel lies in the
-- radical, the image of the radical is the radical of the target.
/-- If `f : R →+* S` is surjective and `ker f ≤ J(R)`, then
`f(J(R)) = J(S)`. -/
theorem map_jacobson_eq_of_ker_le {R S : Type u} [Ring R] [Ring S]
    (f : R →+* S) [RingHomSurjective f]
    (hker : RingHom.ker f ≤ Ring.jacobson R) :
    Submodule.map f.toSemilinearMap (Ring.jacobson R) = Ring.jacobson S :=
  Ring.map_jacobson_of_ker_le hker

-- Lean proof of Corollary 4.33: the quotient by the Jacobson radical has
-- zero Jacobson radical.
/-- The quotient `R / J(R)` has zero Jacobson radical. -/
theorem jacobson_quotient_jacobson {R : Type u} [Ring R] :
    Ring.jacobson (R ⧸ Ring.jacobson R) = ⊥ :=
  Ring.jacobson_quotient_jacobson R

-- Lean proof of Proposition 4.43: semisimple rings have zero Jacobson
-- radical.
/-- A semisimple ring has zero Jacobson radical. -/
theorem jacobson_eq_bot_of_semisimple {R : Type u} [Ring R]
    [IsSemisimpleRing R] :
    Ring.jacobson R = ⊥ :=
  IsSemisimpleRing.jacobson_eq_bot R

-- Lean proof of Proposition 4.43: a left Artinian ring is semisimple iff
-- its Jacobson radical is zero.
/-- A left Artinian ring is semisimple if and only if its Jacobson
radical is zero. -/
theorem semisimple_iff_jacobson_eq_bot {R : Type u} [Ring R]
    [IsArtinianRing R] :
    IsSemisimpleRing R ↔ Ring.jacobson R = ⊥ :=
  IsArtinianRing.isSemisimpleRing_iff_jacobson

-- Lean proof of Corollary 4.45, first inequality: the radical contains
-- the product `J(R) M` for every module `M`.
/-- For every left `R`-module `M`, the submodule `J(R) M` lies in the
radical of `M`. -/
theorem jacobson_smul_le_radical {R M : Type u} [Ring R] [AddCommGroup M]
    [Module R M] :
    Ring.jacobson R • (⊤ : Submodule R M) ≤ Module.jacobson R M :=
  Ring.jacobson_smul_top_le R M

end ModulesBook.Chapter4
