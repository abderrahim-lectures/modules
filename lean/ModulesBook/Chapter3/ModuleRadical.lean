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
# Rings and Categories of Modules — Chapter 3, Lean companion: The radical of a module

Lean 4 declarations for Chapter 3 of the undergraduate rewrite of Frank W. Anderson and
Kent R. Fuller's *Rings and Categories of Modules* (2nd ed., Springer, 1992). This file
covers the radical of a module and the way it behaves under homomorphisms, quotients,
and semisimplicity.
-/

open Module

namespace ModulesBook.Chapter3

universe u

/-! ## The radical of a module -/

-- Lean definition: Jacobson radical of a module.
/-- The Jacobson radical of a module is the intersection of its maximal
proper submodules. -/
abbrev radical (R M : Type*) [Ring R] [AddCommGroup M] [Module R M] :
    Submodule R M :=
  Module.jacobson R M

-- Lean proof of Proposition 3.21, first equality: the radical is the
-- intersection of the maximal submodules.
/-- The radical of a module is the intersection of all its maximal
submodules. -/
theorem radical_eq_sInf_maximal {R M : Type u} [Ring R] [AddCommGroup M]
    [Module R M] :
    radical R M = sInf {K : Submodule R M | IsCoatom K} := rfl

-- Lean proof of Proposition 3.23: a homomorphism sends the radical into
-- the radical of the target.
/-- Every homomorphism of modules sends the radical into the radical. -/
theorem map_radical_le {R M N : Type u} [Ring R] [AddCommGroup M]
    [AddCommGroup N] [Module R M] [Module R N] (f : M →ₗ[R] N) :
    Submodule.map f (radical R M) ≤ radical R N :=
  Module.map_jacobson_le f

-- Lean proof of Proposition 3.24: if the kernel lies in the radical, the
-- image of the radical is the radical of the target.
/-- Let `f : M → N` be surjective with kernel in `Rad M`. Then the image
of `Rad M` is `Rad N`. -/
theorem radical_eq_map_of_ker_le {R M N : Type u} [Ring R]
    [AddCommGroup M] [AddCommGroup N] [Module R M] [Module R N]
    (f : M →ₗ[R] N) (hf : Function.Surjective f)
    (hker : LinearMap.ker f ≤ radical R M) :
    Submodule.map f (radical R M) = radical R N :=
  Module.map_jacobson_of_ker_le hf hker

-- Lean proof of Proposition 3.24, second equality: the quotient by the
-- radical has zero radical.
/-- The quotient of a module by its radical has zero radical. -/
theorem radical_quotient_radical (R M : Type u) [Ring R] [AddCommGroup M]
    [Module R M] :
    radical R (M ⧸ radical R M) = ⊥ :=
  Module.jacobson_quotient_jacobson R M

-- Lean proof of Proposition 3.25: semisimple modules have zero radical.
/-- Every semisimple module has zero radical. -/
theorem radical_eq_bot_of_semisimple {R M : Type u} [Ring R]
    [AddCommGroup M] [Module R M] [IsSemisimpleModule R M] :
    radical R M = ⊥ :=
  IsSemisimpleModule.jacobson_eq_bot R M

end ModulesBook.Chapter3
