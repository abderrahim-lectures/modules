import Mathlib.CategoryTheory.Preadditive.AdditiveFunctor
import Mathlib.Algebra.Module.Projective
import Mathlib.RingTheory.Flat.Basic
import Mathlib.LinearAlgebra.TensorProduct.Associator

/-!
# Chapter 5: Additive functors

Lean companion for Chapter 5 of Anderson and Fuller's *Rings and Categories
of Modules*. This file holds the basic properties of additive functors
between preadditive categories.
-/

open CategoryTheory

namespace ModulesBook.Chapter5

universe u v

open scoped TensorProduct

/-! ## Additive functors -/

-- Lean definition: additive functor (Section 16).
/-- An additive functor preserves sums of morphisms. -/
theorem additive_functor_map_add {C : Type u} {D : Type v} [Category C]
    [Category D] [Preadditive C] [Preadditive D] (F : C ⥤ D) [F.Additive]
    {X Y : C} (f g : X ⟶ Y) :
    F.map (f + g) = F.map f + F.map g :=
  F.map_add

-- Lean proof: additive functors send zero morphisms to zero.
/-- An additive functor sends every zero morphism to a zero morphism. -/
theorem additive_functor_map_zero {C : Type u} {D : Type v} [Category C]
    [Category D] [Preadditive C] [Preadditive D] (F : C ⥤ D) [F.Additive]
    {X Y : C} :
    F.map (0 : X ⟶ Y) = 0 :=
  F.mapAddHom.map_zero

end ModulesBook.Chapter5
