import Mathlib.CategoryTheory.Abelian.ShortExact
import Mathlib.CategoryTheory.Preadditive.Transfer
import Mathlib.CategoryTheory.Preadditive.Projective.Preserves
import Mathlib.CategoryTheory.Opposites

/-!
# Chapter 6: Equivalences

Lean companion for Chapter 6 of Anderson and Fuller's *Rings and Categories
of Modules*. This file holds fully faithful equivalences, the additive
bijection on hom groups, and the exactness of equivalences.
-/

open CategoryTheory

namespace ModulesBook.Chapter6

universe u v w

/-! ## Equivalent rings -/

noncomputable section

-- Lean definition: equivalence is fully faithful (Proposition 21.2).
/-- Proposition 21.2: every category equivalence is fully faithful on hom
sets. -/
def equivalence_fully_faithful {C : Type u} {D : Type v}
    [Category C] [Category D] (e : C ≌ D) : e.functor.FullyFaithful :=
  e.fullyFaithfulFunctor

-- Lean proof of Proposition 21.2 (the map on hom groups is an additive bijection).
/-- Proposition 21.2: an additive fully faithful functor induces an additive
bijection on each hom group. -/
def fullyFaithful_homAddEquiv {C : Type u} {D : Type v}
    [Category C] [Category D] [Preadditive C] [Preadditive D] (F : C ⥤ D)
    [F.Additive] (hF : F.FullyFaithful) (X Y : C) :
    (X ⟶ Y) ≃+ (F.obj X ⟶ F.obj Y) :=
  AddEquiv.ofBijective (F.mapAddHom : (X ⟶ Y) →+ _) (hF.map_bijective X Y)

end

-- Lean proof of Proposition 21.4: equivalences preserve and reflect short
-- exact sequences.
/-- Proposition 21.4: a category equivalence preserves and reflects short
exact sequences. -/
theorem equivalence_shortExact_iff {C : Type u} {D : Type v} [Category C]
    [Category D] [Abelian C] [Abelian D] (e : C ≌ D) (S : ShortComplex C) :
    (S.map e.functor).ShortExact ↔ S.ShortExact :=
  ShortExact.shortExact_map_iff e.functor

end ModulesBook.Chapter6
