import Mathlib.Algebra.Ring.Equiv
import Mathlib.Algebra.Ring.Subring.Basic
import Mathlib.RingTheory.Ideal.Quotient.Operations

/-!
# Chapter 1: Ring homomorphisms

Subrings, kernels, the factor theorem and the first isomorphism theorem
for rings, from Section 1 of Chapter 1.
-/

universe u v w

namespace ModulesBook.Chapter1

/-- Proposition 1.1: a ring homomorphism is bijective if and only if it has
a two-sided inverse ring homomorphism. -/
theorem ringHom_bijective_iff_isIso {R S : Type u} [Ring R] [Ring S]
    (f : R →+* S) :
    Function.Bijective f ↔
      ∃ g : S →+* R, g.comp f = RingHom.id R ∧ f.comp g = RingHom.id S := by
  constructor
  · intro hf
    -- A bijection gives a ring equivalence, whose reverse is the inverse.
    let e : R ≃+* S := RingEquiv.ofBijective f hf
    refine ⟨e.symm.toRingHom, ?_, ?_⟩
    · ext x
      exact e.symm_apply_apply x
    · ext y
      exact e.apply_symm_apply y
  · rintro ⟨g, hgf, hfg⟩
    -- Read the two composition identities pointwise.
    have hleft : ∀ x : R, g (f x) = x := by
      intro x
      have hx := RingHom.congr_fun hgf x
      simpa only [RingHom.comp_apply, RingHom.id_apply] using hx
    have hright : ∀ y : S, f (g y) = y := by
      intro y
      have hy := RingHom.congr_fun hfg y
      simpa only [RingHom.comp_apply, RingHom.id_apply] using hy
    constructor
    · intro x y hxy
      rw [← hleft x, ← hleft y, hxy]
    · intro y
      exact ⟨g y, hright y⟩

/-- Proposition 1.2 (images): the image of a subring under a ring
homomorphism is a subring of the target ring. -/
theorem image_subring_of_ringHom {R S : Type u} [Ring R] [Ring S]
    (f : R →+* S) (R' : Subring R) :
    ∃ S' : Subring S, (S' : Set S) = f '' (R' : Set R) :=
  ⟨R'.map f, Subring.coe_map f R'⟩

/-- Proposition 1.2 (preimages): the preimage of a subring under a ring
homomorphism is a subring of the source ring. -/
theorem preimage_subring_of_ringHom {R S : Type u} [Ring R] [Ring S]
    (f : R →+* S) (S' : Subring S) :
    ∃ R' : Subring R, (R' : Set R) = f ⁻¹' (S' : Set S) :=
  ⟨S'.comap f, Subring.coe_comap S' f⟩

/-- Proposition 1.3: a ring homomorphism is injective if and only if its
kernel is the zero ideal. -/
theorem ringHom_injective_iff_ker_eq_bot {R S : Type u} [Ring R] [Ring S]
    (f : R →+* S) :
    Function.Injective f ↔ RingHom.ker f = ⊥ :=
  RingHom.injective_iff_ker_eq_bot f

/-- Theorem 1.4 (the factor theorem for rings): a ring homomorphism with
surjective comparison map factors uniquely through the comparison map when
the kernel is contained in the kernel of the homomorphism. -/
theorem ringFactorTheorem {R S S' : Type u} [Ring R] [Ring S] [Ring S']
    (f : R →+* S) (f' : R →+* S') (hf' : Function.Surjective f')
    (hker : RingHom.ker f' ≤ RingHom.ker f) :
    ∃! ψ : S' →+* S, ψ.comp f' = f := by
  -- The map induced by `f` on the quotient by `ker f'`.
  let ψ : S' →+* S := (RingHom.liftOfSurjective (f := f') hf') ⟨f, hker⟩
  refine ⟨ψ, ?_, ?_⟩
  · exact RingHom.liftOfSurjective_comp (f := f') hf' ⟨f, hker⟩
  · intro φ hφ
    -- Uniqueness follows because `f'` is surjective.
    exact RingHom.eq_liftOfSurjective (f := f') hf' f hker φ hφ

/-- Corollary 1.5 (the first isomorphism theorem for rings): a surjective
ring homomorphism induces an isomorphism from the factor ring by its kernel
onto its target. -/
theorem ring_firstIso {R S : Type u} [Ring R] [Ring S]
    (f : R →+* S) (hf : Function.Surjective f) :
    ∃ e : (R ⧸ RingHom.ker f) ≃+* S, ∀ x : R, e (Ideal.Quotient.mk _ x) = f x :=
  ⟨f.quotientKerEquivOfSurjective hf,
    fun x => f.quotientKerEquivOfSurjective_apply_mk hf x⟩

end ModulesBook.Chapter1
