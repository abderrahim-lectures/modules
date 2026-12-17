import Mathlib.Algebra.Module.Injective
import Mathlib.LinearAlgebra.Isomorphisms

/-!
# Chapter 8: Right annihilators

The right annihilator of a left ideal and the right annihilator of an
intersection of two left ideals, from Section 30 of Chapter 8.
-/

namespace ModulesBook.Chapter8

section RightAnnihilator

variable {R : Type*} [Ring R]

/-- The right annihilator in `R` of a left ideal `I`. -/
def rightAnnihilator (I : Ideal R) : Set R := {x : R | ∀ a ∈ I, a * x = 0}

/-- Lemma 30.9(1): in a left self-injective ring, the right annihilator of an
intersection of two left ideals is the sum of the right annihilators. -/
theorem mem_rightAnnihilator_inter_iff [Module.Injective R R]
    (I J : Ideal R) (x : R) :
    x ∈ rightAnnihilator (I ⊓ J) ↔
      ∃ y z : R, y ∈ rightAnnihilator I ∧ z ∈ rightAnnihilator J ∧ x = y + z := by
  constructor
  · intro hx
    -- The sum map from `I × J` to `R`.
    let g : (I × J) →ₗ[R] R := I.subtype.coprod J.subtype
    have hg_range : LinearMap.range g = (I ⊔ J : Submodule R R) := by
      simpa [g] using (Submodule.sup_eq_range I J).symm
    -- The map `(a, b) ↦ b * x` on `I × J`.
    let hJ : J →ₗ[R] R :=
      { toFun := fun b => (b : R) * x
        map_add' := by
          intro b₁ b₂
          simp [add_mul]
        map_smul' := by
          intro r b
          simp [smul_eq_mul, mul_assoc] }
    let h : (I × J) →ₗ[R] R := (0 : I →ₗ[R] R).coprod hJ
    have hker : LinearMap.ker g ≤ LinearMap.ker h := by
      intro p hp
      rw [LinearMap.mem_ker] at hp ⊢
      -- p = (a, b), and a + b = 0.
      have hsum : (p.1 : R) + (p.2 : R) = 0 := by
        simpa [g, LinearMap.coprod_apply] using hp
      have hbI : (p.2 : R) ∈ I := by
        have : (p.2 : R) = - (p.1 : R) := eq_neg_of_add_eq_zero_right hsum
        rw [this]
        exact I.neg_mem p.1.2
      have hbIJ : (p.2 : R) ∈ I ⊓ J := ⟨hbI, p.2.2⟩
      have hzero : (p.2 : R) * x = 0 := hx (p.2 : R) hbIJ
      simpa [h, hJ, LinearMap.coprod_apply] using hzero
    -- Descend `h` to the quotient by `ker g`.
    let hQ : ((I × J) ⧸ LinearMap.ker g) →ₗ[R] R :=
      (LinearMap.ker g).liftQ h hker
    let e1 : ((I × J) ⧸ LinearMap.ker g) ≃ₗ[R] LinearMap.range g :=
      g.quotKerEquivRange
    let e2 : LinearMap.range g ≃ₗ[R] (I ⊔ J : Submodule R R) :=
      LinearEquiv.ofEq _ _ hg_range
    let φ : (I ⊔ J : Submodule R R) →ₗ[R] R :=
      hQ.comp ((e1.trans e2).symm.toLinearMap)
    -- The key formula on sums `a + b`.
    have hφ_apply : ∀ (a : I) (b : J),
        φ ⟨(a : R) + (b : R), Submodule.add_mem_sup a.2 b.2⟩ = (b : R) * x := by
      intro a b
      have hg_ab : g (a, b) = (a : R) + (b : R) := by
        simp [g, LinearMap.coprod_apply]
      have hquot_ab : (e1.trans e2) (Submodule.Quotient.mk (a, b)) =
          ⟨(a : R) + (b : R), Submodule.add_mem_sup a.2 b.2⟩ := by
        apply Subtype.ext
        simp [e1, e2, LinearMap.quotKerEquivRange_apply_mk, g,
          LinearMap.coprod_apply]
      calc
        φ ⟨(a : R) + (b : R), Submodule.add_mem_sup a.2 b.2⟩
            = hQ ((e1.trans e2).symm
                ⟨(a : R) + (b : R), Submodule.add_mem_sup a.2 b.2⟩) := rfl
        _ = hQ (Submodule.Quotient.mk (a, b)) := by
              rw [← hquot_ab, LinearEquiv.symm_apply_apply]
        _ = h (a, b) := rfl
        _ = (b : R) * x := by simp [h, hJ, LinearMap.coprod_apply]
    -- Extend `φ` from `I ⊔ J` to `R` by injectivity of `R`.
    let incl : (I ⊔ J : Submodule R R) →ₗ[R] R := (I ⊔ J).subtype
    have hincl : Function.Injective incl := Submodule.subtype_injective _
    obtain ⟨Ψ, hΨ⟩ := Module.Injective.out incl hincl φ
    let y : R := Ψ 1
    have hΨ_apply : ∀ r : R, Ψ r = r * y := by
      intro r
      calc
        Ψ r = Ψ (r • (1 : R)) := by rw [smul_eq_mul, mul_one]
        _ = r • Ψ 1 := by rw [map_smul]
        _ = r * y := by rw [smul_eq_mul]
    have hy : y ∈ rightAnnihilator I := by
      intro a ha
      have hap : (a : R) ∈ I ⊔ J := Submodule.mem_sup_left ha
      have hφ : φ ⟨a, hap⟩ = 0 := by
        have := hφ_apply ⟨a, ha⟩ ⟨0, J.zero_mem⟩
        simpa using this
      calc
        a * y = Ψ a := (hΨ_apply a).symm
        _ = φ ⟨a, hap⟩ := by
              have := hΨ ⟨a, hap⟩
              simpa [incl] using this
        _ = 0 := hφ
    refine ⟨y, x - y, hy, ?_, by abel⟩
    intro b hb
    have hbp : (b : R) ∈ I ⊔ J := Submodule.mem_sup_right hb
    have hφ : φ ⟨b, hbp⟩ = b * x := by
      have := hφ_apply ⟨0, I.zero_mem⟩ ⟨b, hb⟩
      simpa using this
    calc
      b * (x - y) = b * x - b * y := by rw [mul_sub]
      _ = b * x - Ψ b := by rw [hΨ_apply]
      _ = b * x - φ ⟨b, hbp⟩ := by
            congr 1
            have := hΨ ⟨b, hbp⟩
            simpa [incl] using this
      _ = 0 := by rw [hφ, sub_self]
  · rintro ⟨y, z, hy, hz, hxz⟩ c hc
    rw [hxz, mul_add, hy c hc.1, hz c hc.2, add_zero]

end RightAnnihilator

end ModulesBook.Chapter8
