import Mathlib.Algebra.Module.Injective
import Mathlib.LinearAlgebra.Isomorphisms

/-!
# Chapter 8: Double annihilators

The left and right annihilators of elements and subsets of a ring, and the
double annihilator of a principal left ideal, from Section 30 of Chapter 8.
-/

namespace ModulesBook.Chapter8

section Principal

variable {R : Type*} [Ring R]

/-- The left annihilator in `R` of the element `x`. -/
def leftAnnihilatorSet (x : R) : Set R := {r : R | r * x = 0}

/-- The right annihilator in `R` of a subset `S`. -/
def rightAnnihilatorSet (S : Set R) : Set R := {y : R | ∀ a ∈ S, a * y = 0}

/-- Lemma 30.9(2), principal case: over a left self-injective ring, the right
annihilator of the left annihilator of `x` is `xR`. -/
theorem rightAnnihilator_leftAnnihilator_set [Module.Injective R R] (x : R) :
    rightAnnihilatorSet (leftAnnihilatorSet x) = {y : R | ∃ a : R, y = x * a} := by
  ext y
  constructor
  · intro hy
    -- The map `r ↦ r * x` has kernel the left annihilator of `x`.
    let π : R →ₗ[R] R :=
      { toFun := fun r => r * x
        map_add' := by
          intro r s
          rw [add_mul]
        map_smul' := by
          intro c r
          simp [smul_eq_mul, mul_assoc] }
    let f : R →ₗ[R] R :=
      { toFun := fun r => r * y
        map_add' := by
          intro r s
          rw [add_mul]
        map_smul' := by
          intro c r
          simp [smul_eq_mul, mul_assoc] }
    have hker : LinearMap.ker π ≤ LinearMap.ker f := by
      intro r hr
      rw [LinearMap.mem_ker] at hr ⊢
      exact hy r hr
    let g : (R ⧸ LinearMap.ker π) →ₗ[R] R :=
      (LinearMap.ker π).liftQ f hker
    let e : (R ⧸ LinearMap.ker π) ≃ₗ[R] LinearMap.range π :=
      π.quotKerEquivRange
    let θ : LinearMap.range π →ₗ[R] R :=
      g.comp e.symm.toLinearMap
    let incl : LinearMap.range π →ₗ[R] R := (LinearMap.range π).subtype
    have hincl : Function.Injective incl := Submodule.subtype_injective _
    -- Extend `θ` along the inclusion by injectivity of `R`.
    obtain ⟨Ψ, hΨ⟩ := Module.Injective.out incl hincl θ
    let a : R := Ψ 1
    have hΨ_apply : ∀ r : R, Ψ r = r * a := by
      intro r
      calc
        Ψ r = Ψ (r • (1 : R)) := by rw [smul_eq_mul, mul_one]
        _ = r • Ψ 1 := by rw [map_smul]
        _ = r * a := by rw [smul_eq_mul]
    have hx_mem : x ∈ LinearMap.range π := ⟨1, by simp [π]⟩
    have hq : e.symm ⟨x, hx_mem⟩ = Submodule.Quotient.mk (1 : R) := by
      apply e.injective
      rw [LinearEquiv.apply_symm_apply]
      apply Subtype.ext
      simp [e, LinearMap.quotKerEquivRange_apply_mk, π]
    have hθx : θ ⟨x, hx_mem⟩ = y := by
      have hg1 : g (Submodule.Quotient.mk (1 : R)) = y := by
        simp [g, f]
      calc
        θ ⟨x, hx_mem⟩ = g (e.symm ⟨x, hx_mem⟩) := rfl
        _ = g (Submodule.Quotient.mk (1 : R)) := by rw [hq]
        _ = y := hg1
    refine ⟨a, ?_⟩
    calc
      y = θ ⟨x, hx_mem⟩ := hθx.symm
      _ = Ψ (incl ⟨x, hx_mem⟩) := (hΨ ⟨x, hx_mem⟩).symm
      _ = Ψ x := rfl
      _ = x * a := hΨ_apply x
  · rintro ⟨a, rfl⟩ b hb
    rw [← mul_assoc, hb, zero_mul]

end Principal

end ModulesBook.Chapter8
