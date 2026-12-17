import Mathlib.Algebra.Module.Submodule.Basic
import Mathlib.Algebra.Module.Submodule.Ker
import Mathlib.Algebra.Module.Submodule.Map
import Mathlib.Algebra.Module.Submodule.Lattice
import Mathlib.LinearAlgebra.Projection
import Mathlib.LinearAlgebra.Span.Defs

/-!
# Chapter 2: Split maps and idempotents

Split epimorphisms and idempotent endomorphisms as direct sum
decompositions, from Sections 5 and 6 of Chapter 2.
-/

universe u v w

namespace ModulesBook.Chapter2

open Submodule

/-- Lemma 5.1: a split epimorphism gives a direct sum decomposition of the
domain into its kernel and the image of a section. -/
theorem split_epi_compl {R : Type u} [Ring R] {M N : Type u}
    [AddCommGroup M] [AddCommGroup N] [Module R M] [Module R N]
    (f : M →ₗ[R] N) (s : N →ₗ[R] M)
    (hfs : f.comp s = LinearMap.id) :
    IsCompl (LinearMap.ker f) (LinearMap.range s) := by
  have hfs' : ∀ y : N, f (s y) = y := by
    intro y
    have h := LinearMap.congr_fun hfs y
    simpa only [LinearMap.comp_apply, LinearMap.id_apply] using h
  constructor
  · rw [disjoint_iff_inf_le]
    intro x hx
    rcases hx with ⟨hxk, hxr⟩
    rcases hxr with ⟨y, rfl⟩
    -- A section lands in the kernel only at zero.
    have hzero : f (s y) = 0 := hxk
    rw [hfs' y] at hzero
    rw [hzero, map_zero]
    exact (Submodule.mem_bot R).2 rfl
  · rw [codisjoint_iff_le_sup]
    intro x _
    rw [Submodule.mem_sup']
    -- Write `x` as `(x - s (f x)) + s (f x)`.
    refine ⟨⟨x - s (f x), ?_⟩, ⟨s (f x), ⟨f x, rfl⟩⟩, ?_⟩
    · rw [LinearMap.mem_ker, LinearMap.map_sub, hfs' (f x), sub_self]
    · rw [sub_add_cancel]

/-- Lemma 5.6: the range and the kernel of an idempotent endomorphism are
complementary direct summands. -/
theorem idempotent_range_ker_compl {R : Type u} [Ring R] {M : Type u}
    [AddCommGroup M] [Module R M] (e : M →ₗ[R] M)
    (he : e.comp e = e) :
    IsCompl (LinearMap.range e) (LinearMap.ker e) := by
  have he' : ∀ x : M, e (e x) = e x := by
    intro x
    have h := LinearMap.congr_fun he x
    simpa only [LinearMap.comp_apply] using h
  constructor
  · rw [disjoint_iff_inf_le]
    intro x hx
    rcases hx with ⟨hxr, hxk⟩
    rcases hxr with ⟨y, rfl⟩
    have h0 : e (e y) = 0 := hxk
    rw [he' y] at h0
    rw [h0]
    exact (Submodule.mem_bot R).2 rfl
  · rw [codisjoint_iff_le_sup]
    intro x _
    rw [Submodule.mem_sup']
    -- Write `x` as `e x + (x - e x)`.
    refine ⟨⟨e x, ⟨x, rfl⟩⟩, ⟨x - e x, ?_⟩, ?_⟩
    · rw [LinearMap.mem_ker, LinearMap.map_sub, he' x, sub_self]
    · rw [add_sub_cancel]

/-- Corollary 6.20 for two summands: a complete pair of orthogonal
idempotent endomorphisms gives a direct sum decomposition of the module. -/
theorem orthogonal_idempotents_isCompl {R : Type u} [Ring R] {M : Type u}
    [AddCommGroup M] [Module R M] (e₁ e₂ : M →ₗ[R] M)
    (h1 : e₁.comp e₁ = e₁) (_h2 : e₂.comp e₂ = e₂)
    (h12 : e₁.comp e₂ = 0) (_h21 : e₂.comp e₁ = 0)
    (hsum : e₁ + e₂ = LinearMap.id) :
    IsCompl (LinearMap.range e₁) (LinearMap.range e₂) := by
  have h1' : ∀ x : M, e₁ (e₁ x) = e₁ x := by
    intro x
    have h := LinearMap.congr_fun h1 x
    simpa only [LinearMap.comp_apply] using h
  have h12' : ∀ x : M, e₁ (e₂ x) = 0 := by
    intro x
    have h := LinearMap.congr_fun h12 x
    simpa only [LinearMap.comp_apply, LinearMap.zero_apply] using h
  have hsum' : ∀ x : M, e₁ x + e₂ x = x := by
    intro x
    have h := LinearMap.congr_fun hsum x
    simpa only [LinearMap.add_apply, LinearMap.id_apply] using h
  constructor
  · rw [disjoint_iff_inf_le]
    intro x hx
    rcases hx with ⟨hx1, hx2⟩
    rcases hx1 with ⟨y, hy⟩
    rcases hx2 with ⟨z, hz⟩
    -- Orthogonality sends `e₁ y = e₁ (e₂ z)` to zero.
    have hzero : e₁ (e₂ z) = 0 := h12' z
    have hstep : e₁ y = 0 := by
      calc
        e₁ y = e₁ (e₁ y) := (h1' y).symm
        _ = e₁ (e₂ z) := by rw [hy, ← hz]
        _ = 0 := hzero
    have hx0 : x = 0 := by
      rw [← hy, hstep]
    rw [hx0]
    exact (Submodule.mem_bot R).2 rfl
  · rw [codisjoint_iff_le_sup]
    intro x _
    rw [Submodule.mem_sup']
    -- The sum identity writes `x` as `e₁ x + e₂ x`.
    refine ⟨⟨e₁ x, ⟨x, rfl⟩⟩, ⟨e₂ x, ⟨x, rfl⟩⟩, ?_⟩
    exact hsum' x

end ModulesBook.Chapter2
