import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.LinearAlgebra.BilinearMap
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! The actual quadratic witness and compact minimization in Homework 15 (5)/(8). -/
set_option autoImplicit false
set_option warningAsError true
noncomputable section
open Set
open scoped ContDiff

namespace CannasHarness.Legendre.Ch20

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
local notation "D" => (V →L[ℝ] ℝ)
local notation "Bilin" => (V →ₗ[ℝ] V →ₗ[ℝ] ℝ)

/-- A real quadratic form is expressed by the diagonal of its bilinear form. -/
def HW15BookQuadraticGrowth (F : V → ℝ) : Prop :=
  ∃ (B : Bilin) (K : ℝ), (∀ x : V, x ≠ 0 → 0 < B x x) ∧
    ∀ x : V, B x x - K ≤ F x

theorem hw15_book_growth_iff_symmetric_bilinear_witness (F : V → ℝ) :
    HW15BookQuadraticGrowth F ↔ ∃ (B : Bilin) (K : ℝ),
      (∀ x y : V, B x y = B y x) ∧
      (∀ x : V, x ≠ 0 → 0 < B x x) ∧ (∀ x : V, B x x - K ≤ F x) := by
  constructor
  · rintro ⟨B,K,hB,hG⟩
    let S : Bilin := (1 / 2 : ℝ) • (B + B.flip)
    have hS (x y : V) : S x y = (1 / 2 : ℝ) * (B x y + B y x) := by
      simp only [S,LinearMap.smul_apply,LinearMap.add_apply,LinearMap.flip_apply,smul_eq_mul]
    have hdiag (x : V) : S x x = B x x := by rw [hS]; ring
    refine ⟨S,K,?_,?_,?_⟩
    · intro x y
      rw [hS,hS,add_comm]
    · intro x hx
      exact (hdiag x).symm ▸ hB x hx
    · intro x
      rw [hdiag]
      exact hG x
  · rintro ⟨B,K,_,hB,hG⟩
    exact ⟨B,K,hB,hG⟩

theorem hw15_actual_minimum_has_original_gradient {F : V → ℝ}
    (hF : Differentiable ℝ F) {ℓ : D} {p : V}
    (hmin : ∀ x : V, F p - ℓ p ≤ F x - ℓ x) : fderiv ℝ F p = ℓ := by
  have hm : IsLocalMin (fun x : V => F x - ℓ x) p := Filter.Eventually.of_forall hmin
  exact sub_eq_zero.mp (hm.hasFDerivAt_eq_zero ((hF p).hasFDerivAt.sub ℓ.hasFDerivAt))

variable [FiniteDimensional ℝ V]

theorem hw15_quadratic_diagonal_continuous (B : Bilin) : Continuous (fun x : V => B x x) := by
  let J : (V →ₗ[ℝ] ℝ) ≃ₗ[ℝ] D := LinearMap.toContinuousLinearMap
  let L : V →L[ℝ] D := LinearMap.toContinuousLinearMap (J.toLinearMap.comp B)
  have h : Continuous (fun x : V => (L x) x) :=
    L.continuous.clm_apply continuous_id
  simpa only [L, J, LinearMap.coe_toContinuousLinearMap', LinearMap.comp_apply,
    LinearEquiv.coe_coe] using h

theorem hw15_positive_quad_uniform_norm_bound (B : Bilin)
    (hB : ∀ x : V, x ≠ 0 → 0 < B x x) :
    ∃ c > (0 : ℝ), ∀ x : V, c * ‖x‖ ^ 2 ≤ B x x := by
  have unit (v : V) (hv : v ≠ 0) :
      ‖‖v‖⁻¹ • v‖ = 1 := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr (norm_nonneg _)),
      inv_mul_cancel₀ (norm_ne_zero_iff.mpr hv)]
  by_cases h : ∃ v : V, v ≠ 0
  · obtain ⟨v, hv⟩ := h
    have hne : (Metric.sphere (0 : V) 1).Nonempty :=
      ⟨‖v‖⁻¹ • v, mem_sphere_zero_iff_norm.mpr (unit v hv)⟩
    obtain ⟨u, hu, hm⟩ := (isCompact_sphere (0 : V) 1).exists_isMinOn hne
      (hw15_quadratic_diagonal_continuous B).continuousOn
    have hu0 : u ≠ 0 := by
      intro H
      have := mem_sphere_zero_iff_norm.mp hu
      simp [H] at this
    refine ⟨B u u, hB u hu0, ?_⟩
    intro x
    by_cases hx : x = 0
    · simp [hx]
    let y : V := ‖x‖⁻¹ • x
    have hy : y ∈ Metric.sphere (0 : V) 1 :=
      mem_sphere_zero_iff_norm.mpr (unit x hx)
    have hxrep : ‖x‖ • y = x := by
      dsimp [y]
      rw [smul_smul, mul_inv_cancel₀ (norm_ne_zero_iff.mpr hx), one_smul]
    calc
      B u u * ‖x‖ ^ 2 ≤ B y y * ‖x‖ ^ 2 :=
        mul_le_mul_of_nonneg_right (hm hy) (sq_nonneg _)
      _ = B (‖x‖ • y) (‖x‖ • y) := by
        simp only [map_smul, LinearMap.smul_apply, smul_eq_mul]
        ring
      _ = B x x := by rw [hxrep]
  · refine ⟨1, by norm_num, ?_⟩
    intro x
    have hx : x = 0 := by
      by_contra hn
      exact h ⟨x, hn⟩
    simp [hx]

theorem hw15_quadratic_growth_attains_linear_perturbation {F : V → ℝ}
    (hF : Continuous F) (hG : HW15BookQuadraticGrowth F) (ℓ : D) :
    ∃ p : V, ∀ x : V, F p - ℓ p ≤ F x - ℓ x := by
  obtain ⟨B, K, hB, hG⟩ := hG
  obtain ⟨c, hc, hC⟩ := hw15_positive_quad_uniform_norm_bound B hB
  let a : ℝ := ‖ℓ‖ + |K| + |F 0| + 1
  let R : ℝ := max 1 (a / c)
  let f := fun x : V => F x - ℓ x
  have hR : 0 ≤ R := zero_le_one.trans (le_max_left _ _)
  have h0 : (0 : V) ∈ Metric.closedBall 0 R := Metric.mem_closedBall_self hR
  have hn : (Metric.closedBall (0 : V) R).Nonempty := ⟨0, h0⟩
  obtain ⟨p, _hp, hm⟩ := (isCompact_closedBall (0 : V) R).exists_isMinOn hn
    (hF.sub ℓ.continuous).continuousOn
  refine ⟨p, fun x => ?_⟩
  by_cases hx : x ∈ Metric.closedBall (0 : V) R
  · exact hm hx
  have hRx : R ≤ ‖x‖ := (lt_of_not_ge fun h => hx (mem_closedBall_zero_iff.mpr h)).le
  have hx1 : 1 ≤ ‖x‖ := (le_max_left _ _).trans hRx
  have hdiv : a / c ≤ ‖x‖ := (le_max_right _ _).trans hRx
  have hac : a ≤ ‖x‖ * c := (div_le_iff₀ hc).mp hdiv
  have hm1 := mul_le_mul_of_nonneg_right hac (norm_nonneg x)
  have hm2 := mul_le_mul_of_nonneg_left hx1
    (show 0 ≤ |K| + |F 0| + 1 by positivity)
  have hop : ℓ x ≤ ‖ℓ‖ * ‖x‖ := (le_abs_self (ℓ x)).trans (ℓ.le_opNorm x)
  have hf0 : f 0 = F 0 := by simp [f]
  change f p ≤ f x
  refine (hm h0).trans ?_
  change f 0 ≤ f x
  rw [hf0]
  change F 0 ≤ F x - ℓ x
  dsimp only [a] at hm1
  nlinarith [hC x, hG x, le_abs_self K, le_abs_self (F 0)]

theorem hw15_legendre_global_surjective_of_quadratic {F : V → ℝ}
    (hF : Differentiable ℝ F) (hG : HW15BookQuadraticGrowth F) :
    Function.Surjective (fderiv ℝ F) := by
  intro ℓ
  obtain ⟨p, hp⟩ := hw15_quadratic_growth_attains_linear_perturbation hF.continuous hG ℓ
  exact ⟨p, hw15_actual_minimum_has_original_gradient hF hp⟩

#print axioms hw15_book_growth_iff_symmetric_bilinear_witness
#print axioms hw15_actual_minimum_has_original_gradient
#print axioms hw15_quadratic_diagonal_continuous
#print axioms hw15_positive_quad_uniform_norm_bound
#print axioms hw15_quadratic_growth_attains_linear_perturbation
#print axioms hw15_legendre_global_surjective_of_quadratic
end CannasHarness.Legendre.Ch20
