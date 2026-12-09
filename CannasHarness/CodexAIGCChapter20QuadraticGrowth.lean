import CannasHarness.CodexAIGCChapter20LinearPerturb
import Mathlib.LinearAlgebra.QuadraticForm.Basic
import Mathlib.Analysis.Normed.Group.Bounded

/-! # Quadratic growth and the stability set
Cannas da Silva §20.2 PDF 130:b004 (printed p. 122), using the exact
criterion specified by Homework 15 item 5, PDF 134:b005. We prove
the stability set assertion; global inverse smoothness is not claimed. -/
set_option autoImplicit false
set_option warningAsError true
noncomputable section
open Filter Set Metric
open scoped ContDiff Topology

namespace CannasHarness.Legendre.Ch20

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]

/-- The book's sufficient condition: a positive quadratic lower bound. -/
def HasQuadraticGrowth (F : V → ℝ) : Prop :=
  ∃ (Q : QuadraticForm ℝ V) (K : ℝ), Q.PosDef ∧ ∀ x : V, Q x - K ≤ F x

private theorem quadratic_continuous (Q : QuadraticForm ℝ V) : Continuous Q := by
  let B := QuadraticMap.associatedHom ℝ Q
  let B' : V →L[ℝ] (V →L[ℝ] ℝ) :=
    (LinearMap.toContinuousLinearMap.toLinearMap.comp B).toContinuousLinearMap
  have hc : Continuous (fun x : V ↦ B' x x) := B'.continuous.clm_apply continuous_id
  have he : (fun x : V ↦ B' x x) = Q := by
    funext x
    exact QuadraticMap.associated_eq_self_apply ℝ Q x
  rwa [he] at hc

private theorem quadratic_lower_bound (Q : QuadraticForm ℝ V) (hQ : Q.PosDef) :
    ∃ c : ℝ, 0 < c ∧ ∀ x : V, c * ‖x‖ ^ 2 ≤ Q x := by
  by_cases hs : (sphere (0 : V) 1).Nonempty
  · obtain ⟨y, hy, hmin⟩ := (isCompact_sphere (0 : V) 1).exists_isMinOn hs
      (quadratic_continuous Q).continuousOn
    have hyne : y ≠ 0 := by
      intro hz
      simp [hz] at hy
    refine ⟨Q y, hQ y hyne, fun x ↦ ?_⟩
    by_cases hx : x = 0
    · simp [hx]
    · have hr : 0 < ‖x‖ := norm_pos_iff.mpr hx
      let u : V := ‖x‖⁻¹ • x
      have hu : u ∈ sphere (0 : V) 1 := by
        rw [mem_sphere_zero_iff_norm]
        dsimp [u]
        rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hr), inv_mul_cancel₀ hr.ne']
      have h := hmin hu
      have hux : ‖x‖ • u = x := by simp [u, smul_smul, hr.ne']
      calc
        Q y * ‖x‖ ^ 2 ≤ Q u * ‖x‖ ^ 2 := mul_le_mul_of_nonneg_right h (sq_nonneg _)
        _ = Q (‖x‖ • u) := by rw [Q.map_smul ‖x‖ u, smul_eq_mul]; ring
        _ = Q x := by rw [hux]
  · refine ⟨1, zero_lt_one, fun x ↦ ?_⟩
    have hx : x = 0 := by
      by_contra hx
      have hr : 0 < ‖x‖ := norm_pos_iff.mpr hx
      apply hs
      refine ⟨‖x‖⁻¹ • x, ?_⟩
      rw [mem_sphere_zero_iff_norm, norm_smul, Real.norm_eq_abs,
        abs_of_pos (inv_pos.mpr hr), inv_mul_cancel₀ hr.ne']
    simp [hx]

/-- The sufficient condition cited in the text really makes every
continuous linear perturbation stable. -/
theorem stabilitySet_eq_univ_of_quadraticGrowth (F : V → ℝ)
    (hF : HessianPositive F) (hg : HasQuadraticGrowth F) :
    stabilitySet F = univ := by
  obtain ⟨Q, K, hQ, hFK⟩ := hg
  obtain ⟨c, hc, hcQ⟩ := quadratic_lower_bound Q hQ
  apply eq_univ_of_forall
  intro ell
  refine ⟨(hessianPositive_linearPerturbation_iff F ell).mpr hF, ?_⟩
  apply Filter.tendsto_atTop.mpr
  intro b
  have hlim : Tendsto (fun x : V ↦ ‖x‖) (cocompact V) atTop := tendsto_norm_cocompact_atTop
  have hEvent := (Filter.tendsto_atTop.mp hlim) (max ((‖ell‖ + 1) / c) (b + K))
  filter_upwards [hEvent] with x hx
  have hx₁ := (le_max_left ((‖ell‖ + 1) / c) (b + K)).trans hx
  have hx₂ := (le_max_right ((‖ell‖ + 1) / c) (b + K)).trans hx
  have hs : 0 ≤ c * ‖x‖ - ‖ell‖ - 1 := by
    have hh := (div_le_iff₀ hc).mp hx₁
    nlinarith
  have he : ell x ≤ ‖ell‖ * ‖x‖ := (le_abs_self (ell x)).trans (ell.le_opNorm x)
  have hmul := mul_nonneg hs (norm_nonneg x)
  have hq := hcQ x
  have hf := hFK x
  nlinarith

#print axioms HasQuadraticGrowth
#print axioms stabilitySet_eq_univ_of_quadraticGrowth
end CannasHarness.Legendre.Ch20
