import CannasHarness.HW23ActualChartMetricContraction

/-! Finite-dimensional continuity bridge for the literal ordinary-chart
metric pullback. Four real coefficients control the true operator norm
in the chosen orthonormal plane frame. No extension of local vector
fields or construction of a₀ metric is assumed. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 9000000
noncomputable section
open Set Filter Topology ChartedSpace
open scoped Manifold ContDiff

namespace CannasHarness.Smooth.HW23ActualChartMetricNorm
open CannasHarness.Smooth.HW23ActualChartMetricContraction

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  (e : E ≃ₗᵢ[ℝ] ℂ)
local notation "a₀" => e.symm (1 : ℂ)
local notation "a₁" => e.symm Complex.I

private theorem frame_decompose (v : E) :
    v = (e v).re • a₀ + (e v).im • a₁ := by
  apply e.injective
  rw [map_add,map_smul,map_smul,e.apply_symm_apply,e.apply_symm_apply,
    Complex.real_smul,Complex.real_smul,mul_one]
  exact (Complex.re_add_im (e v)).symm

private theorem frame_real_functional_bound (L : E →L[ℝ] ℝ) (v : E) :
    |L v| ≤ (|L a₀| + |L a₁|)*‖v‖ := by
  have hRe : |(e v).re| ≤ ‖v‖ := (Complex.abs_re_le_norm (e v)).trans_eq (e.norm_map v)
  have hIm : |(e v).im| ≤ ‖v‖ := (Complex.abs_im_le_norm (e v)).trans_eq (e.norm_map v)
  have hEq : L v = (e v).re * L a₀ + (e v).im * L a₁ := by
    have h := congrArg L (frame_decompose e v)
    simpa only [map_add,map_smul,smul_eq_mul] using h
  rw [hEq]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul,abs_mul]
  calc
    |(e v).re| * |L a₀| + |(e v).im| * |L a₁| ≤ ‖v‖ * |L a₀| + ‖v‖ * |L a₁| :=
      add_le_add (mul_le_mul_of_nonneg_right hRe (abs_nonneg _))
        (mul_le_mul_of_nonneg_right hIm (abs_nonneg _))
    _ = _ := by ring

/-- The actual operator norm of a₀ real bilinear form is bounded by the
sum of its four real entries in a₀ genuine orthonormal plane frame. -/
theorem actualPlaneBilinear_opNorm_le_four
    (T : E →L[ℝ] E →L[ℝ] ℝ) :
    ‖T‖ ≤ |T a₀ a₀| + |T a₀ a₁| + |T a₁ a₀| + |T a₁ a₁| := by
  let A := |T a₀ a₀| + |T a₀ a₁|
  let B := |T a₁ a₀| + |T a₁ a₁|
  have hA : 0 ≤ A := add_nonneg (abs_nonneg _) (abs_nonneg _)
  have hB : 0 ≤ B := add_nonneg (abs_nonneg _) (abs_nonneg _)
  have hC : |T a₀ a₀| + |T a₀ a₁| + |T a₁ a₀| + |T a₁ a₁| = A+B := by dsimp [A,B]; ring
  rw [hC]
  apply T.opNorm_le_bound₂ (add_nonneg hA hB)
  intro u v
  have hu₁ : |(e u).re| ≤ ‖u‖ := (Complex.abs_re_le_norm (e u)).trans_eq (e.norm_map u)
  have hu₂ : |(e u).im| ≤ ‖u‖ := (Complex.abs_im_le_norm (e u)).trans_eq (e.norm_map u)
  have hv₁ : |T a₀ v| ≤ A * ‖v‖ := frame_real_functional_bound e (T a₀) v
  have hv₂ : |T a₁ v| ≤ B * ‖v‖ := frame_real_functional_bound e (T a₁) v
  have hEq : T u v = (e u).re * T a₀ v + (e u).im * T a₁ v := by
    have h := congrArg (fun z : E => T z v) (frame_decompose e u)
    simpa only [map_add,map_smul,add_apply,smul_apply,smul_eq_mul] using h
  rw [Real.norm_eq_abs,hEq]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul,abs_mul]
  calc
    |(e u).re| * |T a₀ v| + |(e u).im| * |T a₁ v|
        ≤ ‖u‖ * (A * ‖v‖) + ‖u‖ * (B * ‖v‖) := by
      exact add_le_add
        (mul_le_mul hu₁ hv₁ (abs_nonneg _) (norm_nonneg _))
        (mul_le_mul hu₂ hv₂ (abs_nonneg _) (norm_nonneg _))
    _ = _ := by ring

variable {M : Type*} [TopologicalSpace M] [ChartedSpace E M]
  (p : M) (G : M → E →L[ℝ] E →L[ℝ] ℝ)
local notation "z₀" => extChartAt 𝓘(ℝ,E) p p
local notation "B" => ordinaryChartMetric p G

/-- Continuity of the four executed scalar evaluations of the actual
inverse-chart metric gives the precise real-valued operator-norm
continuity of the chart metric relative to its value at the center.
In particular local smooth coefficients imply this by their continuity. -/
theorem actualChartMetric_operatorNorm_from_four
    (h₁₁ : ContinuousAt (fun y : E => B y a₀ a₀) z₀)
    (h₁₂ : ContinuousAt (fun y : E => B y a₀ a₁) z₀)
    (h₂₁ : ContinuousAt (fun y : E => B y a₁ a₀) z₀)
    (h₂₂ : ContinuousAt (fun y : E => B y a₁ a₁) z₀) :
    ContinuousAt (fun y : E => ‖B y - B z₀‖) z₀ := by
  let f : E → ℝ := fun y => ‖B y - B z₀‖
  have hf₀ : f z₀ = 0 := by
    let T := B z₀
    have h0 : T-T = (0 : E →L[ℝ] E →L[ℝ] ℝ) := by
      apply ContinuousLinearMap.ext
      intro v
      apply ContinuousLinearMap.ext
      intro w
      simp only [sub_apply,zero_apply,sub_self]
    change ‖T-T‖ = 0
    exact (congrArg (fun L : E →L[ℝ] E →L[ℝ] ℝ => ‖L‖) h0).trans
      ContinuousLinearMap.opNorm_zero
  apply (Metric.continuousAt_iff (f := f) (a := z₀)).mpr
  intro ε hε
  let δe := ε / 4
  have hδe : 0 < δe := div_pos hε (by norm_num)
  have aux (v w : E) (hw : ContinuousAt (fun y : E => B y v w) z₀) :
      ∃ R > (0 : ℝ), ∀ ⦃y : E⦄, dist y z₀ < R →
        |B y v w - B z₀ v w| < δe := by
    obtain ⟨R,hR,hC⟩ := (Metric.continuousAt_iff (f := fun y : E => B y v w)
      (a := z₀)).mp hw δe hδe
    refine ⟨R,hR,?_⟩
    intro y hy
    simpa only [Real.dist_eq] using hC hy
  obtain ⟨R₁₁,hR₁₁,k₁₁⟩ := aux a₀ a₀ h₁₁
  obtain ⟨R₁₂,hR₁₂,k₁₂⟩ := aux a₀ a₁ h₁₂
  obtain ⟨R₂₁,hR₂₁,k₂₁⟩ := aux a₁ a₀ h₂₁
  obtain ⟨R₂₂,hR₂₂,k₂₂⟩ := aux a₁ a₁ h₂₂
  refine ⟨min (min R₁₁ R₁₂) (min R₂₁ R₂₂),lt_min (lt_min hR₁₁ hR₁₂) (lt_min hR₂₁ hR₂₂),?_⟩
  intro y hy
  have hLower : dist y z₀ < min R₁₁ R₁₂ := hy.trans_le (min_le_left _ _)
  have hUpper : dist y z₀ < min R₂₁ R₂₂ := hy.trans_le (min_le_right _ _)
  have r₁₁ := k₁₁ (hLower.trans_le (min_le_left _ _))
  have r₁₂ := k₁₂ (hLower.trans_le (min_le_right _ _))
  have r₂₁ := k₂₁ (hUpper.trans_le (min_le_left _ _))
  have r₂₂ := k₂₂ (hUpper.trans_le (min_le_right _ _))
  have hB := actualPlaneBilinear_opNorm_le_four e (B y - B z₀)
  simp only [sub_apply] at hB
  rw [hf₀,Real.dist_eq,sub_zero,abs_of_nonneg (norm_nonneg (B y - B z₀))]
  change ‖B y - B z₀‖ < ε
  have hδeq : δe = ε/4 := rfl
  rw [hδeq] at r₁₁ r₁₂ r₂₁ r₂₂
  linarith only [hB,r₁₁,r₁₂,r₂₁,r₂₂]

include e in
theorem actualChartMetric_operatorNorm_from_local_smooth
    (smoothEval : ∀ u v : E, ContDiffAt ℝ ∞
      (fun y : E => B y u v) z₀) :
    ContinuousAt (fun y : E => ‖B y - B z₀‖) z₀ :=
  actualChartMetric_operatorNorm_from_four e p G
    (smoothEval a₀ a₀).continuousAt (smoothEval a₀ a₁).continuousAt
    (smoothEval a₁ a₀).continuousAt (smoothEval a₁ a₁).continuousAt

#print axioms actualPlaneBilinear_opNorm_le_four
#print axioms actualChartMetric_operatorNorm_from_four
#print axioms actualChartMetric_operatorNorm_from_local_smooth
end CannasHarness.Smooth.HW23ActualChartMetricNorm
