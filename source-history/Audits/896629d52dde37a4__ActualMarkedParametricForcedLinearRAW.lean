import CannasHarness.Chapter30MarkedSmoothParametricForcedLinear

set_option autoImplicit false
set_option warningAsError true
set_option synthInstance.maxSize 512
set_option maxHeartbeats 710000

noncomputable section
namespace Cannas.ActualCoisotropicAffine
open Set Filter
open scoped ContDiff Topology

local notation "I" => (Icc (0 : ℝ) 1)
private def space : Set ℝ := Ioo (-1) 1
local notation "Clock" => Set.prod space I

private def coeff (z : ℝ × ℝ) : ℝ →L[ℝ] ℝ :=
  (z.1/8) • ContinuousLinearMap.id ℝ ℝ

private def force (z : ℝ × ℝ) : ℝ := z.1^2-(z.1/8)*(z.1^2*z.2)

private theorem coeff_smooth : ContDiff ℝ ∞ coeff := by
  have hs : ContDiff ℝ ∞ (fun z : ℝ × ℝ => z.1/8) := by fun_prop
  exact hs.smul contDiff_const

private theorem force_smooth : ContDiff ℝ ∞ force := by
  unfold force
  fun_prop

private theorem actual_small (z : ℝ × ℝ) (hz : z ∈ Clock) : ‖coeff z‖ ≤ (1/8:ℝ) := by
  have hp : -1 < z.1 ∧ z.1 < 1 := hz.1
  have ha : |z.1| ≤ 1 := abs_le.2 ⟨hp.1.le,hp.2.le⟩
  rw [coeff,norm_smul,Real.norm_eq_abs,ContinuousLinearMap.norm_id,mul_one,
    abs_div,abs_of_pos (by norm_num : (0:ℝ) < 8)]
  exact (div_le_div_iff_of_pos_right (by norm_num)).2 ha

private theorem data : MarkedParametricForcedLinearData space coeff force :=
  ⟨coeff_smooth.continuous.continuousOn,force_smooth.continuous.continuousOn,actual_small⟩

private theorem literal_solution {p : ℝ} (hp : p ∈ space) {t : ℝ} (ht : t ∈ I) :
    markedParametricForcedLinearSolution coeff force (p,t) = p^2*t := by
  have h0 : (fun s : ℝ => p^2*s) 0 = 0 := mul_zero _
  have hD (s : ℝ) (_ : s ∈ I) :
      HasDerivWithinAt (fun r : ℝ => p^2*r) (coeff (p,s) (p^2*s)+force (p,s)) I s := by
    have he : coeff (p,s) (p^2*s)+force (p,s) = p^2 := by
      change (p/8)*(p^2*s)+(p^2-(p/8)*(p^2*s)) = _
      ring
    rw [he]
    simpa using ((hasDerivAt_id s).const_mul (p^2)).hasDerivWithinAt (s := I)
  exact (data.unique_actual_curve hp h0 hD ht).symm

-- Both the actual coefficient and the forcing move with the parameter.
-- The verified native solver has the stated nonconstant output.
example :
    ContDiffOn ℝ ∞ (markedParametricForcedLinearSolution coeff force) Clock ∧
    ∀ p ∈ space, ∀ t ∈ I, markedParametricForcedLinearSolution coeff force (p,t) = p^2*t := by
  exact ⟨marked_parametric_forced_linear_contDiffOn_infty isOpen_Ioo
    coeff_smooth.contDiffOn force_smooth.contDiffOn actual_small,fun _ hp _ ht => literal_solution hp ht⟩

-- The candidate is the actual nonzero derivative of the original
-- selected solution at the terminal time, not merely a formal ODE.
example :
    markedParametricForcedLinearJacobian coeff force
      (markedClosedClockSpatialDerivative space coeff) (markedClosedClockSpatialDerivative space force)
      ((1/4:ℝ),1) 1 = (1/2:ℝ) := by
  let p : ℝ := 1/4
  let A' := markedClosedClockSpatialDerivative space coeff
  let H' := markedClosedClockSpatialDerivative space force
  have hP : p ∈ space := by norm_num [p,space]
  have hT : (1:ℝ) ∈ I := by norm_num
  have hA1 : ContDiffOn ℝ 1 coeff Clock := (coeff_smooth.of_le (by simp)).contDiffOn
  have hH1 : ContDiffOn ℝ 1 force Clock := (force_smooth.of_le (by simp)).contDiffOn
  have hDA : ContDiffOn ℝ 0 A' Clock :=
    marked_closed_clock_spatial_derivative_contDiffOn isOpen_Ioo hA1
  have hDH : ContDiffOn ℝ 0 H' Clock :=
    marked_closed_clock_spatial_derivative_contDiffOn isOpen_Ioo hH1
  have hV := data.held_clock_hasFDerivAt isOpen_Ioo hDA.continuousOn hDH.continuousOn
    (fun _ hq _ ht => marked_closed_clock_spatial_derivative_is_actual isOpen_Ioo hA1 hq ht)
    (fun _ hq _ ht => marked_closed_clock_spatial_derivative_is_actual isOpen_Ioo hH1 hq ht) hP hT
  have hNear : ∀ᶠ q : ℝ in nhds p, q ∈ space := isOpen_Ioo.mem_nhds hP
  have hEq : (fun q : ℝ => q^2) =ᶠ[nhds p] (fun q => markedParametricForcedLinearSolution coeff force (q,1)) :=
    hNear.mono fun q hq => by
      change q^2 = markedParametricForcedLinearSolution coeff force (q,1)
      rw [literal_solution hq hT,mul_one]
  have hD : HasDerivAt (fun q : ℝ => q^2) (1/2:ℝ) p := by
    have he : (2:ℝ)*p = 1/2 := by norm_num [p]
    rw [← he]
    simpa using (hasDerivAt_pow 2 p)
  exact hV.hasDerivAt.unique (hD.congr_of_eventuallyEq hEq.symm)

-- A fixed terminal spatial map is smooth on the original open parameter set.
example : ContDiffOn ℝ ∞ (fun p => markedParametricForcedLinearSolution coeff force (p,1)) space :=
  marked_parametric_forced_linear_fixed_clock_contDiffOn isOpen_Ioo
    coeff_smooth.contDiffOn force_smooth.contDiffOn actual_small (by norm_num)

#print axioms MarkedParametricForcedLinearData.actual_curve
#print axioms MarkedParametricForcedLinearData.unique_actual_curve
#print axioms MarkedParametricForcedLinearData.clock_solution_comparison
#print axioms MarkedParametricForcedLinearData.joint_continuousOn
#print axioms MarkedParametricForcedLinearData.derivative_data
#print axioms MarkedParametricForcedLinearData.applied_jacobian_clock_ode
#print axioms MarkedParametricForcedLinearData.residual_absorption
#print axioms MarkedParametricForcedLinearData.jacobian_uniform_remainder
#print axioms MarkedParametricForcedLinearData.held_clock_hasFDerivAt
#print axioms MarkedParametricForcedLinearData.joint_hasFDerivWithinAt
#print axioms marked_parametric_forced_linear_contDiffOn_nat
#print axioms marked_parametric_forced_linear_contDiffOn_infty
#print axioms marked_parametric_forced_linear_fixed_clock_contDiffOn
end Cannas.ActualCoisotropicAffine
