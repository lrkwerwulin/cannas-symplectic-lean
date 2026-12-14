import CannasHarness.Chapter30MarkedActualSignedClosedClockSmooth

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 600000

noncomputable section
namespace Cannas.ActualCoisotropicAffine
open Set
open scoped ContDiff Topology

local notation "I" => (Icc (0 : ℝ) 1)
local notation "J" => (Ioo (0 : ℝ) 1)

private def scalarField (z : ℝ × ℝ) : ℝ := z.1^2/32

private theorem scalar_smooth : ContDiff ℝ ∞ scalarField := by
  unfold scalarField
  fun_prop

private theorem scalar_ball_abs {q : ℝ} (hq : q ∈ Metric.closedBall (0:ℝ) 1) : |q| ≤ 1 := by
  simpa only [Metric.mem_closedBall,Real.dist_eq,sub_zero] using hq

private theorem scalar_picard_window : MarkedPicardBallWindow scalarField univ (0:ℝ) 1 := by
  refine ⟨by norm_num,subset_univ _,scalar_smooth.continuous.continuousOn,?_,?_⟩
  · intro q hq t _
    have ha := scalar_ball_abs hq
    have hb : |q|^2 ≤ 1 := by
      simpa only [pow_two,mul_one] using mul_le_mul ha ha (abs_nonneg q) zero_le_one
    change ‖q^2/32‖ ≤ (1:ℝ)/4
    rw [Real.norm_eq_abs,abs_div,abs_pow,abs_of_pos (by norm_num : (0:ℝ)<32)]
    exact (div_le_div_of_nonneg_right hb (by norm_num : (0:ℝ) ≤ 32)).trans (by norm_num)
  · intro t _ q hq w hw
    have hs : |q+w| ≤ 2 := (abs_add_le q w).trans
      (by linarith only [scalar_ball_abs hq,scalar_ball_abs hw])
    have he : scalarField (q,t)-scalarField (w,t) = (q-w)*(q+w)/32 := by
      unfold scalarField
      ring
    rw [he]
    simp only [Real.norm_eq_abs,abs_div,abs_mul,abs_of_pos (by norm_num : (0:ℝ)<32)]
    calc
      _ ≤ |q-w| * 2/32 :=
        div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hs (abs_nonneg _)) (by norm_num)
      _ ≤ (1/4:ℝ)*|q-w| := by nlinarith only [abs_nonneg (q-w)]

private theorem scalar_small : MarkedSpatialSmallWindow scalarField univ (0:ℝ) 1 := by
  refine ⟨isOpen_univ,scalar_smooth.contDiffOn,scalar_picard_window,?_⟩
  intro z hz
  have hNat := marked_spatial_variation_is_actual isOpen_univ scalar_smooth.contDiffOn
    (F := scalarField) (p := z.1) (t := z.2) (mem_univ _)
  have hP : HasDerivAt (fun q : ℝ => q^2) ((2:ℝ)*z.1) z.1 := by
    simpa using (hasDerivAt_pow 2 z.1)
  have hExact : HasDerivAt (fun q => scalarField (q,z.2)) (z.1/16) z.1 := by
    have hp := hP.div_const 32
    have he : (2*z.1)/32 = z.1/16 := by ring
    rwa [he] at hp
  have hLift := hNat.unique hExact.hasFDerivAt
  rw [hLift,ContinuousLinearMap.norm_toSpanSingleton,Real.norm_eq_abs,abs_div,
    abs_of_pos (by norm_num : (0:ℝ)<16)]
  exact (div_le_div_of_nonneg_right (scalar_ball_abs hz.1) (by norm_num : (0:ℝ) ≤ 16)).trans (by norm_num)

private def spatialEntry : Set ℝ := Metric.ball (0:ℝ) (1/2)

private theorem sample_mem : (1/4:ℝ) ∈ spatialEntry := by
  change dist (1/4:ℝ) 0 < 1/2
  rw [Real.dist_eq]
  norm_num

private theorem nonlinear_sample_moves :
    ¬ EqOn (markedPicardLimit scalarField (1/4:ℝ)) (fun _ => (1/4:ℝ)) I := by
  intro h
  have hB : (1/4:ℝ) ∈ Metric.closedBall (0:ℝ) (1/2) := Metric.ball_subset_closedBall sample_mem
  obtain ⟨hStart,_,hODE⟩ := scalar_small.picard.limit_solves_unit hB
  have hz : (0:ℝ) ∈ I := by norm_num
  have hD : HasDerivWithinAt (markedPicardLimit scalarField (1/4:ℝ))
      (scalarField ((1/4:ℝ),0)) I (0:ℝ) := by
    have hh := hODE 0 hz
    rwa [hStart] at hh
  have hC : HasDerivWithinAt (fun _ : ℝ => (1/4:ℝ)) (scalarField ((1/4:ℝ),0)) I (0:ℝ) :=
    hD.congr_of_mem (fun _ ht => (h ht).symm) hz
  have hZero : HasDerivWithinAt (fun _ : ℝ => (1/4:ℝ)) 0 I (0:ℝ) :=
    hasDerivWithinAt_const _ _ _
  have hU := uniqueDiffOn_Icc_zero_one 0 hz
  have contra := (hC.derivWithin hU).symm.trans (hZero.derivWithin hU)
  norm_num [scalarField] at contra

-- The genuine, nonconstant selected solution of an actually nonlinear
-- field, not a supplied smooth path or an affine triviality.
example :
    MarkedSelectedClosedClockSmooth scalarField spatialEntry ∧
      ¬ EqOn (markedPicardLimit scalarField (1/4:ℝ)) (fun _ => (1/4:ℝ)) I :=
  ⟨scalar_small.selected_closed_clock_smooth_on_open_entry Metric.isOpen_ball Metric.ball_subset_closedBall,
    nonlinear_sample_moves⟩

-- Three different regularity statements on the same actual evaluation:
-- closed-clock within, unrestricted joint interior, and spatial at time 1.
example :
    ContDiffWithinAt ℝ ∞ (markedSelectedClockEvaluation scalarField)
        (spatialEntry ×ˢ I) ((1/4:ℝ),1) ∧
      ContDiffAt ℝ ∞ (markedSelectedClockEvaluation scalarField) ((1/4:ℝ),1/2) ∧
      ContDiffAt ℝ ∞ (fun p => markedPicardLimit scalarField p 1) (1/4:ℝ) := by
  have h := scalar_small.selected_closed_clock_smooth_on_open_entry (S := spatialEntry)
    Metric.isOpen_ball Metric.ball_subset_closedBall
  have h₁ : (1:ℝ) ∈ I := by norm_num
  have hHalf : (1/2:ℝ) ∈ J := by norm_num
  exact ⟨h.closedClock _ ⟨sample_mem,h₁⟩,h.interior _ ⟨sample_mem,hHalf⟩,h.fixedClock 1 h₁ _ sample_mem⟩

-- Literal identification in the same coefficient and solution, with no
-- existential choice of a new variational operator.
example :
    markedSelectedVariationalOperator scalarField (1/4:ℝ) 1-ContinuousLinearMap.id ℝ ℝ =
      markedParametricForcedLinearSolution (markedSelectedShiftCoefficient scalarField)
        (markedSelectedClockCoefficient scalarField) ((1/4:ℝ),1) := by
  have hB : spatialEntry ⊆ Metric.closedBall (0:ℝ) ((1:ℝ)/2) := Metric.ball_subset_closedBall
  have hz : ((1/4:ℝ),(1:ℝ)) ∈ spatialEntry ×ˢ I := ⟨sample_mem,by norm_num⟩
  exact MarkedSpatialSmallWindow.selected_variation_sub_id_eq_actual_forced
    (F := scalarField) (D := (univ : Set (ℝ × ℝ))) (c := (0:ℝ)) (r := (1:ℝ))
    (S := spatialEntry) (z := ((1/4:ℝ),1)) scalar_small hB hz

#print axioms MarkedSpatialSmallWindow.selected_clock_coefficient_contDiffOn_of
#print axioms MarkedSpatialSmallWindow.selected_shift_data
#print axioms MarkedSpatialSmallWindow.selected_variation_sub_id_eq_actual_forced
#print axioms MarkedSpatialSmallWindow.selected_variation_contDiffOn_nat_of_coefficient
#print axioms MarkedSpatialSmallWindow.selected_clock_contDiffOn_nat_on_open_entry
#print axioms MarkedSpatialSmallWindow.selected_clock_contDiffOn_infty_on_open_entry
#print axioms MarkedSpatialSmallWindow.selected_clock_contDiffAt_interior
#print axioms MarkedSpatialSmallWindow.selected_fixed_clock_contDiffAt_infty
#print axioms exists_actual_marked_closed_clock_gamma_smooth
end Cannas.ActualCoisotropicAffine
