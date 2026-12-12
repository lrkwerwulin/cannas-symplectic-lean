import CannasHarness.Chapter19EulerLagrangeLinearCancellation
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 24000000
noncomputable section
open Set Filter Topology MeasureTheory Metric
open scoped ContDiff Interval
namespace CannasHarness.Variation.Ch19UniformHessianLocalMinimum
open Ch19ActualFirstVariation Ch19ActualVariationByParts Ch19ShortIntervalPoincare
open Ch19NativeHessianTaylorBound Ch19EulerLagrangeLinearCancellation
variable {A : Type*} [NormedAddCommGroup A] [NormedSpace ℝ A] [CompleteSpace A]

/-- An ACTUAL uniform native Hessian lower bound on a real phase tube,
not an action bound, Taylor remainder, stationary path or minimum witness. -/
def UniformPhaseHessianLower (F : A × A → ℝ) (γ : ℝ → A) (a b δ m C : ℝ) : Prop :=
  ∀ t ∈ Icc a b, ∀ z ∈ ball (phase γ a b t) δ, ∀ u v : A,
    m * ‖v‖ ^ 2 - C * ‖u‖ ^ 2 ≤ (fderiv ℝ (fderiv ℝ F) z (u, v)) (u, v)

/-- A true native uniform-Hessian SHORT-TIME CRITERION implies the
ORIGINAL actual C1 local minimum over ALL original smooth competitors.
The nonlinear remainder bound and L2 control are PROVED, not premises.
This is a criterion, not yet original19.3: deriving its uniform constants
from original pointwise Legendre positivity is a separate remaining step. -/
theorem uniform_native_hessian_local_minimum (U : Set A) (F : A × A → ℝ) (γ : ℝ → A) (a b δ m C : ℝ)
    (hab : a < b) (hU : IsOpen U) (hF : ContDiffOn ℝ ∞ F (U ×ˢ (univ : Set A)))
    (hγ : IsAdmissible U γ a b (γ a) (γ b)) (hEL : EulerLagrangeOn F γ a b)
    (hδ : 0 < δ) (_hm : 0 < m) (hC : 0 ≤ C) (hH : UniformPhaseHessianLower F γ a b δ m C)
    (hshort : C * (b - a) ^ 2 ≤ m) : IsLocallyMinimizing U F γ a b := by
  have hK : IsCompact (γ '' Icc a b) := isCompact_Icc.image_of_continuousOn hγ.1.continuousOn
  obtain ⟨r, hr, hthick⟩ := hK.exists_thickening_subset_open hU (by rintro _ ⟨t, ht, rfl⟩; exact hγ.2.1 ht)
  let ρ := min δ r
  have hρ : 0 < ρ := lt_min hδ hr
  refine ⟨ρ, hρ, ?_⟩
  intro η hη hclose
  let u := fun t : ℝ => η t - γ t
  let v := derivWithin u (Icc a b)
  let D := fun t : ℝ => fderiv ℝ F (phase γ a b t) (phase u a b t)
  have hu : ContDiffOn ℝ ∞ u (Icc a b) := hη.1.sub hγ.1
  have hua : u a = 0 := sub_eq_zero.mpr hη.2.2.1
  have hub : u b = 0 := sub_eq_zero.mpr hη.2.2.2
  have huc : IsEndpointVariationField u a b := ⟨hu, hua, hub⟩
  have hv : ContinuousOn v (Icc a b) := hu.continuousOn_derivWithin (uniqueDiffOn_Icc hab) (by simp)
  have hphaseu (t : ℝ) (ht : t ∈ Icc a b) : phase u a b t = phase η a b t - phase γ a b t := by
    apply Prod.ext
    · rfl
    · exact (((hη.1.differentiableOn (by simp)) t ht).hasDerivWithinAt.sub
        (((hγ.1.differentiableOn (by simp)) t ht).hasDerivWithinAt)).derivWithin (uniqueDiffOn_Icc hab t ht)
  have hpoint (t : ℝ) (ht : t ∈ Icc a b) :
      (m * ‖v t‖ ^ 2 - C * ‖u t‖ ^ 2) / 2 ≤ F (phase η a b t) - F (phase γ a b t) - D t := by
    let z := phase γ a b t
    let w := phase u a b t
    have hw : ‖w‖ < ρ := by
      change ‖phase u a b t‖ < ρ
      rw [hphaseu t ht]
      change max ‖η t - γ t‖ ‖derivWithin η (Icc a b) t - derivWithin γ (Icc a b) t‖ < ρ
      exact max_lt (hclose t ht).1 (hclose t ht).2
    have hb (s : ℝ) (hs : s ∈ Icc (0 : ℝ) 1) : z + s • w ∈ ball z δ := by
      rw [mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_of_nonneg hs.1]
      exact (mul_le_of_le_one_left (norm_nonneg w) hs.2).trans_lt (hw.trans_le (min_le_left _ _))
    have hsegment : MapsTo (fun s : ℝ => z + s • w) (Icc (0 : ℝ) 1) (U ×ˢ (univ : Set A)) := by
      intro s hs
      refine ⟨?_, mem_univ _⟩
      apply hthick
      apply mem_thickening_iff.mpr
      refine ⟨γ t, ⟨t, ht, rfl⟩, ?_⟩
      change dist (γ t + s • u t) (γ t) < r
      rw [dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_of_nonneg hs.1]
      exact (mul_le_of_le_one_left (norm_nonneg (u t)) hs.2).trans_lt ((hclose t ht).1.trans_le (min_le_right _ _))
    have hh (s : ℝ) (hs : s ∈ Icc (0 : ℝ) 1) :
        2 * ((m * ‖v t‖ ^ 2 - C * ‖u t‖ ^ 2) / 2) ≤ (fderiv ℝ (fderiv ℝ F) (z + s • w) w) w := by
      have h := hH t ht (z + s • w) (hb s hs) (u t) (v t)
      change m * ‖v t‖ ^ 2 - C * ‖u t‖ ^ 2 ≤ (fderiv ℝ (fderiv ℝ F) (z + s • w) w) w at h
      linarith
    have hTaylor := actual_hessian_taylor_lower_bound (U ×ˢ (univ : Set A)) F z w
      ((m * ‖v t‖ ^ 2 - C * ‖u t‖ ^ 2) / 2) (hU.prod isOpen_univ) hF hsegment hh
    have heq : z + w = phase η a b t := by dsimp [z, w]; rw [hphaseu t ht, add_sub_cancel]
    rw [heq] at hTaylor
    change F (phase γ a b t) + D t + (m * ‖v t‖ ^ 2 - C * ‖u t‖ ^ 2) / 2 ≤ F (phase η a b t) at hTaylor
    linarith
  have hDzero : (∫ t in a..b, D t) = 0 := eulerLagrange_linear_phase_integral_zero U F γ u a b hab hU hF hγ huc hEL
  have hP := phase_contDiffOn γ a b hab hγ.1
  have hPη := phase_contDiffOn η a b hab hη.1
  have hPu := phase_contDiffOn u a b hab hu
  have hgmap : MapsTo (phase γ a b) (Icc a b) (U ×ˢ (univ : Set A)) := fun _ ht => ⟨hγ.2.1 ht, mem_univ _⟩
  have hemap : MapsTo (phase η a b) (Icc a b) (U ×ˢ (univ : Set A)) := fun _ ht => ⟨hη.2.1 ht, mem_univ _⟩
  have hDcont : ContinuousOn D (Icc a b) := ((hF.continuousOn_fderiv_of_isOpen (hU.prod isOpen_univ) (by simp)).comp hP.continuousOn hgmap).clm_apply hPu.continuousOn
  have hgcont : ContinuousOn (fun t => F (phase γ a b t)) (Icc a b) := hF.continuousOn.comp hP.continuousOn hgmap
  have hecont : ContinuousOn (fun t => F (phase η a b t)) (Icc a b) := hF.continuousOn.comp hPη.continuousOn hemap
  have hiU : IntervalIntegrable (fun t => ‖u t‖ ^ 2) volume a b := (hu.continuousOn.norm.pow 2).intervalIntegrable_of_Icc hab.le
  have hiV : IntervalIntegrable (fun t => ‖v t‖ ^ 2) volume a b := (hv.norm.pow 2).intervalIntegrable_of_Icc hab.le
  have hiD : IntervalIntegrable D volume a b := hDcont.intervalIntegrable_of_Icc hab.le
  have hiG : IntervalIntegrable (fun t => F (phase γ a b t)) volume a b := hgcont.intervalIntegrable_of_Icc hab.le
  have hiE : IntervalIntegrable (fun t => F (phase η a b t)) volume a b := hecont.intervalIntegrable_of_Icc hab.le
  have hInt := intervalIntegral.integral_mono_on hab.le (((hiV.const_mul m).sub (hiU.const_mul C)).div_const 2) ((hiE.sub hiG).sub hiD) hpoint
  rw [intervalIntegral.integral_div, intervalIntegral.integral_sub (hiV.const_mul m) (hiU.const_mul C),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_sub (hiE.sub hiG) hiD, intervalIntegral.integral_sub hiE hiG, hDzero, sub_zero] at hInt
  have hpoincare := coarse_poincare u a b hab hu hua
  have hVnonneg : 0 ≤ ∫ t in a..b, ‖v t‖ ^ 2 := intervalIntegral.integral_nonneg hab.le (fun _ _ => sq_nonneg _)
  have hmul := mul_le_mul_of_nonneg_left hpoincare hC
  have hshortmul := mul_le_mul_of_nonneg_right hshort hVnonneg
  change action F γ a b ≤ action F η a b
  change (∫ t in a..b, F (phase γ a b t)) ≤ ∫ t in a..b, F (phase η a b t)
  change C * (∫ t in a..b, ‖u t‖ ^ 2) ≤ C * ((b - a) ^ 2 * (∫ t in a..b, ‖v t‖ ^ 2)) at hmul
  nlinarith

#print axioms uniform_native_hessian_local_minimum
end CannasHarness.Variation.Ch19UniformHessianLocalMinimum
