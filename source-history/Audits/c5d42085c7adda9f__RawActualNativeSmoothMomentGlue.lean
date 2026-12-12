import CannasHarness.Chapter28ActualGlobalSmoothMultiplicativeMomentGlue
set_option autoImplicit false
set_option warningAsError true
set_option quotPrecheck false
noncomputable section
open Set Function Topology
open scoped ContDiff Manifold BigOperators
open CannasHarness.Chapter29StandardCircleProductManifold
open CannasHarness.Chapter28ActualRelativeWeightedPhaseNormalization
open CannasHarness.Chapter28ActualNativeSmoothMomentPhaseGauge
open CannasHarness.Chapter28ActualMomentOpenCoverHomeomorphismGlue
open CannasHarness.Chapter28ActualGlobalSmoothMultiplicativeMomentGlue

namespace RawActualNativeSmoothMomentGlue

theorem normalize_actual_positive_real :
    actualComplexNormalizeToCircle (2:ℂ)=1 := by
  apply Circle.ext
  rw [actualComplexNormalizeToCircle_coe _ (by norm_num),Circle.coe_one]
  change (↑(2:ℝ):ℂ) / (↑‖(↑(2:ℝ):ℂ)‖:ℂ) = 1
  rw [Complex.norm_of_nonneg (by norm_num : (0:ℝ) ≤ 2)]
  norm_num

example (r : Circle) (z : ℂ) (hz : z≠0) :
    actualComplexNormalizeToCircle ((r:ℂ)*z)=r*actualComplexNormalizeToCircle z :=
  actualComplexNormalizeToCircle_unit_mul r z hz

example (w : Fin 3→ℝ) (u : Fin 3→ℂ) (z : Circle)
    (hw : ∀ a,0≤w a) (hOne : ∑ a,w a=1)
    (hNear : ∀ a,w a≠0→‖u a-(z:ℂ)‖≤(1/2:ℝ)) :
    (∑ a,w a•u a)≠0 :=
  actualFiniteComplexAverage_ne_zero w u z hw hOne hNear

/-- An actual open native parameter chart can map to the boundary point
of the closed base, and the relative phase pulls back smoothly without
an extension on the other side of that boundary. -/
theorem native_pullback_at_real_wall
    (τ : ℝ→Fin 1→Circle) (hτ : ∀ k,ContDiffOn ℝ ∞ (fun x=>(τ x k:ℂ)) (Icc 0 1)) :
    letI := standardCircleProductChartedSpace (Fin 1)
    ContMDiff 𝓘(ℝ,ℝ) 𝓘(ℝ,CircleProductModel (Fin 1)) ∞
      (fun _ : actualNativeMomentOpen (fun _ : ℝ=>(0:ℝ)) continuous_const (univ:Set ℝ) isOpen_univ=>τ 0) := by
  exact actualRelativeCircleProductPhase_native_moment_pullback 𝓘(ℝ,ℝ)
    (fun _ : ℝ=>(0:ℝ)) contMDiff_const (Icc 0 1) univ isOpen_univ
    (fun _=>by norm_num) τ (fun k=>by simpa only [inter_univ] using hτ k)

end RawActualNativeSmoothMomentGlue

#print axioms CannasHarness.Chapter28ActualFiniteRelativePhaseSampling.exists_finite_actual_relative_phase_sampling
#print axioms CannasHarness.Chapter28ActualGlobalSmoothMultiplicativeMomentGlue.actualMomentOpenComparisons_glue_native_diffeomorph
#print axioms CannasHarness.Chapter28ActualGlobalSmoothMultiplicativeMomentGlue.exists_actual_global_native_moment_diffeomorphism_from_phase_cocycle
#print axioms CannasHarness.Chapter28ActualNativeSmoothMomentPhaseGauge.actualNativeMomentOpen
#print axioms CannasHarness.Chapter28ActualNativeSmoothMomentPhaseGauge.actualRelativeCircleProductPhase_continuousOn
#print axioms CannasHarness.Chapter28ActualNativeSmoothMomentPhaseGauge.actualRelativeCircleProductPhase_native_moment_pullback
#print axioms CannasHarness.Chapter28ActualNativeSmoothMomentPhaseGauge.actualNativeRelativeMomentTargetGauge_smooth
#print axioms CannasHarness.Chapter28ActualRelativeSmoothPhaseCoboundary.exists_actual_smooth_phase_coboundary_of_continuous
#print axioms CannasHarness.Chapter28ActualRelativeSmoothPhaseCoboundary.exists_actual_smooth_phase_coboundary
#print axioms CannasHarness.Chapter28ActualRelativeWeightedPhaseNormalization.actualRelativeWeightedOverlapTerm_smooth
#print axioms CannasHarness.Chapter28ActualRelativeWeightedPhaseNormalization.actualFiniteComplexAverage_ne_zero
#print axioms CannasHarness.Chapter28ActualRelativeWeightedPhaseNormalization.actualComplexNormalizeToCircle
#print axioms CannasHarness.Chapter28ActualRelativeWeightedPhaseNormalization.actualComplexNormalizeToCircle_coe
#print axioms CannasHarness.Chapter28ActualRelativeWeightedPhaseNormalization.actualComplexNormalizeToCircle_unit_mul
#print axioms CannasHarness.Chapter28ActualRelativeWeightedPhaseNormalization.actualComplexNormalizeToCircle_within_smooth
#print axioms RawActualNativeSmoothMomentGlue.normalize_actual_positive_real
#print axioms RawActualNativeSmoothMomentGlue.native_pullback_at_real_wall
