import CannasHarness.CodexAIGCChapter30NativeIFTWeightedFiniteShells
import CannasHarness.CodexAIGCChapter30NativeWeightedShellLimit

/-! The genuine signed local shrinking-shell calculation depends only on
actual smooth invariant coefficients; compact support is a property
of the cutoff differential, not of the model Cartan equation. -/

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 4800000
set_option maxSynthPendingDepth 5

noncomputable section
open scoped Manifold ContDiff Topology Interval BigOperators
open Metric Set Filter MeasureTheory Module
open ContinuousAlternatingMap ContinuousLinearMap
open CannasHarness.Smooth.Ch30CartanPrincipal
open CannasHarness.Smooth.NativeHigherWeight
open CannasHarness.Smooth.NativeCartanBoundary
open CannasHarness.Smooth.NativeOrientedIntegration
open CannasHarness.Smooth.NativeCutoffStokes

namespace CannasHarness.Smooth.NativeCartanExcision

variable {m : ℕ}

/-- Ordinary smoothness and invariance suffice to define the genuine
compactly supported radial correction integral. Cartan closedness is
not used by its analytical convergence. -/
theorem actualWeightedCorrection_integrable_smooth (w : Fin (m+1) → ℤ) (hw : ∀ i, w i ≠ 0)
    (α : NativeEvenInvariantForms (blockAction w))
    {ε : ℝ} (hε : 0 < ε) :
    Integrable (squaredRadialCorrectionCoeff (flatSquaredScaledCutoff ε)
      (nativeOpenFormExtend (Moving w) (actualWeightedPrimitive w hw α))) := by
  let E := Model (m+1)
  let U := Moving w
  let χ := flatWeightedShellCutoff (m := m) ε
  let β := actualWeightedPrimitive w hw α
  let A := nativeOpenFormExtend U β
  let C := nativeCutoffCorrection U χ β
  have hχ : ContMDiff 𝓘(ℝ,E) 𝓘(ℝ,ℝ) ∞ χ := (flatWeightedShellCutoff_smooth ε).contMDiff
  have hC : C.IsSmooth := nativeCutoffCorrection_isSmooth_from_support U χ hχ
    (flatWeightedShellCutoff_support w hw hε) β (actualWeightedPrimitive_isSmooth w hw α)
  let g := squaredRadialCorrectionCoeff (flatSquaredScaledCutoff ε) A
  have hEq (z : E) : g z = (show NativeAlt E ((m*2+1)+1) from C z) (sphereAmbientBasis m) :=
    ambient_radialCorrectionCoeff_matches U β _ (flatSquaredScaledCutoff_smooth ε) z
  have hg : Continuous g :=
    ((ContinuousAlternatingMap.apply ℝ E ℝ (sphereAmbientBasis m)).continuous.comp
      (ambientForm_smooth_continuous C hC)).congr (fun z => (hEq z).symm)
  let K := closedBall (0:E) (2*ε)
  have hzero (z : E) (hz : z ∉ K) : g z = 0 := by
    rw [hEq]
    have hz' : 2*ε < ‖z‖ := by
      simpa [K,mem_closedBall,dist_zero_right,not_le] using hz
    have H : C z = 0 := by
      apply nativeCutoffCorrection_zero_of_eventually_constant U hχ β
      filter_upwards [(isOpen_lt continuous_const continuous_norm).mem_nhds hz'] with y hy
      exact flatWeightedShellCutoff_one hε y hy.le
    rw [H]
    rfl
  have hc : HasCompactSupport g := by
    apply (isCompact_closedBall (0:E) (2*ε)).of_isClosed_subset isClosed_closure
    apply closure_minimal _ isClosed_closedBall
    intro z hz
    by_contra hn
    exact hz (hzero z hn)
  exact hg.integrable_of_hasCompactSupport hc

/-- Actual signed local shell limit: the unweighted Euclidean integral
of the true cutoff correction tends the ordinary outward weighted
residue, without requiring Cartan closedness of the ambient model. -/
theorem actualWeightedCorrection_integral_tendsto_smooth (w : Fin (m+1) → ℤ) (hw : ∀ i, w i ≠ 0)
    (α : NativeEvenInvariantForms (blockAction w))
    :
    Tendsto (fun ε => ∫ z : Model (m+1), squaredRadialCorrectionCoeff
      (flatSquaredScaledCutoff ε) (nativeOpenFormExtend (Moving w) (actualWeightedPrimitive w hw α)) z)
      (𝓝[>] (0:ℝ))
      (𝓝 (-ambientZeroCoeff (fun k => (α k).val) * ((2*Real.pi)^(m+1) / ∏ i, (w i : ℝ)))) := by
  let A : AmbientEvenForms m := fun k => (α k).val
  let g := fun r => sphereOrientedIntegral (sphereFormRegrade (radialBoundaryForm w A r))
  have hc : Continuous g := sphereOrientedIntegral_family_continuous
    (sphereChartContinuous_regrade (by omega : 2*m+1=m*2+1)
      (radialBoundaryForm_chartContinuous w hw A (fun k => ambientForm_smooth_continuous (A k)
        (α k).property.1)))
  have ht := flatSquaredShell_tendsto g hc
  have hval : g 0 = _ := radialBoundary_integral_zeroRadius w hw A
  rw [hval] at ht
  apply ht.congr'
  filter_upwards [self_mem_nhdsWithin (a := (0:ℝ)) (s := Ioi 0)] with ε hε
  have he : 0 < ε := hε
  rw [squaredRadialCorrection_integral _ ((flatSquaredScaledCutoff_smooth ε).differentiable (by simp))
    _ (actualWeightedCorrection_integrable_smooth w hw α he)]
  apply setIntegral_congr_fun measurableSet_Ioi
  intro r hr
  change squaredRadialCutoffRate (flatSquaredScaledCutoff ε) r * g r =
    squaredRadialCutoffRate (flatSquaredScaledCutoff ε) r *
      sphereOrientedIntegral (Form.pullback (E := SphereModel m) (sphereRadial r)
        (nativeOpenFormExtend (Moving w) (actualWeightedPrimitive w hw α)))
  rw [actualWeightedPrimitive_sphere_pullback w hw α (show 0 < r from hr)]

end CannasHarness.Smooth.NativeCartanExcision
