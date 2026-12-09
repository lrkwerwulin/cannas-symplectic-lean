import CannasHarness.CodexAIGCChapter30NativeWeightedShellPrimitive

/-! Genuine shrinking shell limit for the local signed-weighted
Cartan model. The cutoff correction is compactly supported, so the
ordinary Lebesgue integral is not a formal undefined integral. -/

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

def flatWeightedShellCutoff (ε : ℝ) (z : Model (m+1)) : ℝ :=
  squaredRadialCutoff (flatSquaredScaledCutoff ε) z

theorem flatWeightedShellCutoff_smooth (ε : ℝ) :
    ContDiff ℝ ∞ (flatWeightedShellCutoff (m := m) ε) :=
  (flatSquaredScaledCutoff_smooth ε).comp (contDiff_norm_sq ℝ)

theorem flatWeightedShellCutoff_zero {ε : ℝ} (hε : 0 < ε) (z : Model (m+1)) (hz : ‖z‖ ≤ ε) :
    flatWeightedShellCutoff ε z = 0 := by
  apply nativeFlatAnnulusProfile_eq_zero
  apply (div_le_iff₀ (show 0 < ε^2 from pow_pos hε _)).mpr
  rw [one_mul]
  nlinarith [mul_nonneg (sub_nonneg.mpr hz) (add_nonneg hε.le (norm_nonneg z))]

theorem flatWeightedShellCutoff_one {ε : ℝ} (hε : 0 < ε) (z : Model (m+1))
    (hz : 2*ε ≤ ‖z‖) : flatWeightedShellCutoff ε z = 1 := by
  apply nativeFlatAnnulusProfile_eq_one
  apply (le_div_iff₀ (show 0 < ε^2 from pow_pos hε _)).mpr
  nlinarith [mul_nonneg (sub_nonneg.mpr hz) (add_nonneg (by positivity : 0 ≤ 2*ε) (norm_nonneg z))]

theorem flatWeightedShellCutoff_support (w : Fin (m+1) → ℤ) (hw : ∀ i, w i ≠ 0)
    {ε : ℝ} (hε : 0 < ε) : tsupport (flatWeightedShellCutoff (m := m) ε) ⊆ Moving w := by
  have he : Function.support (flatWeightedShellCutoff (m := m) ε) ⊆
      (ball (0 : Model (m+1)) ε)ᶜ := by
    intro z hz hb
    apply hz
    apply flatWeightedShellCutoff_zero hε
    exact (by simpa only [Metric.mem_ball,dist_zero_right] using hb : ‖z‖ < ε).le
  have hcl := closure_minimal he isOpen_ball.isClosed_compl
  intro z hz hf
  have hzero := (blockAction_fixed_iff_zero w hw z).mp hf
  exact hcl hz (by rw [hzero]; simpa using hε)

theorem actualWeightedCorrection_integrable (w : Fin (m+1) → ℤ) (hw : ∀ i, w i ≠ 0)
    (α : NativeEvenInvariantForms (blockAction w))
    (hα : NativeEvenCartanEquations (blockAction w) (m+1) α)
    {ε : ℝ} (hε : 0 < ε) :
    Integrable (squaredRadialCorrectionCoeff (flatSquaredScaledCutoff ε)
      (nativeOpenFormExtend (Moving w) (actualWeightedPrimitive w hw α))) := by
  let E := Model (m+1)
  let U := Moving w
  let χ := flatWeightedShellCutoff (m := m) ε
  let β := actualWeightedPrimitive w hw α
  let A := nativeOpenFormExtend U β
  let C := nativeCutoffCorrection U χ β
  let T := regradeForm (by omega : 2*(m+1)=(m*2+1)+1) (α (m+1)).val
  have hχ : ContMDiff 𝓘(ℝ,E) 𝓘(ℝ,ℝ) ∞ χ := (flatWeightedShellCutoff_smooth ε).contMDiff
  have hT : T.IsSmooth := by
    have he {j k : ℕ} (h : j=k) (B : Form E E j) (hB : B.IsSmooth) : (regradeForm h B).IsSmooth := by
      subst k
      exact hB
    exact he _ _ (α (m+1)).property.1
  have hC : C.IsSmooth := nativeCutoffCorrection_isSmooth U χ hχ
    (flatWeightedShellCutoff_support w hw hε) β (actualWeightedPrimitive_isSmooth w hw α)
    T hT (actualWeightedPrimitive_exteriorDerivative w hw α hα)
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
residue. Compact ambient Stokes reverses its sign in finite excision. -/
theorem actualWeightedCorrection_integral_tendsto (w : Fin (m+1) → ℤ) (hw : ∀ i, w i ≠ 0)
    (α : NativeEvenInvariantForms (blockAction w))
    (hα : NativeEvenCartanEquations (blockAction w) (m+1) α) :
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
    _ (actualWeightedCorrection_integrable w hw α hα he)]
  apply setIntegral_congr_fun measurableSet_Ioi
  intro r hr
  change squaredRadialCutoffRate (flatSquaredScaledCutoff ε) r * g r =
    squaredRadialCutoffRate (flatSquaredScaledCutoff ε) r *
      sphereOrientedIntegral (Form.pullback (E := SphereModel m) (sphereRadial r)
        (nativeOpenFormExtend (Moving w) (actualWeightedPrimitive w hw α)))
  rw [actualWeightedPrimitive_sphere_pullback w hw α (show 0 < r from hr)]

end CannasHarness.Smooth.NativeCartanExcision
