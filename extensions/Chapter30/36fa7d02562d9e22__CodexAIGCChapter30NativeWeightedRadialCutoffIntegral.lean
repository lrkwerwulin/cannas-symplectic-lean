import CannasHarness.CodexAIGCChapter30NativeWeightedPolarOrientation

/-! Exact signed annular cutoff identity for the actual oriented
boundary integral, using squared radius so that the radial cutoff is
smooth even at the origin. -/

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 4300000
set_option maxSynthPendingDepth 6

noncomputable section
open scoped Manifold ContDiff Topology
open Metric Set Filter MeasureTheory Module
open ContinuousAlternatingMap ContinuousLinearMap
open CannasHarness.Smooth.Ch30CartanPrincipal
open CannasHarness.Smooth.NativeHigherWeight
open CannasHarness.Smooth.NativeCartanBoundary

namespace CannasHarness.Smooth.NativeCartanExcision

variable {m : ℕ}

/-- A genuinely smooth radial scalar cutoff is obtained by composing its
ordinary profile with the squared Euclidean radius. -/
def squaredRadialCutoff (ψ : ℝ → ℝ) (z : Model (m+1)) : ℝ := ψ (‖z‖^2)

def squaredRadialCutoffRate (ψ : ℝ → ℝ) (r : ℝ) : ℝ := 2 * r * deriv ψ (r^2)

theorem squaredRadialCutoff_hasFDerivAt (ψ : ℝ → ℝ) (hψ : Differentiable ℝ ψ)
    (z : Model (m+1)) :
    HasFDerivAt (squaredRadialCutoff ψ) (deriv ψ (‖z‖^2) • (2 • innerSL ℝ z)) z := by
  have h := (hψ (‖z‖^2)).hasDerivAt.comp_hasFDerivAt z
    (hasStrictFDerivAt_norm_sq z).hasFDerivAt
  exact h

theorem squaredRadialCutoff_fderiv (ψ : ℝ → ℝ) (hψ : Differentiable ℝ ψ)
    (q : Sphere m) {r : ℝ} (hr : 0 ≤ r) :
    fderiv ℝ (squaredRadialCutoff ψ) (sphereRadial r q) =
      squaredRadialCutoffRate ψ r • sphereRadialCovector q := by
  rw [(squaredRadialCutoff_hasFDerivAt ψ hψ _).fderiv,sphereRadial_norm q hr]
  ext v
  unfold sphereRadialCovector sphereRadial squaredRadialCutoffRate
  simp only [_root_.smul_apply,smul_eq_mul,innerSL_apply_apply,real_inner_smul_left]
  ring

def squaredRadialCorrectionCoeff (ψ : ℝ → ℝ) (A : Form (Model (m+1)) (Model (m+1)) (m*2+1))
    (z : Model (m+1)) : ℝ :=
  wedgeCovector (fderiv ℝ (squaredRadialCutoff ψ) z) (A z) (sphereAmbientBasis m)

theorem squaredRadialCorrectionCoeff_scaled (ψ : ℝ → ℝ) (hψ : Differentiable ℝ ψ)
    (A : Form (Model (m+1)) (Model (m+1)) (m*2+1)) (q : Sphere m) {r : ℝ} (hr : 0 ≤ r) :
    r^(m*2+1) * squaredRadialCorrectionCoeff ψ A (sphereRadial r q) =
      squaredRadialCutoffRate ψ r *
        sphereOrientedDensity (Form.pullback (E := SphereModel m) (sphereRadial r) A) q := by
  let d := sphereRadialCovector q
  let B : NativeAlt (Model (m+1)) (m*2+1) := A (sphereRadial r q)
  unfold squaredRadialCorrectionCoeff
  rw [squaredRadialCutoff_fderiv ψ hψ q hr]
  have hL := (wedgeCovector_leftLinear B).map_smul (squaredRadialCutoffRate ψ r) d
  change wedgeCovector (squaredRadialCutoffRate ψ r • d) B =
    squaredRadialCutoffRate ψ r • wedgeCovector d B at hL
  rw [hL,ContinuousAlternatingMap.smul_apply,smul_eq_mul,← mul_assoc,mul_comm (r^(m*2+1)),mul_assoc]
  rw [sphereRadialCovector_wedge_scaledCoeff]

/-- Actual oriented shell identity: Euclidean integration of dχ∧β
reduces to the ordinary radius integral against the literal outward
boundary integral. The normal-first convention contributes no extra
sign; the minus sign in excision will come from Stokes. -/
theorem squaredRadialCorrection_integral (ψ : ℝ → ℝ) (hψ : Differentiable ℝ ψ)
    (A : Form (Model (m+1)) (Model (m+1)) (m*2+1))
    (hI : Integrable (squaredRadialCorrectionCoeff ψ A)) :
    (∫ z : Model (m+1), squaredRadialCorrectionCoeff ψ A z) =
      ∫ r in Ioi (0 : ℝ), squaredRadialCutoffRate ψ r *
        sphereOrientedIntegral (Form.pullback (E := SphereModel m) (sphereRadial r) A) := by
  rw [sphereRadial_integral_iterated _ hI]
  apply setIntegral_congr_fun measurableSet_Ioi
  intro r hr
  change r^(m*2+1) * (∫ q : Sphere m, squaredRadialCorrectionCoeff ψ A (sphereRadial r q) ∂sphereArea m) =
    squaredRadialCutoffRate ψ r * ∫ q : Sphere m,
      sphereOrientedDensity (Form.pullback (E := SphereModel m) (sphereRadial r) A) q ∂sphereArea m
  rw [← integral_const_mul (r^(m*2+1)),← integral_const_mul (squaredRadialCutoffRate ψ r)]
  apply integral_congr_ae
  exact Eventually.of_forall fun q => squaredRadialCorrectionCoeff_scaled ψ hψ A q hr.le

end CannasHarness.Smooth.NativeCartanExcision
