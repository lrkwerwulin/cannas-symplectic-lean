import CannasHarness.Chapter11HoferNativeCayleyBoundaryTransfer
import CannasHarness.Chapter11HoferNativeLogPolarChangeOfVariables

/-! Actual orientation and measurable change of variables for the
Cayley disk coordinate, with no analytic or curve hypotheses. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 4500000
noncomputable section
open Set Function MeasureTheory
open scoped ENNReal Topology
namespace CannasHarness.Smooth.Ch11HoferNativeBubble
open Ch11HoferEnergy Ch11HoferNativeDisk
local notation "P" => CylinderModel
local notation "CE" => Complex.equivRealProdCLM

theorem native_cayley_prod_multiplier_det (d : ℂ) :
    (nativeCayleyProdMultiplier d).det=Complex.normSq d := by
  have hEq : nativeCayleyProdMultiplier d =
    LinearMap.toContinuousLinearMap
      (Matrix.toLin (Module.Basis.finTwoProd ℝ) (Module.Basis.finTwoProd ℝ)
        !![d.re, -d.im; d.im, d.re]) := by
    rw [Matrix.toLin_finTwoProd_toContinuousLinearMap]
    apply ContinuousLinearMap.ext
    intro v
    apply Prod.ext <;>
      simp [native_cayley_prod_multiplier_apply,Complex.equivRealProdCLM_symm_apply,
        Complex.mul_re,Complex.mul_im,sub_eq_add_neg,smul_eq_mul] <;> ring
  rw [hEq,LinearMap.det_toContinuousLinearMap,LinearMap.det_toLin,Matrix.det_fin_two_of]
  simp only [Complex.normSq_apply]
  ring

def nativeCayleyChartJacobian (r ρ : ℝ) (q : ℂ) (z : P) : ℝ :=
  Complex.normSq (nativeCayleyWorldDeriv r ρ q (Complex.equivRealProdCLM.symm z))

theorem native_cayley_left_hasFDerivAt {r ρ : ℝ} (hr : 0<r) (hρ : 0<ρ)
    (q : ℂ) (z : P) (hz : z.1≤0) :
    HasFDerivAt (nativeCayleyDiskChart r ρ q)
      (nativeCayleyProdMultiplier (nativeCayleyWorldDeriv r ρ q (Complex.equivRealProdCLM.symm z))) z :=
  native_cayley_cartesian_chart_hasFDerivAt hr q z
      (native_cayley_denominator_ne_zero (native_cayley_scale_pos hr hρ).le hz)

theorem native_cayley_chart_actual_jacobian {r ρ : ℝ} (hr : 0<r) (hρ : 0<ρ)
    {q : ℂ} (hq : ‖q‖=1) (z : P) (hz : z.1≤0) :
    (fderiv ℝ (nativeCayleyDiskChart r ρ q) z).det=nativeCayleyChartJacobian r ρ q z ∧
    0<nativeCayleyChartJacobian r ρ q z := by
  refine ⟨?_,Complex.normSq_pos.mpr (native_cayley_world_deriv_nonzero hr hρ hq hz)⟩
  rw [(native_cayley_left_hasFDerivAt hr hρ q z hz).fderiv,native_cayley_prod_multiplier_det]
  rfl

theorem native_cayley_chart_lintegral_image {r ρ : ℝ} (hr : 0<r) (hρ : 0<ρ)
    {q : ℂ} (hq : ‖q‖=1) {S : Set P} (hS : MeasurableSet S)
    (hL : S⊆{z : P|z.1<0}) (g : P→ℝ≥0∞) :
    (∫⁻ z in S,ENNReal.ofReal (nativeCayleyChartJacobian r ρ q z)*
      g (nativeCayleyDiskChart r ρ q z) ∂volume)=
    ∫⁻ w in nativeCayleyDiskChart r ρ q '' S,g w ∂volume := by
  let T := nativeCayleyDiskChart r ρ q
  have h := lintegral_image_eq_lintegral_abs_det_fderiv_mul (volume:Measure P) hS
    (fun z hz=>(native_cayley_left_hasFDerivAt hr hρ q z (show z.1<0 from hL hz).le).hasFDerivWithinAt)
    ((native_cayley_cartesian_bijective_open hr hρ q hq).injOn.mono hL) g
  change (∫⁻ w in T '' S,g w ∂volume)=_ at h
  rw [h]
  apply setLIntegral_congr_fun hS
  intro z hz
  change ENNReal.ofReal (nativeCayleyChartJacobian r ρ q z)*g (T z)=
    ENNReal.ofReal |(nativeCayleyProdMultiplier (nativeCayleyWorldDeriv r ρ q
      (Complex.equivRealProdCLM.symm z))).det| * g (T z)
  rw [native_cayley_prod_multiplier_det]
  change ENNReal.ofReal (nativeCayleyChartJacobian r ρ q z)*g (T z)=
    ENNReal.ofReal |nativeCayleyChartJacobian r ρ q z| * g (T z)
  rw [abs_of_pos (native_cayley_chart_actual_jacobian hr hρ hq z (show z.1<0 from hL hz).le).2]

theorem native_cayley_chart_lintegral_round_disk {r ρ : ℝ} (hr : 0<r) (hρ : 0<ρ)
    {q : ℂ} (hq : ‖q‖=1) (g : P→ℝ≥0∞) :
    (∫⁻ z in {z : P|z.1<0},ENNReal.ofReal (nativeCayleyChartJacobian r ρ q z)*
      g (nativeCayleyDiskChart r ρ q z) ∂volume)=
    ∫⁻ w in nativeHoferRoundDisk r,g w ∂volume := by
  rw [native_cayley_chart_lintegral_image hr hρ hq
    (isOpen_lt continuous_fst continuous_const).measurableSet Subset.rfl g,
    (native_cayley_cartesian_bijective_open hr hρ q hq).image_eq]

#print axioms native_cayley_prod_multiplier_det
#print axioms native_cayley_chart_actual_jacobian
#print axioms native_cayley_chart_lintegral_image
#print axioms native_cayley_chart_lintegral_round_disk
end CannasHarness.Smooth.Ch11HoferNativeBubble
