import CannasHarness.Chapter25ActualHW19ComplexStandardForm
import CannasHarness.CodexAIGCMomentMaps
import CannasHarness.Chapter27NativeIntegerPowerDerivative
import CannasHarness.Chapter29StandardCircleProductManifold

/-! The actual coordinatewise integer-weight action in the stock native
product of genuine unit circles, with the full standard-form invariance. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
noncomputable section
open scoped Manifold ContDiff BigOperators
open ContinuousLinearMap ContinuousAlternatingMap
namespace CannasHarness.Smooth.Ch25HW19Weights
open CannasHarness.Chapter29StandardCircleProductManifold
open Ch27IntegerSubtorus

variable {K : Type} [Fintype K]
local notation "V" => (K → ℂ)
local notation "T" => (K → Circle)
local notation "B" => CircleProductModel K
local notation "IV" => 𝓘(ℝ,V)
local notation "IT" => 𝓘(ℝ,B)

scoped instance weightedTorusAtlas (K : Type) [Fintype K] :
    ChartedSpace (CircleProductModel K) (K → Circle) :=
  standardCircleProductChartedSpace K

scoped instance weightedTorusLieGroup (K : Type) [Fintype K] :
    LieGroup 𝓘(ℝ,CircleProductModel K) ∞ (K → Circle) :=
  standardCircleProductLieGroup K

/-- Literal complex multipliers, applied to each coordinate independently. -/
def weightedMultiplier (k : K → ℤ) (g : T) : V :=
  fun i => ((g i ^ k i : Circle) : ℂ)

theorem weightedMultiplier_native_smooth (k : K → ℤ) :
    ContMDiff IT IV ∞ (weightedMultiplier k) := by
  let P : T → T := fun g i => g i ^ k i
  have hP : ContMDiff IT IT ∞ P := standardCircleProduct_contMDiff_of_coords K _ _
    (fun i => actual_zpow_smooth _ (standardCircleProduct_eval_contMDiff K i) (k i))
  exact (standardCircleProduct_complex_coe_contMDiff K).comp hP

/-- Its map at a fixed torus element as a genuine continuous real
linear map using multiplication in the complex product. -/
def actualWeightedLinear (k : K → ℤ) (g : T) : V →L[ℝ] V :=
  ContinuousLinearMap.mul ℝ V (weightedMultiplier k g)

theorem actualWeightedLinear_apply (k : K → ℤ) (g : T) (z : V) (i : K) :
    actualWeightedLinear k g z i = ((g i ^ k i : Circle) : ℂ) * z i := rfl

/-- The original action, not a covering action by real angle vectors. -/
def actualWeightedTorusAction (k : K → ℤ) : SmoothAction B T V V where
  action g z := actualWeightedLinear k g z
  one z := by
    funext i
    simp only [actualWeightedLinear_apply, Pi.one_apply, one_zpow, Circle.coe_one, one_mul]
  mul g h z := by
    funext i
    simp only [actualWeightedLinear_apply, Pi.mul_apply, mul_zpow, Circle.coe_mul, mul_assoc]
  smooth := by
    have h := (weightedMultiplier_native_smooth k).comp
      (contMDiff_fst : ContMDiff (ModelWithCorners.prod IT IV) IT ∞ (@Prod.fst T V))
    have hm : ContMDiff IV 𝓘(ℝ,V →L[ℝ] V) ∞ (ContinuousLinearMap.mul ℝ V) :=
      (ContinuousLinearMap.mul ℝ V).contDiff.contMDiff
    exact (hm.comp h).clm_apply contMDiff_snd

theorem unitComplex_preserves_coordinate_area (g : Circle) (u v : ℂ) :
    ((g : ℂ) * u).re * ((g : ℂ) * v).im - ((g : ℂ) * v).re * ((g : ℂ) * u).im =
      u.re * v.im - v.re * u.im := by
  have h :
      ((g : ℂ) * u).re * ((g : ℂ) * v).im - ((g : ℂ) * v).re * ((g : ℂ) * u).im =
        Complex.normSq (g : ℂ) * (u.re * v.im - v.re * u.im) := by
    simp only [Complex.mul_re, Complex.mul_im, Complex.normSq_apply]
    ring
  rw [h,Circle.normSq_coe,one_mul]

/-- Preservation of the full original form, not just the pairings with
fundamental vector fields at a level of the moment map. -/
theorem actualWeightedTorusAction_isSymplectic (k : K → ℤ) :
    (actualWeightedTorusAction k).IsSymplectic (actualComplexStandardSymplectic K) := by
  intro g
  let f := actualWeightedLinear k g
  let W := actualComplexStandardTwoForm K
  have heval (p u v : V) : Form.eval₂ W (f p) (f u) (f v) = Form.eval₂ W p u v := by
    change Form.eval₂ (actualComplexStandardTwoForm K) (f p) (f u) (f v) =
      Form.eval₂ (actualComplexStandardTwoForm K) p u v
    rw [actualComplexStandardTwoForm_eval,actualComplexStandardTwoForm_eval]
    apply Finset.sum_congr rfl
    intro i _
    simp only [f,actualWeightedLinear_apply]
    exact unitComplex_preserves_coordinate_area (g i ^ k i) (u i) (v i)
  funext p
  have hd : mfderiv IV IV f p = f := f.hasFDerivAt.hasMFDerivAt.mfderiv
  change (W (f p)).compContinuousLinearMap (mfderiv IV IV f p) = W p
  erw [hd]
  ext vs
  have hv (w : Fin 2 → V) : ![w 0,w 1] = w := by
    funext i
    fin_cases i <;> rfl
  rw [ContinuousAlternatingMap.compContinuousLinearMap_apply]
  exact (congrArg (W (f p)) (hv (f ∘ vs))).symm.trans
    ((heval p (vs 0) (vs 1)).trans (congrArg (W p) (hv vs)))

#print axioms weightedMultiplier_native_smooth
#print axioms actualWeightedLinear_apply
#print axioms actualWeightedTorusAction
#print axioms unitComplex_preserves_coordinate_area
#print axioms actualWeightedTorusAction_isSymplectic
end CannasHarness.Smooth.Ch25HW19Weights
