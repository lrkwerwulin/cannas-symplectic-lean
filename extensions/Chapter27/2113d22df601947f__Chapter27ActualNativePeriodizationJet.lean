import CannasHarness.Chapter27ActualCirclePeriodizationSubgroup
import CannasHarness.Chapter29StandardCircleProductManifold
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 18000000

noncomputable section
open Set Function
open scoped Manifold ContDiff

namespace CannasHarness.Smooth.Ch27NativeMomentRegularity
open Ch27ClosedLiftLattice
open CannasHarness.Chapter29StandardCircleProductManifold
variable {I : Type*} [Fintype I]

/-- Actual normalized periodization is smooth in the unchanged stock
product of Circle manifold charts. -/
theorem actualTorusPeriodization_contMDiff :
    letI := standardCircleProductChartedSpace I
    ContMDiff 𝓘(ℝ,I → ℝ) 𝓘(ℝ,CircleProductModel I) ∞ (actualTorusPeriodization (I := I)) := by
  letI := standardCircleProductChartedSpace I
  apply standardCircleProduct_contMDiff_of_coords
  intro i
  let L : (I → ℝ) →L[ℝ] ℝ := (2*Real.pi : ℝ) • ContinuousLinearMap.proj i
  exact contMDiff_circleExp.comp L.contDiff.contMDiff

/-- Actual imaginary-coordinate map on the original standard torus. -/
def originalTorusImaginaryCoordinates (z : I → Circle) : I → ℝ :=
  fun i => (z i : ℂ).im

theorem originalTorusImaginaryCoordinates_contMDiff :
    letI := standardCircleProductChartedSpace I
    ContMDiff 𝓘(ℝ,CircleProductModel I) 𝓘(ℝ,I → ℝ) ∞
      (originalTorusImaginaryCoordinates (I := I)) := by
  letI := standardCircleProductChartedSpace I
  let L : (I → ℂ) →L[ℝ] (I → ℝ) :=
    ContinuousLinearMap.pi fun i => Complex.imCLM.comp (ContinuousLinearMap.proj i)
  exact L.contDiff.contMDiff.comp (standardCircleProduct_complex_coe_contMDiff I)

omit [Fintype I] in
/-- Actual coordinate computation of the composed map, not an
assumed angular normalization. -/
theorem actual_periodization_imaginary_coordinates (x : I → ℝ) :
    originalTorusImaginaryCoordinates (actualTorusPeriodization x) =
      fun i => Real.sin (2*Real.pi*x i) := by
  funext i
  let r := 2*Real.pi*x i
  change (↑(Circle.exp r) : ℂ).im=Real.sin r
  rw [Circle.coe_exp,Complex.exp_mul_I,← Complex.ofReal_cos,← Complex.ofReal_sin]
  simp
  exact (congrArg Complex.re (Complex.ofReal_sin r)).symm

/-- The native identity tangent differential of the ACTUAL periodization
in the original chart model. -/
def actualNativePeriodizationJet : (I → ℝ) →L[ℝ] CircleProductModel I :=
  letI := standardCircleProductChartedSpace I
  mfderiv 𝓘(ℝ,I → ℝ) 𝓘(ℝ,CircleProductModel I) (actualTorusPeriodization (I := I)) 0

/-- Differentiating true imaginary coordinates after the actual
period-one map gives exactly 2π times the identity. -/
theorem actual_periodization_imaginary_jet_identity :
    letI := standardCircleProductChartedSpace I
    let T : CircleProductModel I →L[ℝ] (I → ℝ) :=
      mfderiv 𝓘(ℝ,CircleProductModel I) 𝓘(ℝ,I → ℝ) (originalTorusImaginaryCoordinates (I := I)) 1
    T.comp (actualNativePeriodizationJet (I := I)) =
      (2*Real.pi) • ContinuousLinearMap.id ℝ (I → ℝ) := by
  letI := standardCircleProductChartedSpace I
  let α : ℝ := 2*Real.pi
  let P : (I → ℝ) →L[ℝ] (I → ℝ) := α • ContinuousLinearMap.id ℝ (I → ℝ)
  let D : (I → ℝ) →L[ℝ] CircleProductModel I := actualNativePeriodizationJet
  let O : (I → Circle) → (I → ℝ) := originalTorusImaginaryCoordinates
  let F : (I → ℝ) → (I → Circle) := actualTorusPeriodization
  have hOf : ContMDiff 𝓘(ℝ,CircleProductModel I) 𝓘(ℝ,I → ℝ) ∞ O :=
    originalTorusImaginaryCoordinates_contMDiff
  have hFf : ContMDiff 𝓘(ℝ,I → ℝ) 𝓘(ℝ,CircleProductModel I) ∞ F :=
    actualTorusPeriodization_contMDiff
  have hraw : HasFDerivAt (O ∘ F) P (0 : I → ℝ) := by
    have he : O ∘ F = fun x i => Real.sin (α*x i) :=
      funext actual_periodization_imaginary_coordinates
    rw [he]
    apply hasFDerivAt_pi'.mpr
    intro i
    let L : (I → ℝ) →L[ℝ] ℝ := (ContinuousLinearMap.proj i).comp P
    have h0 : L 0=0 := map_zero _
    have hd := (Real.hasDerivAt_sin (0 : ℝ)).comp_hasFDerivAt_of_eq (0 : I → ℝ)
      L.hasFDerivAt h0.symm
    change HasFDerivAt (Real.sin ∘ L) L (0 : I → ℝ)
    simpa only [Real.cos_zero,one_smul] using hd
  have hChain := mfderiv_comp (0 : I → ℝ)
    (hOf.mdifferentiableAt (x := F 0) (by simp)) (hFf.mdifferentiableAt (by simp))
  have hD : mfderiv 𝓘(ℝ,I → ℝ) 𝓘(ℝ,I → ℝ) (O ∘ F) 0=P :=
    hraw.hasMFDerivAt.mfderiv
  have hPoint : F 0=1 := actualTorusPeriodization_zero
  rw [hD,hPoint] at hChain
  exact hChain.symm

/-- The actual native periodization differential is bijective. In
particular, each genuine native infinitesimal group direction has a
real coordinate lift for the actual periodization, not a formal
model identification postulated to be its derivative. -/
theorem actual_native_periodization_jet_bijective :
    Bijective (actualNativePeriodizationJet (I := I)) := by
  letI := standardCircleProductChartedSpace I
  let T : CircleProductModel I →L[ℝ] (I → ℝ) :=
    mfderiv 𝓘(ℝ,CircleProductModel I) 𝓘(ℝ,I → ℝ) (originalTorusImaginaryCoordinates (I := I)) 1
  let α : ℝ := 2*Real.pi
  have hα : α≠0 := mul_ne_zero two_ne_zero Real.pi_ne_zero
  have hEq : T.comp (actualNativePeriodizationJet (I := I)) =
      α • ContinuousLinearMap.id ℝ (I → ℝ) := actual_periodization_imaginary_jet_identity
  have hinj : Injective (actualNativePeriodizationJet (I := I)) := by
    intro x y he
    have hp : α • x=α • y := by
      have hx := congrArg (fun L : (I → ℝ) →L[ℝ] (I → ℝ) => L x) hEq
      have hy := congrArg (fun L : (I → ℝ) →L[ℝ] (I → ℝ) => L y) hEq
      exact hx.symm.trans ((congrArg T he).trans hy)
    have h := congrArg (fun v : I → ℝ => α⁻¹ • v) hp
    simpa only [smul_smul,inv_mul_cancel₀ hα,one_smul] using h
  have hdim : Module.finrank ℝ (I → ℝ) = Module.finrank ℝ (CircleProductModel I) := by
    simp [CircleProductModel,Module.finrank_pi_fintype]
  refine ⟨hinj,?_⟩
  exact (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hdim
    (f := (actualNativePeriodizationJet (I := I)).toLinearMap)).mp hinj

#print axioms actualTorusPeriodization_contMDiff
#print axioms actual_periodization_imaginary_jet_identity
#print axioms actual_native_periodization_jet_bijective
end CannasHarness.Smooth.Ch27NativeMomentRegularity
