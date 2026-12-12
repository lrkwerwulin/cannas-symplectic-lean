import CannasHarness.Chapter11HoferNativeReflectedCRActualL2WeakForcing

/-! Independent literal test on the same ball and actual coordinate
weak Hessian. This intentionally checks equations as Bochner tests,
not pointwise equality of weak representatives. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 15200000
set_option synthInstance.maxHeartbeats 730000
noncomputable section
open Set Metric MeasureTheory Filter Function
open scoped ContDiff Topology ENNReal
namespace ActualHoferWeakMixedL2ForcingRaw
open CannasHarness.Smooth.Ch11HoferEnergy
open CannasHarness.Smooth.Ch11HoferNativeBoundary
local notation "P" => CylinderModel
local notation "W" => P×P
local notation "O" => W→L[ℝ]W

theorem actual_spatial_partial_inhomogeneous_weak_CR_test
    (C : W→O) (v : P→W) {U : Set P} (hU : IsOpen U) {r : ℝ}
    (hC : ContDiffOn ℝ ∞ C (ball (0:W) r))
    (hStd : ∀ y∈ball (0:W) r,y.2=0→C y=nativeHoferBoundaryStandardJ)
    (hTrace : ∀ z∈U,z.1=0→(v z).2=0)
    (hF : ContDiffOn ℝ 1 (nativeHoferEvenOddExtension v) U)
    (hIm : MapsTo (nativeHoferEvenOddExtension v) U (ball (0:W) r))
    (hCR : ∀ z∈U,fderiv ℝ (nativeHoferEvenOddExtension v) z ((0,1):P)=
      nativeHoferVariableCoefficientExtension (fun x=>C (v x)) z
        (fderiv ℝ (nativeHoferEvenOddExtension v) z ((1,0):P)))
    (p : P) (hp : p∈U) (hp₀ : p.1=0) :
    let f := nativeHoferEvenOddExtension v
    let A := nativeHoferVariableCoefficientExtension (fun z=>C (v z))
    let Q := fun z=>fderiv ℝ f z ((1,0):P)
    let K : O := nativeHoferTargetConjugation
    let F := fun z=>(if z.1≤0 then fderiv ℝ (fun x=>C (f x)) z ((1,0):P)
      else fderiv ℝ (fun x=>nativeHoferReflectedCoefficient (C (K (f x)))) z ((1,0):P)) (Q z)
    ∃ ε>0,ball p ε⊆U ∧
      let μ := Measure.restrict ((volume : Measure ℝ).prod volume) (ball p ε)
      ∃ Hss Hst Hts : P→W,
        MemLp F 2 μ ∧ MemLp (fun z=>Hst z-A z (Hss z)) 2 μ ∧
        (∀ (φ : P→ℝ),ContDiff ℝ 1 φ→tsupport φ⊆ball p ε→
          (∫ z,φ z • Hss z ∂μ)=-(∫ z,fderiv ℝ φ z ((1,0):P) • Q z ∂μ) ∧
          (∫ z,φ z • Hst z ∂μ)=-(∫ z,fderiv ℝ φ z ((0,1):P) • Q z ∂μ)) ∧
        ∀ (φ : P→ℝ),ContDiff ℝ 2 φ→tsupport φ⊆ball p ε→
          (∫ z,φ z • Hst z ∂μ)=(∫ z,φ z • Hts z ∂μ) ∧
          Integrable (fun z=>φ z • (Hst z-A z (Hss z))) μ ∧ Integrable (fun z=>φ z • F z) μ ∧
          (∫ z,φ z • (Hst z-A z (Hss z)) ∂μ)=∫ z,φ z • F z ∂μ := by
  obtain ⟨ε,hε,hUε,H,_hQ,_hH,hJ,_hRest,hSpatial,_hFirst,hSecond,_hBoth,hFinal⟩ :=
    actual_native_hofer_reflected_CR_same_ball_weak_mixed_and_L2_forcing C v hU hC hStd hTrace hF hIm hCR p hp hp₀
  refine ⟨ε,hε,hUε,H 0 0,H 0 1,H 1 0,hJ 0,hSpatial,?_,hFinal⟩
  intro φ hφ hS
  exact ⟨(hSecond 0 0 φ hφ hS).2.2,(hSecond 0 1 φ hφ hS).2.2⟩

#print axioms actual_spatial_partial_inhomogeneous_weak_CR_test
end ActualHoferWeakMixedL2ForcingRaw
