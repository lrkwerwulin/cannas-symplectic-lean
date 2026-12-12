import CannasHarness.Chapter11HoferNativeReflectedCRWeakDifferentiated

/-! Literal replay with the physical coordinates, restricted
product Lebesgue measure, exact reflected branch jets and same
actual L² vector Hessian. No C¹ assumption on the spatial partial. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 15200000
set_option synthInstance.maxHeartbeats 800000
noncomputable section
open Set Metric MeasureTheory Filter Function
open scoped ContDiff Topology ENNReal
namespace ActualHoferReflectedCRWeakDifferentiatedRaw
open CannasHarness.Smooth.Ch11HoferEnergy
open CannasHarness.Smooth.Ch11HoferNativeBoundary
local notation "P" => CylinderModel
local notation "W" => P×P
local notation "O" => W→L[ℝ]W

theorem actual_same_reflected_curve_both_weak_CR_directions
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
    let K : O := nativeHoferTargetConjugation
    let E : Fin 2→P := ![(1,0),(0,1)]
    let J (j : Fin 2) (z : P) :=
      if z.1≤0 then fderiv ℝ (fun x=>C (f x)) z (E j)
      else fderiv ℝ (fun x=>nativeHoferReflectedCoefficient (C (K (f x)))) z (E j)
    ∃ ε>0,ball p ε⊆U ∧
      let μ := Measure.restrict ((volume : Measure ℝ).prod volume) (ball p ε)
      ∃ H : Fin 2→Fin 2→P→W,(∀ i j,MemLp (H i j) 2 μ) ∧
        (∀ (i j : Fin 2) (φ : P→ℝ),ContDiff ℝ 1 φ→tsupport φ⊆ball p ε→
          Integrable (fun z=>φ z • H i j z) μ ∧
          Integrable (fun z=>fderiv ℝ φ z (E j) • fderiv ℝ f z (E i)) μ ∧
          (∫ z,φ z • H i j z ∂μ)=-(∫ z,fderiv ℝ φ z (E j) • fderiv ℝ f z (E i) ∂μ)) ∧
        ∀ (j : Fin 2) (φ : P→ℝ),ContDiff ℝ 1 φ→tsupport φ⊆ball p ε→
          Integrable (fun z=>φ z • (A z (H 0 j z)+J j z (fderiv ℝ f z ((1,0):P)))) μ ∧
          (∫ z,φ z • H 1 j z ∂μ)=
            ∫ z,φ z • (A z (H 0 j z)+J j z (fderiv ℝ f z ((1,0):P))) ∂μ :=
  actual_native_hofer_reflected_CR_weak_differentiated_on_one_ball C v hU hC hStd hTrace hF hIm hCR p hp hp₀

#print axioms actual_same_reflected_curve_both_weak_CR_directions
end ActualHoferReflectedCRWeakDifferentiatedRaw
