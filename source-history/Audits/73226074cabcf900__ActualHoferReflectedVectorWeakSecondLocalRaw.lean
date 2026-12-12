import CannasHarness.Chapter11HoferNativeReflectedCRExplicitVectorWeakTwo

/-! Literal product-Lebesgue ball, W-valued native derivatives and
four W-valued Hessian entries. The audit checks both actual first
weak tests and the explicit genuine mixed weak Hessian identity. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 15400000
noncomputable section
open Set Metric MeasureTheory Filter Function
open scoped ContDiff Topology ENNReal
namespace ActualHoferReflectedVectorWeakSecondLocalRaw
open CannasHarness.Smooth.Ch11HoferEnergy
open CannasHarness.Smooth.Ch11HoferNativeBoundary
local notation "P" => CylinderModel
local notation "W" => P×P

theorem actual_reflected_curve_both_firsts_and_vector_mixed_weak_test
    (C : W→W→L[ℝ]W) (v : P→W) {U : Set P} (hU : IsOpen U) {r : ℝ}
    (hC : ContDiffOn ℝ ∞ C (ball (0:W) r))
    (hStd : ∀ y∈ball (0:W) r,y.2=0→C y=nativeHoferBoundaryStandardJ)
    (hTrace : ∀ z∈U,z.1=0→(v z).2=0)
    (hF : ContDiffOn ℝ 1 (nativeHoferEvenOddExtension v) U)
    (hIm : MapsTo (nativeHoferEvenOddExtension v) U (ball (0:W) r))
    (hCR : ∀ z∈U,fderiv ℝ (nativeHoferEvenOddExtension v) z domainT=
      nativeHoferVariableCoefficientExtension (fun x=>C (v x)) z
        (fderiv ℝ (nativeHoferEvenOddExtension v) z domainS))
    (p : P) (hp : p∈U) (hp₀ : p.1=0) :
    ∃ ε>0,ball p ε⊆U ∧
      let f := nativeHoferEvenOddExtension v
      let μ := ((volume : Measure ℝ).prod volume).restrict (ball p ε)
      MemLp f 2 μ ∧ MemLp (fun z=>fderiv ℝ f z domainS) 2 μ ∧
      MemLp (fun z=>fderiv ℝ f z domainT) 2 μ ∧
      ∃ H : Fin 2→Fin 2→P→W,(∀ i j,MemLp (H i j) 2 μ) ∧
        ∀ (φ : P→ℝ),ContDiff ℝ 1 φ→tsupport φ⊆ball p ε→
          (∫ z,φ z • fderiv ℝ f z domainS ∂μ)=-(∫ z,fderiv ℝ φ z domainS • f z ∂μ) ∧
          (∫ z,φ z • fderiv ℝ f z domainT ∂μ)=-(∫ z,fderiv ℝ φ z domainT • f z ∂μ) ∧
          Integrable (fun z=>φ z • H 0 1 z) μ ∧
          (∫ z,φ z • H 0 1 z ∂μ)=-(∫ z,fderiv ℝ φ z domainT • fderiv ℝ f z domainS ∂μ) := by
  obtain ⟨ε,hε,hU',hData⟩ :=
    actual_native_hofer_reflected_CR_explicit_vector_weak_two_on_one_ball C v hU hC hStd hTrace hF hIm hCR p hp hp₀
  obtain ⟨H,hH,hTest⟩ := hData.second_data
  refine ⟨ε,hε,hU',hData.value_memLp,hData.first_memLp 0,hData.first_memLp 1,H,hH,?_⟩
  intro φ hφ hφS
  have h₁ := hData.first_tests 0 φ hφ hφS
  have h₂ := hData.first_tests 1 φ hφ hφS
  have h₃ := hTest 0 1 φ hφ hφS
  exact ⟨h₁.2.2,h₂.2.2,h₃.1,h₃.2.2⟩
#print axioms actual_reflected_curve_both_firsts_and_vector_mixed_weak_test
end ActualHoferReflectedVectorWeakSecondLocalRaw
