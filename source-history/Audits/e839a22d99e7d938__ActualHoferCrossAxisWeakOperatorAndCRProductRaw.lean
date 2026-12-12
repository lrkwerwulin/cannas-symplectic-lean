import CannasHarness.Chapter11HoferNativeReflectedOperatorWeakC1Product

/-! Literal cross-axis coefficient derivative and signed
differentiated CR test; the latter retains the actual additional
C¹ input on the spatial first partial. Both halves of the original
product Lebesgue rectangle are present. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 15100000
noncomputable section
open Set Metric MeasureTheory Filter Function
open scoped ContDiff Topology ENNReal
namespace ActualHoferCrossAxisWeakOperatorAndCRProductRaw
open CannasHarness.Smooth.Ch11HoferEnergy
open CannasHarness.Smooth.Ch11HoferNativeBoundary
local notation "P" => CylinderModel
local notation "W" => P×P
local notation "O" => W→L[ℝ]W

theorem actual_normal_coefficient_weak_formula_and_conditional_differentiated_CR
    (C : W→O) (v : P→W) {U : Set P} (hU : IsOpen U) {r : ℝ}
    (hC : ContDiffOn ℝ ∞ C (ball (0:W) r))
    (hStd : ∀ y∈ball (0:W) r,y.2=0→C y=nativeHoferBoundaryStandardJ)
    (hTrace : ∀ z∈U,z.1=0→(v z).2=0)
    (hF : ContDiffOn ℝ 1 (nativeHoferEvenOddExtension v) U)
    (hIm : MapsTo (nativeHoferEvenOddExtension v) U (ball (0:W) r))
    (hCR : ∀ z∈U,fderiv ℝ (nativeHoferEvenOddExtension v) z domainT=
      nativeHoferVariableCoefficientExtension (fun x=>C (v x)) z
        (fderiv ℝ (nativeHoferEvenOddExtension v) z domainS))
    (a b c d : ℝ) (ha : a≤0) (hb : 0≤b) (hcd : c≤d)
    (hR : Icc a b×ˢIcc c d⊆U) (φ : P→ℝ) (hφ : ContDiff ℝ 1 φ) (hS : tsupport φ⊆Ioo a b×ˢIoo c d) :
    let μ := ((volume : Measure ℝ).prod volume).restrict (Ioc a b×ˢIoc c d)
    let f := nativeHoferEvenOddExtension v
    let A := nativeHoferVariableCoefficientExtension (fun z=>C (v z))
    let G := fun z=>if z.1≤0 then fderiv ℝ (nativeHoferReflectionLeftBranch C f) z domainS
      else fderiv ℝ (nativeHoferReflectionRightBranch C f) z domainS
    let Qs := fun z=>fderiv ℝ f z domainS
    let Qt := fun z=>fderiv ℝ f z domainT
    ((∫ z,φ z • G z ∂μ)=-(∫ z,fderiv ℝ φ z domainS • A z ∂μ))∧
      (ContDiffOn ℝ 1 Qs U→
        (∫ z,φ z • (A z (fderiv ℝ Qs z domainS)+G z (Qs z)) ∂μ)=
          -(∫ z,fderiv ℝ φ z domainS • Qt z ∂μ)) := by
  refine ⟨?_,?_⟩
  · have h := actual_native_hofer_reflected_operator_weak_partial_on_rectangle C v hU hC hStd hTrace hF hIm
      a b c d ha hb hcd hR φ hφ hS domainS (Or.inl rfl)
    exact h.2.2
  · intro hQs
    have h := actual_native_hofer_reflected_CR_weak_differentiated_if_spatial_partial_C1 C v hU hC hStd hTrace
      hF hIm hCR hQs a b c d ha hb hcd hR φ hφ hS domainS (Or.inl rfl)
    exact h.2.2
#print axioms actual_normal_coefficient_weak_formula_and_conditional_differentiated_CR
end ActualHoferCrossAxisWeakOperatorAndCRProductRaw
