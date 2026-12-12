import CannasHarness.Chapter11HoferNativeReflectedCoefficientNormalModulus

/-! An independent literal use of the exact reflected source
coefficient, with the actual Frechet derivative on each open side.
No differentiability statement on the reflection axis is needed. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 11400000
noncomputable section
open Set Metric
open scoped ContDiff
namespace ActualHoferNativeReflectedCoefficientLipschitzRaw
open CannasHarness.Smooth.Ch11HoferNativeBoundary
open CannasHarness.Smooth.Ch11HoferEnergy

local notation "P" => CylinderModel
local notation "W" => P×P

theorem actual_operator_norm_lipschitz_and_open_side_derivatives
    (C : W→W→L[ℝ]W) (v : P→W) {U : Set P} (hU : IsOpen U) {r : ℝ}
    (hC : ContDiffOn ℝ ∞ C (ball (0:W) r))
    (hStd : ∀ x∈ball (0:W) r,x.2=0→C x=nativeHoferBoundaryStandardJ)
    (hTrace : ∀ z∈U,z.1=0→(v z).2=0)
    (hF : ContDiffOn ℝ 1 (nativeHoferEvenOddExtension v) U)
    (hMap : MapsTo (nativeHoferEvenOddExtension v) U (ball (0:W) r)) :
    let H := nativeHoferVariableCoefficientExtension (fun z=>C (v z))
    ContinuousOn H U ∧
    ∀ p∈U,∃ δ>0,∃ k : NNReal,ball p δ⊆U ∧
      (∀ x∈ball p δ,∀ y∈ball p δ,‖H x-H y‖≤(k:ℝ)*‖x-y‖) ∧
      ∀ z∈ball p δ,(z.1<0∨0<z.1)→‖fderiv ℝ H z‖≤(k:ℝ) := by
  let H := nativeHoferVariableCoefficientExtension (fun z=>C (v z))
  have h := actual_native_hofer_reflected_coefficient_lipschitz C v hU hC hStd hTrace hF hMap
  refine ⟨h.continuous,fun p hp=>?_⟩
  obtain ⟨δ,hδ,k,hball,hLip,hSide⟩ := h.commonLocalBound p hp
  refine ⟨δ,hδ,k,hball,?_,?_⟩
  · intro x hx y hy
    have hh := hLip.dist_le_mul x hx y hy
    simpa only [dist_eq_norm] using hh
  · intro z hz hSign
    obtain ⟨hl,hr,hleft,hright⟩ := hSide z hz
    rcases hSign with hm|hp'
    · change ‖fderiv ℝ H z‖≤(k:ℝ)
      rw [(hleft hm).fderiv]
      exact hl
    · change ‖fderiv ℝ H z‖≤(k:ℝ)
      rw [(hright hp').fderiv]
      exact hr

#check actual_native_hofer_same_J_aligned_reflection_has_lipschitz_coefficients
#print axioms actual_operator_norm_lipschitz_and_open_side_derivatives
end ActualHoferNativeReflectedCoefficientLipschitzRaw
