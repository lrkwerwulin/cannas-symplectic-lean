import CannasHarness.Chapter24ActualSO3NativeShiftQuotientClosed

/-! Literal RAW statement of the true signed smooth closed quotient form. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false

noncomputable section
open Set Function Matrix
open scoped Matrix Matrix.Norms.Operator Manifold ContDiff Topology

namespace CannasHarnessAudit.Chapter24ActualSO3NativeShiftQuotientClosedRaw

open CannasHarness.Chapter22ActualSO3CotangentLift
  CannasHarness.Chapter24ActualSO3CoadjointLocalSphere
  CannasHarness.Chapter24ActualSO3NativeShiftFree
  CannasHarness.Chapter24ActualSO3NativeShiftGaugeOrbitTopology
  CannasHarness.Chapter24ActualSO3NativeShiftSmoothQuotient
  CannasHarness.Chapter24ActualSO3NativeShiftSectionDescent
  CannasHarness.Chapter24ActualSO3NativeShiftSectionCoefficient
  CannasHarness.Chapter24ActualSO3NativeShiftQuotientClosed

theorem raw_original_radial_form_coefficients {x : Position} (hx : x ≠ 0)
    (A : NativeSO3CoadjointSpherePatch x hx) (q : Quotient (actualShiftGaugeOrbitRel x)) :
    letI := actualShiftQuotientChartedSpace hx
    let IQ := 𝓘(ℝ,ℝ × ℝ)
    let C := extChartAt IQ q
    let φ : (ℝ × ℝ) → (ℝ × ℝ) [⋀^Fin 2]→L[ℝ] ℝ := fun t =>
      (actualShiftQuotientSectionTensor A (C.symm t)).compContinuousLinearMap
        (show (ℝ × ℝ) →L[ℝ] (ℝ × ℝ) from mfderiv IQ IQ C.symm t)
    ContDiffOn ℝ ∞ φ C.target ∧
      (∀ t ∈ C.target, ∀ a b : ℝ × ℝ, φ t ![a,b] = a.1*b.2-a.2*b.1) ∧
      (∀ t ∈ C.target, ContinuousAlternatingMap.alternatizeUncurryFin
        (fderivWithin ℝ φ C.target t) = 0) ∧
      ∀ a : ℝ × ℝ, (∀ b : ℝ × ℝ, actualShiftQuotientSectionTensor A q ![a,b] = 0) → a = 0 := by
  letI := actualShiftQuotientChartedSpace hx
  exact ⟨actualShiftQuotientChartTensor_smooth A q,
    (fun t ht a b =>
      (congrArg (fun f : (ℝ × ℝ) [⋀^Fin 2]→L[ℝ] ℝ => f ![a,b])
        (actualShiftQuotientChartTensor_eq_radialArea A q t ht)).trans
          (actualShiftQuotientRadialArea_eval A a b)),
    (fun t ht => actualShiftQuotientChartTensor_exteriorWithin_zero A q t ht),
    actualShiftQuotientSectionTensor_nondegenerate A q⟩

#print axioms raw_original_radial_form_coefficients

end CannasHarnessAudit.Chapter24ActualSO3NativeShiftQuotientClosedRaw
