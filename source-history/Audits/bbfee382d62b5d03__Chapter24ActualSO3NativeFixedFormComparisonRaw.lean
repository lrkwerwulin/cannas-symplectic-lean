import CannasHarness.Chapter24ActualSO3NativeFixedFormRadial

set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 135000

noncomputable section
open scoped Matrix Matrix.Norms.Operator Manifold ContDiff Topology

namespace CannasHarness.RawChapter24ActualSO3NativeFixedFormComparison

open Chapter22ActualSO3CotangentLift Chapter22ActualSO3CotangentExterior
  Chapter24ActualSO3CoadjointLocalSphere Chapter24ActualSO3NativeShiftGaugeOrbitTopology
  Chapter24ActualSO3NativeShiftSectionDescent Chapter24ActualSO3NativeShiftSmoothQuotient
  Chapter24ActualSO3NativeFixedCoadjointLevel
  Chapter24ActualSO3NativeFixedShiftComparison Chapter24ActualSO3NativeFixedLevelAtlas
  Chapter24ActualSO3NativeFixedQuotientSmooth Chapter24ActualSO3NativeShiftFormInvariance
  Chapter24ActualSO3NativeFixedFormRestriction Chapter24ActualSO3NativeFixedFormComparison
  Chapter24ActualSO3NativeFixedFormRadial

local notation "IP" => (𝓘(ℝ,Position))
local notation "IC" => (ModelWithCorners.prod IP (𝓘(ℝ,Cov)))
local notation "IQ" => (𝓘(ℝ,ℝ × ℝ))

/-- The unrestricted original phase point and tangent representatives
satisfy the literal original cotangent pullback, and the actual unchanged
quotient comparison pulls back the signed shifted quotient tensor. -/
theorem raw_actual_fixed_versus_shifted_form {x : Position} {hx : x ≠ 0}
    (A : NativeSO3CoadjointSpherePatch x hx) (p : ActualSO3NativeFixedLevel x)
    (q : ActualSO3NativeFixedQuotient x) (u v : Position) (a b : ℝ × ℝ) :
    letI := actualSO3NativeFixedLevelChartedSpace hx
    letI := actualSO3NativeFixedQuotientChartedSpace hx
    letI := actualShiftQuotientChartedSpace hx
    let dP := mfderiv IP IQ (actualSO3NativeFixedQuotientProjection x) p
    let dI := mfderiv IP IC (Subtype.val : ActualSO3NativeFixedLevel x → NativeCotangent) p
    let E := actualSO3NativeFixedShiftDiffeomorph hx
    let dE := mfderiv IQ IQ E q
    (actualSO3NativeFixedQuotientTensor hx (Quotient.mk'' p) ![dP u,dP v] =
      nativeCanonicalTwo p.val ![dI u,dI v]) ∧
    (actualShiftQuotientSectionTensor A (E q) ![dE a,dE b] =
      actualSO3NativeFixedQuotientTensor hx q ![a,b]) ∧
    (actualSO3NativeFixedQuotientTensor hx q ![a,b] = a.1*b.2-a.2*b.1) := by
  letI := actualSO3NativeFixedLevelChartedSpace hx
  letI := actualSO3NativeFixedQuotientChartedSpace hx
  letI := actualShiftQuotientChartedSpace hx
  constructor
  · let L : Position →L[ℝ] W := actualSO3NativeFixedCotangentInclusionDerivative hx p
    let d := actualSO3NativeFixedQuotientProjectionDerivative hx p
    let q₀ := actualSO3NativeFixedQuotientProjection x p
    change actualSO3NativeFixedQuotientTensor hx q₀ ![d u,d v] =
      nativeCanonicalTwo p.val ![L u,L v]
    have hp := actualSO3NativeFixedQuotientTensor_projection_pullback_eval A p u v
    change actualSO3NativeFixedQuotientTensor hx q₀ ![d u,d v] =
      (nativeCanonicalTwo p.val).compContinuousLinearMap L ![u,v] at hp
    have hc : (nativeCanonicalTwo p.val).compContinuousLinearMap L ![u,v] =
        nativeCanonicalTwo p.val ![L u,L v] :=
      actualAlternatingTwo_pullback_eval (nativeCanonicalTwo p.val) L u v
    exact hp.trans hc
  · exact ⟨actualSO3NativeFixedShift_form_pullback_eval A q a b,
      actualSO3NativeFixedQuotientTensor_radialCoefficient A q a b⟩

#print axioms raw_actual_fixed_versus_shifted_form

end CannasHarness.RawChapter24ActualSO3NativeFixedFormComparison
