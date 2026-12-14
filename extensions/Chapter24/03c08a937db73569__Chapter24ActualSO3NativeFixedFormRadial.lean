import CannasHarness.Chapter24ActualSO3NativeFixedFormComparison
import CannasHarness.Chapter24ActualSO3NativeShiftQuotientClosed

/-! Cannas da Silva §24.4, printed p. 150. The genuine fixed and shifted
quotient comparison has identity derivative in the original radial charts.
The actual fixed-side descended form is +dr ∧ ds, smooth, closed and nondegenerate. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 135000

noncomputable section
open Set Function Matrix
open scoped Matrix Matrix.Norms.Operator Manifold ContDiff Topology

namespace CannasHarness.Chapter24ActualSO3NativeFixedFormRadial

open Chapter22ActualSO3CotangentLift Chapter24ActualSO3CoadjointLocalSphere
  Chapter24ActualSO3NativeShiftGaugeOrbitTopology Chapter24ActualSO3NativeShiftSmoothQuotient
  Chapter24ActualSO3NativeShiftSectionDescent Chapter24ActualSO3NativeShiftSectionCoefficient
  Chapter24ActualSO3NativeShiftQuotientClosed Chapter24ActualSO3NativeFixedShiftComparison
  Chapter24ActualSO3NativeFixedQuotientSmooth Chapter24ActualSO3NativeFixedFormComparison

variable {x : Position} {hx : x ≠ 0}
local notation "IQ" => (𝓘(ℝ,ℝ × ℝ))

theorem actualSO3NativeFixedQuotient_extChart_coordinates (hx : x ≠ 0)
    (q : ActualSO3NativeFixedQuotient x) :
    letI := actualSO3NativeFixedQuotientChartedSpace hx
    (extChartAt IQ q : ActualSO3NativeFixedQuotient x → ℝ × ℝ) =
      actualSO3NativeFixedQuotientCoordinates hx := by
  letI := actualSO3NativeFixedQuotientChartedSpace hx
  rw [extChartAt_coe,modelWithCornersSelf_coe,Function.id_comp]
  rfl

theorem actualSO3NativeFixedQuotientCoordinates_derivative (hx : x ≠ 0)
    (q : ActualSO3NativeFixedQuotient x) :
    letI := actualSO3NativeFixedQuotientChartedSpace hx
    mfderiv IQ IQ (actualSO3NativeFixedQuotientCoordinates hx) q =
      ContinuousLinearMap.id ℝ (ℝ × ℝ) := by
  letI := actualSO3NativeFixedQuotientChartedSpace hx
  letI := actualSO3NativeFixedQuotient_isManifold hx
  rw [← actualSO3NativeFixedQuotient_extChart_coordinates hx q]
  exact mfderiv_extChartAt_self

/-- In the true radial coordinates of both manifolds, the derivative of
the unchanged fixed→shifted comparison is literally the identity. -/
theorem actualSO3NativeFixedShiftDerivative_eq_id (hx : x ≠ 0)
    (q : ActualSO3NativeFixedQuotient x) :
    actualSO3NativeFixedShiftDerivative hx q = ContinuousLinearMap.id ℝ (ℝ × ℝ) := by
  letI := actualSO3NativeFixedQuotientChartedSpace hx
  letI := actualShiftQuotientChartedSpace hx
  letI := actualShiftQuotient_isManifold hx
  let E := actualSO3NativeFixedShiftHomeomorph hx
  letI : Nonempty (ActualShiftGaugeOrbitQuotient x) := ⟨E q⟩
  let c := actualShiftQuotientCoordinates hx
  have hC : ContMDiff IQ IQ ∞ c :=
    contMDiff_isOpenEmbedding (actualShiftQuotientCoordinates_openEmbedding hx)
  have h := mfderiv_comp q (hC.mdifferentiable (by simp) (E q))
    ((actualSO3NativeFixedShiftHomeomorph_smooth hx).mdifferentiable (by simp) q)
  change mfderiv IQ IQ (c ∘ E) q =
    (mfderiv IQ IQ c (E q)).comp (actualSO3NativeFixedShiftDerivative hx q) at h
  have heq : c ∘ E = actualSO3NativeFixedQuotientCoordinates hx :=
    funext (fun y => (actualSO3NativeFixedQuotientCoordinates_comparison hx y).symm)
  rw [heq,actualSO3NativeFixedQuotientCoordinates_derivative,
    actualShiftQuotientCoordinates_derivative] at h
  let d := actualSO3NativeFixedShiftDerivative hx q
  change ContinuousLinearMap.id ℝ (ℝ × ℝ) = (ContinuousLinearMap.id ℝ (ℝ × ℝ)).comp d at h
  exact (ContinuousLinearMap.id_comp d).symm.trans h.symm

theorem actualSO3NativeFixedQuotientTensor_radialCoefficient (A : NativeSO3CoadjointSpherePatch x hx)
    (q : ActualSO3NativeFixedQuotient x) (u v : ℝ × ℝ) :
    actualSO3NativeFixedQuotientTensor hx q ![u,v] = u.1*v.2-u.2*v.1 := by
  have h := actualSO3NativeFixedShift_form_pullback_eval A q u v
  change actualShiftQuotientSectionTensor A (actualSO3NativeFixedShiftHomeomorph hx q)
    ![actualSO3NativeFixedShiftDerivative hx q u,actualSO3NativeFixedShiftDerivative hx q v] =
      actualSO3NativeFixedQuotientTensor hx q ![u,v] at h
  rw [actualSO3NativeFixedShiftDerivative_eq_id] at h
  exact h.symm.trans (actualShiftQuotientSectionTensor_radialCoefficient A _ u v)

theorem actualSO3NativeFixedQuotientTensor_nondegenerate (A : NativeSO3CoadjointSpherePatch x hx)
    (q : ActualSO3NativeFixedQuotient x) (u : ℝ × ℝ)
    (hu : ∀ v : ℝ × ℝ, actualSO3NativeFixedQuotientTensor hx q ![u,v] = 0) : u = 0 := by
  have h₁ := hu (0,1)
  have h₂ := hu (1,0)
  rw [actualSO3NativeFixedQuotientTensor_radialCoefficient A] at h₁ h₂
  apply Prod.ext
  · change u.1 = 0
    simpa using h₁
  · change u.2 = 0
    simpa using h₂

theorem actualSO3NativeFixedQuotientTensor_eq_radialArea (A : NativeSO3CoadjointSpherePatch x hx)
    (q : ActualSO3NativeFixedQuotient x) :
    actualSO3NativeFixedQuotientTensor hx q = actualShiftQuotientRadialArea A := by
  apply ContinuousAlternatingMap.ext
  intro m
  have hm : ![m 0,m 1] = m := by
    funext i
    fin_cases i <;> rfl
  rw [← hm,actualSO3NativeFixedQuotientTensor_radialCoefficient A,actualShiftQuotientRadialArea_eval]

theorem actualSO3NativeFixedQuotient_extChartInverse_derivative (hx : x ≠ 0)
    (q : ActualSO3NativeFixedQuotient x) (t : ℝ × ℝ) :
    letI := actualSO3NativeFixedQuotientChartedSpace hx
    t ∈ (extChartAt IQ q).target →
      mfderiv IQ IQ (extChartAt IQ q).symm t = ContinuousLinearMap.id ℝ (ℝ × ℝ) := by
  letI := actualSO3NativeFixedQuotientChartedSpace hx
  letI := actualSO3NativeFixedQuotient_isManifold hx
  intro ht
  have h := mfderiv_extChartAt_comp_mfderivWithin_extChartAt_symm (I := IQ) ht
  have hF : mfderiv IQ IQ (extChartAt IQ q) ((extChartAt IQ q).symm t) =
      ContinuousLinearMap.id ℝ (ℝ × ℝ) := by
    rw [actualSO3NativeFixedQuotient_extChart_coordinates hx q]
    exact actualSO3NativeFixedQuotientCoordinates_derivative hx _
  rw [hF,ModelWithCorners.range_eq_univ,mfderivWithin_univ] at h
  let d : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ) := mfderiv IQ IQ (extChartAt IQ q).symm t
  change (ContinuousLinearMap.id ℝ (ℝ × ℝ)).comp d = ContinuousLinearMap.id ℝ (ℝ × ℝ) at h
  exact (ContinuousLinearMap.id_comp d).symm.trans h

/-- The same actual ordinary extended-chart pullback on the fixed quotient. -/
def actualSO3NativeFixedQuotientChartTensor (hx : x ≠ 0)
    (q : ActualSO3NativeFixedQuotient x) (t : ℝ × ℝ) : (ℝ × ℝ) [⋀^Fin 2]→L[ℝ] ℝ :=
  letI := actualSO3NativeFixedQuotientChartedSpace hx
  (actualSO3NativeFixedQuotientTensor hx ((extChartAt IQ q).symm t)).compContinuousLinearMap
    (mfderiv IQ IQ (extChartAt IQ q).symm t)

theorem actualSO3NativeFixedQuotientChartTensor_eq_radialArea (A : NativeSO3CoadjointSpherePatch x hx)
    (q : ActualSO3NativeFixedQuotient x) (t : ℝ × ℝ) :
    letI := actualSO3NativeFixedQuotientChartedSpace hx
    t ∈ (extChartAt IQ q).target →
      actualSO3NativeFixedQuotientChartTensor hx q t = actualShiftQuotientRadialArea A := by
  letI := actualSO3NativeFixedQuotientChartedSpace hx
  intro ht
  unfold actualSO3NativeFixedQuotientChartTensor
  rw [actualSO3NativeFixedQuotient_extChartInverse_derivative hx q t ht,
    actualSO3NativeFixedQuotientTensor_eq_radialArea A]
  apply ContinuousAlternatingMap.ext
  intro m
  rfl

theorem actualSO3NativeFixedQuotientChartTensor_smooth (A : NativeSO3CoadjointSpherePatch x hx)
    (q : ActualSO3NativeFixedQuotient x) :
    letI := actualSO3NativeFixedQuotientChartedSpace hx
    ContDiffOn ℝ ∞ (actualSO3NativeFixedQuotientChartTensor hx q) (extChartAt IQ q).target := by
  letI := actualSO3NativeFixedQuotientChartedSpace hx
  have h : ContDiff ℝ ∞ (fun _ : ℝ × ℝ => actualShiftQuotientRadialArea A) := contDiff_const
  exact h.contDiffOn.congr (fun t ht => actualSO3NativeFixedQuotientChartTensor_eq_radialArea A q t ht)

theorem actualSO3NativeFixedQuotientChartTensor_exteriorWithin_zero (hx : x ≠ 0)
    (q : ActualSO3NativeFixedQuotient x) (t : ℝ × ℝ) :
    letI := actualSO3NativeFixedQuotientChartedSpace hx
    t ∈ (extChartAt IQ q).target →
      ContinuousAlternatingMap.alternatizeUncurryFin
        (fderivWithin ℝ (actualSO3NativeFixedQuotientChartTensor hx q) (extChartAt IQ q).target t) = 0 :=
  fun _ => actualShiftQuotientModel_alternating_three_zero _

#print axioms actualSO3NativeFixedShiftDerivative_eq_id
#print axioms actualSO3NativeFixedQuotientTensor_radialCoefficient
#print axioms actualSO3NativeFixedQuotientTensor_nondegenerate
#print axioms actualSO3NativeFixedQuotientChartTensor_smooth
#print axioms actualSO3NativeFixedQuotientChartTensor_exteriorWithin_zero

end CannasHarness.Chapter24ActualSO3NativeFixedFormRadial
