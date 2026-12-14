import CannasHarness.Chapter24ActualSO3NativeShiftSectionCoefficient
import Mathlib.Analysis.Normed.Module.Alternating.Uncurry.Fin

/-! Cannas da Silva §24.4 (printed p. 150, PDF p. 158:b002).
The actual quotient tensor is nondegenerate, smoothly represented in its
original radial chart, and has zero literal chart exterior differential. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 110000

noncomputable section
open Set Function Matrix
open scoped Matrix Matrix.Norms.Operator Manifold ContDiff Topology

namespace CannasHarness.Chapter24ActualSO3NativeShiftQuotientClosed

open Chapter22ActualSO3CotangentLift Chapter24ActualSO3CoadjointLocalSphere
  Chapter24ActualSO3NativeShiftFree Chapter24ActualSO3NativeShiftGaugeSection
  Chapter24ActualSO3NativeShiftGaugeOrbitTopology Chapter24ActualSO3NativeShiftGaugeLocalSmooth
  Chapter24ActualSO3NativeShiftLevelAtlas Chapter24ActualSO3NativeShiftSmoothQuotient
  Chapter24ActualSO3NativeShiftOrbitKernel Chapter24ActualSO3NativeShiftFormInvariance
  Chapter24ActualSO3NativeShiftSectionDescent Chapter24ActualSO3NativeShiftSectionCoefficient

variable {x : Position} {hx : x ≠ 0}
local notation "IQ" => (𝓘(ℝ,ℝ × ℝ))
local notation "IL" => (𝓘(ℝ,ActualShiftLevelModel))

/-- Nondegeneracy follows directly from true projection surjectivity and
the literal radical equality on the original regular level. -/
theorem actualShiftQuotientSectionTensor_nondegenerate
    (A : NativeSO3CoadjointSpherePatch x hx) (q : ActualShiftGaugeOrbitQuotient x)
    (a : ℝ × ℝ) (ha : ∀ b : ℝ × ℝ, actualShiftQuotientSectionTensor A q ![a,b] = 0) :
    a = 0 := by
  let z := actualShiftQuotientFixedSection hx q
  let p := actualShiftQuotientProjection x
  let d := actualShiftQuotientNativeDerivative A z
  have hQ : p z = q := actualShiftQuotientFixedSection_rightInverse hx q
  have hD : Surjective d := actualShiftQuotientProjection_mfderiv_surjective A z
  obtain ⟨u,hu⟩ := hD a
  have hRad : ∀ w : ActualShiftLevelModel, actualShiftLevelNativeForm A z ![u,w] = 0 := by
    intro w
    have h := actualShiftQuotientSectionTensor_pullback_eval A z u w
    change actualShiftQuotientSectionTensor A (p z) ![d u,d w] =
      actualShiftLevelNativeForm A z ![u,w] at h
    rw [hQ,hu] at h
    exact h.symm.trans (ha (d w))
  have hzero : u ∈ d.ker :=
    (actualShiftLevelNativeForm_radical_iff_quotient_kernel A z u).mp hRad
  exact hu.symm.trans hzero

/-- A fixed representative of the actual standard radial alternating
form. Its coefficient, shown below, is derived and not stipulated. -/
def actualShiftQuotientRadialArea (A : NativeSO3CoadjointSpherePatch x hx) :
    (ℝ × ℝ) [⋀^Fin 2]→L[ℝ] ℝ :=
  actualShiftQuotientSectionTensor A
    (actualShiftQuotientProjection x (actualShiftGaugeSection hx ⟨1,zero_lt_one⟩ 0))

theorem actualShiftQuotientRadialArea_eval
    (A : NativeSO3CoadjointSpherePatch x hx) (a b : ℝ × ℝ) :
    actualShiftQuotientRadialArea A ![a,b] = a.1*b.2-a.2*b.1 :=
  actualShiftQuotientSectionTensor_radialCoefficient A _ a b

theorem actualShiftQuotientSectionTensor_eq_radialArea
    (A : NativeSO3CoadjointSpherePatch x hx) (q : ActualShiftGaugeOrbitQuotient x) :
    actualShiftQuotientSectionTensor A q = actualShiftQuotientRadialArea A := by
  apply ContinuousAlternatingMap.ext
  intro m
  have h : ![m 0,m 1] = m := by
    funext j
    fin_cases j <;> rfl
  rw [← h,actualShiftQuotientSectionTensor_radialCoefficient,actualShiftQuotientRadialArea_eval]

/-- True derivative of the actual inverse chart on its entire extended
target, verified by the chart chain identity and the actual forward derivative. -/
theorem actualShiftQuotient_extChartInverse_derivative
    (hx : x ≠ 0) (q : ActualShiftGaugeOrbitQuotient x) (t : ℝ × ℝ) :
    letI := actualShiftQuotientChartedSpace hx
    t ∈ (extChartAt IQ q).target →
    mfderiv IQ IQ (extChartAt IQ q).symm t = ContinuousLinearMap.id ℝ (ℝ × ℝ) := by
  letI := actualShiftQuotientChartedSpace hx
  letI := actualShiftQuotient_isManifold hx
  intro ht
  have h := mfderiv_extChartAt_comp_mfderivWithin_extChartAt_symm (I := IQ) ht
  have hF : mfderiv IQ IQ (extChartAt IQ q) ((extChartAt IQ q).symm t) =
      ContinuousLinearMap.id ℝ (ℝ × ℝ) := by
    rw [actualShiftQuotient_extChart_coordinates hx q]
    exact actualShiftQuotientCoordinates_derivative hx ((extChartAt IQ q).symm t)
  rw [hF,ModelWithCorners.range_eq_univ,mfderivWithin_univ] at h
  let d : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ) := mfderiv IQ IQ (extChartAt IQ q).symm t
  change (ContinuousLinearMap.id ℝ (ℝ × ℝ)).comp d = ContinuousLinearMap.id ℝ (ℝ × ℝ) at h
  exact (ContinuousLinearMap.id_comp d).symm.trans h

/-- The genuine ordinary pullback of λ into a true extended chart. -/
def actualShiftQuotientChartTensor (A : NativeSO3CoadjointSpherePatch x hx)
    (q : ActualShiftGaugeOrbitQuotient x) (t : ℝ × ℝ) :
    (ℝ × ℝ) [⋀^Fin 2]→L[ℝ] ℝ :=
  letI := actualShiftQuotientChartedSpace hx
  (actualShiftQuotientSectionTensor A ((extChartAt IQ q).symm t)).compContinuousLinearMap
    (mfderiv IQ IQ (extChartAt IQ q).symm t)

theorem actualShiftQuotientChartTensor_eq_radialArea
    (A : NativeSO3CoadjointSpherePatch x hx) (q : ActualShiftGaugeOrbitQuotient x) (t : ℝ × ℝ) :
    letI := actualShiftQuotientChartedSpace hx
    t ∈ (extChartAt IQ q).target →
    actualShiftQuotientChartTensor A q t = actualShiftQuotientRadialArea A := by
  letI := actualShiftQuotientChartedSpace hx
  intro ht
  unfold actualShiftQuotientChartTensor
  rw [actualShiftQuotient_extChartInverse_derivative hx q t ht,
    actualShiftQuotientSectionTensor_eq_radialArea]
  apply ContinuousAlternatingMap.ext
  intro m
  rfl

/-- Actual smooth ordinary form coefficients in every true extended chart. -/
theorem actualShiftQuotientChartTensor_smooth
    (A : NativeSO3CoadjointSpherePatch x hx) (q : ActualShiftGaugeOrbitQuotient x) :
    letI := actualShiftQuotientChartedSpace hx
    ContDiffOn ℝ ∞ (actualShiftQuotientChartTensor A q) (extChartAt IQ q).target := by
  letI := actualShiftQuotientChartedSpace hx
  have h : ContDiff ℝ ∞ (fun _ : ℝ × ℝ => actualShiftQuotientRadialArea A) := contDiff_const
  exact h.contDiffOn.congr (fun t ht => actualShiftQuotientChartTensor_eq_radialArea A q t ht)

/-- The true reduced tangent model has dimension two, so every continuous
alternating three-tensor on it is zero. -/
theorem actualShiftQuotientModel_alternating_three_zero
    (η : (ℝ × ℝ) [⋀^Fin 3]→L[ℝ] ℝ) : η = 0 := by
  have hd : Module.finrank ℝ (ℝ × ℝ) = 2 := by rw [Module.finrank_prod,Module.finrank_self]
  apply ContinuousAlternatingMap.ext
  intro v
  have hdep : ¬ LinearIndependent ℝ v := by
    intro h
    have hdim := h.fintype_card_le_finrank
    rw [hd] at hdim
    norm_num at hdim
  exact η.toAlternatingMap.map_linearDependent v hdep

/-- Actual chartwise ordinary exterior derivative: stock alternatization of
the Fréchet derivative within the literal extended chart domain. -/
theorem actualShiftQuotientChartTensor_exteriorWithin_zero
    (A : NativeSO3CoadjointSpherePatch x hx) (q : ActualShiftGaugeOrbitQuotient x) (t : ℝ × ℝ) :
    letI := actualShiftQuotientChartedSpace hx
    t ∈ (extChartAt IQ q).target →
    ContinuousAlternatingMap.alternatizeUncurryFin
      (fderivWithin ℝ (actualShiftQuotientChartTensor A q) (extChartAt IQ q).target t) = 0 :=
  fun _ => actualShiftQuotientModel_alternating_three_zero _

#print axioms actualShiftQuotientSectionTensor_nondegenerate
#print axioms actualShiftQuotientRadialArea_eval
#print axioms actualShiftQuotient_extChartInverse_derivative
#print axioms actualShiftQuotientChartTensor_eq_radialArea
#print axioms actualShiftQuotientChartTensor_smooth
#print axioms actualShiftQuotientChartTensor_exteriorWithin_zero

end CannasHarness.Chapter24ActualSO3NativeShiftQuotientClosed
