import CannasHarness.Chapter24ActualSO3NativeFixedFormRestriction

/-! Cannas da Silva §24.4, printed p. 150. The actual comparison pulls back
the shifted reduced form to the independent original fixed-section form;
the latter pulls back to the original cotangent restriction along its true projection. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 135000

noncomputable section
open Set Function Matrix
open scoped Matrix Matrix.Norms.Operator Manifold ContDiff Topology

namespace CannasHarness.Chapter24ActualSO3NativeFixedFormComparison

open Chapter22ActualSO3GramIdentityChart Chapter22ActualSO3GramAtlas
  Chapter22ActualSO3CotangentLift
  Chapter24ActualSO3CoadjointLocalSphere Chapter24ActualSO3NativeShiftFree
  Chapter24ActualSO3NativeShiftGaugeFrame Chapter24ActualSO3NativeShiftGaugeSection
  Chapter24ActualSO3NativeShiftGaugeOrbitTopology Chapter24ActualSO3NativeShiftLevelAtlas
  Chapter24ActualSO3NativeShiftSmoothQuotient Chapter24ActualSO3NativeShiftOrbitKernel
  Chapter24ActualSO3NativeShiftFormInvariance Chapter24ActualSO3NativeShiftSectionDescent
  Chapter24ActualSO3NativeFixedCoadjointLevel Chapter24ActualSO3NativeFixedShiftComparison
  Chapter24ActualSO3NativeFixedLevelAtlas Chapter24ActualSO3NativeFixedQuotientSmooth
  Chapter24ActualSO3NativeFixedFormRestriction

attribute [local instance] actualSO3GramChartedSpace actualSO3Gram_isManifold

variable {x : Position} {hx : x ≠ 0}
local notation "IP" => (𝓘(ℝ,Position))
local notation "IL" => (𝓘(ℝ,ActualShiftLevelModel))
local notation "IQ" => (𝓘(ℝ,ℝ × ℝ))

theorem actualSO3NativeFixedShift_projection_commutes (hx : x ≠ 0) :
    actualShiftQuotientProjection x ∘ actualSO3NativeFixedLevelEmbed x =
      actualSO3NativeFixedShiftHomeomorph hx ∘ actualSO3NativeFixedQuotientProjection x :=
  funext (fun p => (actualSO3NativeFixedShiftHomeomorph_mk hx p).symm)

theorem actualSO3NativeFixedShift_sections_commute (hx : x ≠ 0) :
    actualSO3NativeFixedLevelEmbed x ∘ actualSO3NativeFixedQuotientSection hx =
      actualShiftQuotientFixedSection hx ∘ actualSO3NativeFixedShiftHomeomorph hx := by
  funext q
  let y := actualSO3NativeFixedShiftHomeomorph hx q
  let v := actualShiftGaugeOrbitHomeomorph hx y
  change actualSO3NativeFixedLevelEmbed x (actualSO3NativeFixedRadialSection hx v) =
    actualShiftQuotientSectionAtFrame hx (actualShiftGaugeFixedFrame hx) y
  exact (actualSO3NativeFixedRadialSection_embed hx v).trans
    (actualShiftQuotientSection_fixed hx y).symm

def actualSO3NativeFixedQuotientProjectionDerivative (hx : x ≠ 0)
    (p : ActualSO3NativeFixedLevel x) : Position →L[ℝ] (ℝ × ℝ) :=
  letI := actualSO3NativeFixedLevelChartedSpace hx
  letI := actualSO3NativeFixedQuotientChartedSpace hx
  mfderiv IP IQ (actualSO3NativeFixedQuotientProjection x) p

def actualSO3NativeFixedQuotientSectionDerivative (hx : x ≠ 0)
    (q : ActualSO3NativeFixedQuotient x) : (ℝ × ℝ) →L[ℝ] Position :=
  letI := actualSO3NativeFixedLevelChartedSpace hx
  letI := actualSO3NativeFixedQuotientChartedSpace hx
  mfderiv IQ IP (actualSO3NativeFixedQuotientSection hx) q

def actualSO3NativeFixedShiftDerivative (hx : x ≠ 0)
    (q : ActualSO3NativeFixedQuotient x) : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ) :=
  letI := actualSO3NativeFixedQuotientChartedSpace hx
  letI := actualShiftQuotientChartedSpace hx
  mfderiv IQ IQ (actualSO3NativeFixedShiftHomeomorph hx) q

theorem actualSO3NativeFixedShift_projectionDerivative_commutes
    (A : NativeSO3CoadjointSpherePatch x hx) (p : ActualSO3NativeFixedLevel x) :
    (actualShiftQuotientNativeDerivative A (actualSO3NativeFixedLevelEmbed x p)).comp
        (actualSO3NativeFixedLevelEmbedDerivative A p) =
      (actualSO3NativeFixedShiftDerivative hx (actualSO3NativeFixedQuotientProjection x p)).comp
        (actualSO3NativeFixedQuotientProjectionDerivative hx p) := by
  letI := actualSO3NativeFixedLevelChartedSpace hx
  letI := actualShiftLevelChartedSpace A
  letI := actualSO3NativeFixedQuotientChartedSpace hx
  letI := actualShiftQuotientChartedSpace hx
  let j := actualSO3NativeFixedLevelEmbed x
  let f := actualSO3NativeFixedQuotientProjection x
  let s := actualShiftQuotientProjection x
  let E := actualSO3NativeFixedShiftHomeomorph hx
  have hleft := mfderiv_comp p
    ((actualShiftQuotientProjection_smooth A).mdifferentiable (by simp) (j p))
    ((actualSO3NativeFixedLevelEmbed_smooth A).mdifferentiable (by simp) p)
  have hright := mfderiv_comp p
    ((actualSO3NativeFixedShiftHomeomorph_smooth hx).mdifferentiable (by simp) (f p))
    ((actualSO3NativeFixedQuotientProjection_smooth A).mdifferentiable (by simp) p)
  change mfderiv IP IQ (s ∘ j) p =
    (actualShiftQuotientNativeDerivative A (j p)).comp (actualSO3NativeFixedLevelEmbedDerivative A p) at hleft
  change mfderiv IP IQ (E ∘ f) p =
    (actualSO3NativeFixedShiftDerivative hx (f p)).comp (actualSO3NativeFixedQuotientProjectionDerivative hx p)
    at hright
  rw [actualSO3NativeFixedShift_projection_commutes hx] at hleft
  exact hleft.symm.trans hright

theorem actualSO3NativeFixedShift_sectionDerivative_commutes
    (A : NativeSO3CoadjointSpherePatch x hx) (q : ActualSO3NativeFixedQuotient x) :
    (actualSO3NativeFixedLevelEmbedDerivative A (actualSO3NativeFixedQuotientSection hx q)).comp
        (actualSO3NativeFixedQuotientSectionDerivative hx q) =
      (actualShiftQuotientFixedSectionDerivative A (actualSO3NativeFixedShiftHomeomorph hx q)).comp
        (actualSO3NativeFixedShiftDerivative hx q) := by
  letI := actualSO3NativeFixedLevelChartedSpace hx
  letI := actualShiftLevelChartedSpace A
  letI := actualSO3NativeFixedQuotientChartedSpace hx
  letI := actualShiftQuotientChartedSpace hx
  let j := actualSO3NativeFixedLevelEmbed x
  let f := actualSO3NativeFixedQuotientSection hx
  let s := actualShiftQuotientFixedSection hx
  let E := actualSO3NativeFixedShiftHomeomorph hx
  have hleft := mfderiv_comp q
    ((actualSO3NativeFixedLevelEmbed_smooth A).mdifferentiable (by simp) (f q))
    ((actualSO3NativeFixedQuotientSection_smooth A).mdifferentiable (by simp) q)
  have hright := mfderiv_comp q
    ((actualShiftQuotientFixedSection_smooth A).mdifferentiable (by simp) (E q))
    ((actualSO3NativeFixedShiftHomeomorph_smooth hx).mdifferentiable (by simp) q)
  change mfderiv IQ IL (j ∘ f) q =
    (actualSO3NativeFixedLevelEmbedDerivative A (f q)).comp (actualSO3NativeFixedQuotientSectionDerivative hx q)
    at hleft
  change mfderiv IQ IL (s ∘ E) q =
    (actualShiftQuotientFixedSectionDerivative A (E q)).comp (actualSO3NativeFixedShiftDerivative hx q)
    at hright
  rw [actualSO3NativeFixedShift_sections_commute hx] at hleft
  exact hleft.symm.trans hright

/-- Independent original quotient form, using the physical fixed-side
right-section and the original restricted cotangent form. -/
def actualSO3NativeFixedQuotientTensor (hx : x ≠ 0)
    (q : ActualSO3NativeFixedQuotient x) : (ℝ × ℝ) [⋀^Fin 2]→L[ℝ] ℝ :=
  (actualSO3NativeFixedLevelTensor hx (actualSO3NativeFixedQuotientSection hx q)).compContinuousLinearMap
    (actualSO3NativeFixedQuotientSectionDerivative hx q)

theorem actualSO3NativeFixedShift_form_pullback_eval
    (A : NativeSO3CoadjointSpherePatch x hx) (q : ActualSO3NativeFixedQuotient x)
    (u v : ℝ × ℝ) :
    let E := actualSO3NativeFixedShiftHomeomorph hx
    let d := actualSO3NativeFixedShiftDerivative hx q
    actualShiftQuotientSectionTensor A (E q) ![d u,d v] =
      actualSO3NativeFixedQuotientTensor hx q ![u,v] := by
  let e := actualSO3NativeFixedShiftHomeomorph hx q
  let p := actualSO3NativeFixedQuotientSection hx q
  let j := actualSO3NativeFixedLevelEmbed x
  let s := actualShiftQuotientFixedSection hx
  let d := actualSO3NativeFixedShiftDerivative hx q
  let dJ := actualSO3NativeFixedLevelEmbedDerivative A p
  let dF := actualSO3NativeFixedQuotientSectionDerivative hx q
  let dS := actualShiftQuotientFixedSectionDerivative A e
  have hP : j p = s e :=
    congrFun (actualSO3NativeFixedShift_sections_commute hx) q
  have hD (w : ℝ × ℝ) : dJ (dF w) = dS (d w) :=
    congrArg (fun L : (ℝ × ℝ) →L[ℝ] ActualShiftLevelModel => L w)
      (actualSO3NativeFixedShift_sectionDerivative_commutes A q)
  change (actualShiftLevelNativeForm A (s e)).compContinuousLinearMap dS ![d u,d v] =
    (actualSO3NativeFixedLevelTensor hx p).compContinuousLinearMap dF ![u,v]
  rw [actualAlternatingTwo_pullback_eval, actualAlternatingTwo_pullback_eval,
    ← hD u, ← hD v, ← hP]
  exact actualSO3NativeFixedLevelEmbed_signed_eval A p (dF u) (dF v)

theorem actualSO3NativeFixedShift_form_pullback
    (A : NativeSO3CoadjointSpherePatch x hx) (q : ActualSO3NativeFixedQuotient x) :
    (actualShiftQuotientSectionTensor A (actualSO3NativeFixedShiftHomeomorph hx q)).compContinuousLinearMap
      (actualSO3NativeFixedShiftDerivative hx q) = actualSO3NativeFixedQuotientTensor hx q := by
  apply ContinuousAlternatingMap.ext
  intro m
  have hm : ![m 0,m 1] = m := by
    funext i
    fin_cases i <;> rfl
  rw [← hm,actualAlternatingTwo_pullback_eval]
  exact actualSO3NativeFixedShift_form_pullback_eval A q (m 0) (m 1)

theorem actualSO3NativeFixedQuotientTensor_projection_pullback_eval
    (A : NativeSO3CoadjointSpherePatch x hx) (p : ActualSO3NativeFixedLevel x)
    (u v : Position) :
    let f := actualSO3NativeFixedQuotientProjection x
    let d := actualSO3NativeFixedQuotientProjectionDerivative hx p
    actualSO3NativeFixedQuotientTensor hx (f p) ![d u,d v] =
      actualSO3NativeFixedLevelTensor hx p ![u,v] := by
  let q := actualSO3NativeFixedQuotientProjection x p
  let z := actualSO3NativeFixedLevelEmbed x p
  let ds := actualShiftQuotientNativeDerivative A z
  let dj := actualSO3NativeFixedLevelEmbedDerivative A p
  let df := actualSO3NativeFixedQuotientProjectionDerivative hx p
  let dE := actualSO3NativeFixedShiftDerivative hx q
  have hQ : actualShiftQuotientProjection x z = actualSO3NativeFixedShiftHomeomorph hx q :=
    congrFun (actualSO3NativeFixedShift_projection_commutes hx) p
  have hD (w : Position) : ds (dj w) = dE (df w) :=
    congrArg (fun L : Position →L[ℝ] (ℝ × ℝ) => L w)
      (actualSO3NativeFixedShift_projectionDerivative_commutes A p)
  change actualSO3NativeFixedQuotientTensor hx q ![df u,df v] =
    actualSO3NativeFixedLevelTensor hx p ![u,v]
  calc
    _ = actualShiftQuotientSectionTensor A (actualSO3NativeFixedShiftHomeomorph hx q)
        ![dE (df u),dE (df v)] :=
      (actualSO3NativeFixedShift_form_pullback_eval A q (df u) (df v)).symm
    _ = actualShiftLevelNativeForm A z ![dj u,dj v] := by
      rw [← hQ, ← hD u, ← hD v]
      exact actualShiftQuotientSectionTensor_pullback_eval A z (dj u) (dj v)
    _ = _ := actualSO3NativeFixedLevelEmbed_signed_eval A p u v

theorem actualSO3NativeFixedQuotientTensor_projection_pullback
    (A : NativeSO3CoadjointSpherePatch x hx) (p : ActualSO3NativeFixedLevel x) :
    (actualSO3NativeFixedQuotientTensor hx (actualSO3NativeFixedQuotientProjection x p)).compContinuousLinearMap
      (actualSO3NativeFixedQuotientProjectionDerivative hx p) = actualSO3NativeFixedLevelTensor hx p := by
  apply ContinuousAlternatingMap.ext
  intro m
  have hm : ![m 0,m 1] = m := by
    funext i
    fin_cases i <;> rfl
  rw [← hm,actualAlternatingTwo_pullback_eval]
  exact actualSO3NativeFixedQuotientTensor_projection_pullback_eval A p (m 0) (m 1)

#print axioms actualSO3NativeFixedShift_projectionDerivative_commutes
#print axioms actualSO3NativeFixedShift_sectionDerivative_commutes
#print axioms actualSO3NativeFixedShift_form_pullback
#print axioms actualSO3NativeFixedQuotientTensor_projection_pullback

end CannasHarness.Chapter24ActualSO3NativeFixedFormComparison
