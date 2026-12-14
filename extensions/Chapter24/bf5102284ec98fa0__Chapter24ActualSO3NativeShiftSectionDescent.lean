import CannasHarness.Chapter24ActualSO3NativeShiftFormInvariance

/-! Cannas da Silva §24.4 (printed p. 150, PDF p. 158:b002).
Exact pullback of the original signed tensor from the actual smooth orbit
quotient, using the true fixed-frame representative section. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 125000

noncomputable section
open Set Function Matrix
open scoped Matrix Matrix.Norms.Operator Manifold ContDiff Topology

namespace CannasHarness.Chapter24ActualSO3NativeShiftSectionDescent

open Chapter22ActualSO3GramIdentityChart Chapter22ActualSO3GramAtlas
  Chapter22ActualSO3CotangentLift Chapter24ActualSO3CoadjointNormalPlane
  Chapter24ActualSO3CoadjointLocalSphere Chapter24ActualSO3NativeShiftFree
  Chapter24ActualSO3NativeShiftGaugeFrame Chapter24ActualSO3NativeShiftGaugeSection
  Chapter24ActualSO3NativeShiftGaugeOrbitFibers Chapter24ActualSO3NativeShiftGaugeOrbitTopology
  Chapter24ActualSO3NativeShiftLevelAtlas Chapter24ActualSO3NativeShiftSmoothQuotient
  Chapter24ActualSO3NativeShiftOrbitKernel Chapter24ActualSO3NativeShiftFormInvariance

attribute [local instance] actualSO3GramChartedSpace actualSO3Gram_isManifold

variable {x : Position} {hx : x ≠ 0}
local notation "IL" => (𝓘(ℝ,ActualShiftLevelModel))
local notation "IQ" => (𝓘(ℝ,ℝ × ℝ))

private theorem actualTwo_subLeft
    {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (a : V [⋀^Fin 2]→L[ℝ] ℝ) (u v w : V) :
    a ![u-v,w] = a ![u,w] - a ![v,w] := by
  have h (t : V) : Function.update (![u,w] : Fin 2 → V) (0 : Fin 2) t = ![t,w] := by
    funext i
    fin_cases i
    · exact Function.update_self _ _ _
    · exact Function.update_of_ne (by decide : (1 : Fin 2) ≠ 0) t _
  simpa only [h] using a.map_update_sub ![u,w] (0 : Fin 2) u v

private theorem actualTwo_subRight
    {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (a : V [⋀^Fin 2]→L[ℝ] ℝ) (u v w : V) :
    a ![u,v-w] = a ![u,v] - a ![u,w] := by
  have h (t : V) : Function.update (![u,v] : Fin 2 → V) (1 : Fin 2) t = ![u,t] := by
    funext i
    fin_cases i
    · exact Function.update_of_ne (by decide : (0 : Fin 2) ≠ 1) t _
    · exact Function.update_self _ _ _
  simpa only [h] using a.map_update_sub ![u,v] (1 : Fin 2) v w

private theorem actualTwo_flip
    {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (a : V [⋀^Fin 2]→L[ℝ] ℝ) (u v : V) :
    a ![v,u] = -a ![u,v] := by
  have h : (![u,v] : Fin 2 → V) ∘ Equiv.swap (0 : Fin 2) 1 = ![v,u] := by
    funext i
    fin_cases i
    · change (![u,v] : Fin 2 → V) (Equiv.swap (0 : Fin 2) 1 0) = _
      exact congrArg (![u,v] : Fin 2 → V) (Equiv.swap_apply_left (0 : Fin 2) 1)
    · change (![u,v] : Fin 2 → V) (Equiv.swap (0 : Fin 2) 1 1) = _
      exact congrArg (![u,v] : Fin 2 → V) (Equiv.swap_apply_right (0 : Fin 2) 1)
  have ha := a.toAlternatingMap.map_swap ![u,v] (by decide : (0 : Fin 2) ≠ 1)
  change a ((![u,v] : Fin 2 → V) ∘ Equiv.swap (0 : Fin 2) 1) = -a ![u,v] at ha
  rwa [h] at ha

/-- Actual horizontal pullback values at a fixed original point do not
depend on the two lifts through the true dπ. -/
theorem actualShiftLevelNativeForm_lift_independent
    (A : NativeSO3CoadjointSpherePatch x hx) (z : ActualShiftedZero x)
    (u v u' v' : ActualShiftLevelModel)
    (hu : actualShiftQuotientNativeDerivative A z u = actualShiftQuotientNativeDerivative A z u')
    (hv : actualShiftQuotientNativeDerivative A z v = actualShiftQuotientNativeDerivative A z v') :
    actualShiftLevelNativeForm A z ![u,v] = actualShiftLevelNativeForm A z ![u',v'] := by
  let d := actualShiftQuotientNativeDerivative A z
  let a := actualShiftLevelNativeForm A z
  change d u = d u' at hu
  change d v = d v' at hv
  have hu' : u-u' ∈ d.ker := by
    change d (u-u') = 0
    rw [map_sub,hu,sub_self]
  have hv' : v-v' ∈ d.ker := by
    change d (v-v') = 0
    rw [map_sub,hv,sub_self]
  have h1 : a ![u-u',v] = 0 :=
    (actualShiftLevelNativeForm_radical_iff_quotient_kernel A z (u-u')).mpr hu' v
  have h2' : a ![v-v',u'] = 0 :=
    (actualShiftLevelNativeForm_radical_iff_quotient_kernel A z (v-v')).mpr hv' u'
  have h2 : a ![u',v-v'] = 0 := by
    rw [actualTwo_flip,h2',neg_zero]
  rw [actualTwo_subLeft] at h1
  rw [actualTwo_subRight] at h2
  exact (sub_eq_zero.mp h1).trans (sub_eq_zero.mp h2)

/-- The actual projection differential commutes with the intrinsic
derivative of the original fixed rotation. -/
theorem actualShiftQuotientNativeDerivative_fixedRotation
    (A : NativeSO3CoadjointSpherePatch x hx) (g : G) (z : ActualShiftedZero x) :
    (actualShiftQuotientNativeDerivative A (actualShiftLevelFixedRotation g z)).comp
      (actualShiftLevelFixedRotationDerivative A g z) = actualShiftQuotientNativeDerivative A z := by
  letI := actualShiftLevelChartedSpace A
  letI := actualShiftQuotientChartedSpace hx
  let p := actualShiftQuotientProjection x
  let f := actualShiftLevelFixedRotation (x := x) g
  have hf : MDifferentiableAt IL IL f z :=
    (actualShiftLevelFixedRotation_smooth A g).mdifferentiableAt (by simp)
  have hp : MDifferentiableAt IL IQ p (f z) :=
    (actualShiftQuotientProjection_smooth A).mdifferentiableAt (by simp)
  have h := mfderiv_comp (I := IL) (I' := IL) (I'' := IQ) (f := f) (g := p) z hp hf
  rw [show p ∘ f = p from actualShiftLevelProjection_fixedRotation g] at h
  exact h.symm

/-- Actual distinguished fixed-frame representative of the original quotient. -/
def actualShiftQuotientFixedSection (hx : x ≠ 0) :
    ActualShiftGaugeOrbitQuotient x → ActualShiftedZero x :=
  actualShiftQuotientSectionAtFrame hx (actualShiftGaugeFixedFrame hx)

theorem actualShiftQuotientFixedSection_smooth
    (A : NativeSO3CoadjointSpherePatch x hx) :
    letI := actualShiftLevelChartedSpace A
    letI := actualShiftQuotientChartedSpace hx
    ContMDiff IQ IL ∞ (actualShiftQuotientFixedSection hx) :=
  actualShiftQuotientSectionAtFrame_smooth A (actualShiftGaugeFixedFrame hx)

theorem actualShiftQuotientFixedSection_rightInverse (hx : x ≠ 0) :
    RightInverse (actualShiftQuotientFixedSection hx) (actualShiftQuotientProjection x) :=
  actualShiftQuotientSectionAtFrame_rightInverse hx (actualShiftGaugeFixedFrame hx)

/-- The same actual rotation that matches the two frames sends the genuine
fixed representative over the quotient point back to the original point. -/
theorem actualShiftQuotientFixedSection_rotate
    (hx : x ≠ 0) (z : ActualShiftedZero x) :
    actualShiftLevelFixedRotation ((actualShiftGaugeFrame hx z) * (actualShiftGaugeFixedFrame hx)⁻¹)
      (actualShiftQuotientFixedSection hx (actualShiftQuotientProjection x z)) = z := by
  letI := actualShiftedZeroMulAction x
  change (actualShiftGaugeFrame hx z * (actualShiftGaugeFixedFrame hx)⁻¹) •
    actualShiftQuotientSectionAtFrame hx (actualShiftGaugeFixedFrame hx)
      (actualShiftQuotientProjection x z) = z
  rw [actualShiftQuotientSection_fixed]
  exact actualShiftGaugeSection_actualOrbit hx z

def actualShiftQuotientFixedSectionDerivative
    (A : NativeSO3CoadjointSpherePatch x hx) (q : ActualShiftGaugeOrbitQuotient x) :
    (ℝ × ℝ) →L[ℝ] ActualShiftLevelModel :=
  letI := actualShiftLevelChartedSpace A
  letI := actualShiftQuotientChartedSpace hx
  mfderiv IQ IL (actualShiftQuotientFixedSection hx) q

theorem actualShiftQuotientFixedSectionDerivative_rightInverse
    (A : NativeSO3CoadjointSpherePatch x hx) (q : ActualShiftGaugeOrbitQuotient x) :
    RightInverse (actualShiftQuotientFixedSectionDerivative A q)
      (actualShiftQuotientNativeDerivative A (actualShiftQuotientFixedSection hx q)) := by
  letI := actualShiftLevelChartedSpace A
  letI := actualShiftQuotientChartedSpace hx
  let S := actualShiftQuotientFixedSection hx
  let p := actualShiftQuotientProjection x
  have hs : MDifferentiableAt IQ IL S q :=
    (actualShiftQuotientFixedSection_smooth A).mdifferentiableAt (by simp)
  have hp : MDifferentiableAt IL IQ p (S q) :=
    (actualShiftQuotientProjection_smooth A).mdifferentiableAt (by simp)
  have h := mfderiv_comp (I := IQ) (I' := IL) (I'' := IQ) (f := S) (g := p) q hp hs
  rw [show p ∘ S = id from funext (actualShiftQuotientFixedSection_rightInverse hx),mfderiv_id] at h
  intro v
  exact congrArg (fun L : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ) => L v) h.symm

/-- The actual continuous alternating two-tensor on the original smooth
quotient: pull back the original level tensor by its genuine smooth section. -/
def actualShiftQuotientSectionTensor
    (A : NativeSO3CoadjointSpherePatch x hx) (q : ActualShiftGaugeOrbitQuotient x) :
    (ℝ × ℝ) [⋀^Fin 2]→L[ℝ] ℝ :=
  (actualShiftLevelNativeForm A (actualShiftQuotientFixedSection hx q)).compContinuousLinearMap
    (actualShiftQuotientFixedSectionDerivative A q)

/-- Literal pullback identity on true tangent representatives at every
original level point. The two tangent lifts are transported from the smooth
section by an actual fixed rotation, and their difference is vertical. -/
theorem actualShiftQuotientSectionTensor_pullback_eval
    (A : NativeSO3CoadjointSpherePatch x hx) (z : ActualShiftedZero x)
    (u v : ActualShiftLevelModel) :
    let d := actualShiftQuotientNativeDerivative A z
    actualShiftQuotientSectionTensor A (actualShiftQuotientProjection x z) ![d u,d v] =
      actualShiftLevelNativeForm A z ![u,v] := by
  let q := actualShiftQuotientProjection x z
  let y := actualShiftQuotientFixedSection hx q
  let g := actualShiftGaugeFrame hx z * (actualShiftGaugeFixedFrame hx)⁻¹
  let R := actualShiftLevelFixedRotation (x := x) g
  let dR := actualShiftLevelFixedRotationDerivative A g y
  let dS := actualShiftQuotientFixedSectionDerivative A q
  let d := actualShiftQuotientNativeDerivative A z
  let e := actualShiftQuotientNativeDerivative A y
  have hR : R y = z := actualShiftQuotientFixedSection_rotate hx z
  have hS : RightInverse dS e := actualShiftQuotientFixedSectionDerivative_rightInverse A q
  have hD := actualShiftQuotientNativeDerivative_fixedRotation A g y
  change (actualShiftQuotientNativeDerivative A (R y)).comp dR = e at hD
  rw [hR] at hD
  have hTransport (a : ActualShiftLevelModel) : d (dR (dS (d a))) = d a := by
    calc
      _ = e (dS (d a)) := congrArg (fun t : ActualShiftLevelModel →L[ℝ] (ℝ × ℝ) =>
        t (dS (d a))) hD
      _ = _ := hS (d a)
  have hInvariant := actualShiftLevelNativeForm_fixedRotation_eval A g y (dS (d u)) (dS (d v))
  change actualShiftLevelNativeForm A (R y) ![dR (dS (d u)),dR (dS (d v))] =
      actualShiftLevelNativeForm A y ![dS (d u),dS (d v)] at hInvariant
  rw [hR] at hInvariant
  calc
    _ = actualShiftLevelNativeForm A y ![dS (d u),dS (d v)] :=
      actualAlternatingTwo_pullback_eval (actualShiftLevelNativeForm A y) dS (d u) (d v)
    _ = actualShiftLevelNativeForm A z ![dR (dS (d u)),dR (dS (d v))] := hInvariant.symm
    _ = _ := actualShiftLevelNativeForm_lift_independent A z
      (dR (dS (d u))) (dR (dS (d v))) u v (hTransport u) (hTransport v)

/-- Equality of the actual alternating tensors after pullback by the
true smooth orbit projection. This is not just a pointwise quotient type
construction: every base point is a point of the original orbit manifold. -/
theorem actualShiftQuotientSectionTensor_pullback
    (A : NativeSO3CoadjointSpherePatch x hx) (z : ActualShiftedZero x) :
    (actualShiftQuotientSectionTensor A (actualShiftQuotientProjection x z)).compContinuousLinearMap
      (actualShiftQuotientNativeDerivative A z) = actualShiftLevelNativeForm A z := by
  apply ContinuousAlternatingMap.ext
  intro m
  have hm : ![m 0,m 1] = m := by
    funext i
    fin_cases i <;> rfl
  rw [← hm,actualAlternatingTwo_pullback_eval,actualShiftQuotientSectionTensor_pullback_eval]

#print axioms actualShiftLevelNativeForm_lift_independent
#print axioms actualShiftQuotientNativeDerivative_fixedRotation
#print axioms actualShiftQuotientFixedSection_smooth
#print axioms actualShiftQuotientFixedSection_rotate
#print axioms actualShiftQuotientFixedSectionDerivative_rightInverse
#print axioms actualShiftQuotientSectionTensor_pullback_eval
#print axioms actualShiftQuotientSectionTensor_pullback

end CannasHarness.Chapter24ActualSO3NativeShiftSectionDescent
