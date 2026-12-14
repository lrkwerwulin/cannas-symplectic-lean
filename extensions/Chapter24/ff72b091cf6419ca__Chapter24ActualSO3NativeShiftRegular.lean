import CannasHarness.Chapter24ActualSO3AngularDualRegular

/-! Cannas da Silva §24.4, PDF p. 158:b002. Regularity of the literal signed native shift. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 65000

noncomputable section
open Set Function Matrix
open scoped Manifold ContDiff Matrix Matrix.Norms.Operator Topology

namespace CannasHarness.Chapter24ActualSO3NativeShiftRegular

open Chapter22ActualSO3GramIdentityChart Chapter22ActualSO3GramAtlas
  Chapter22ActualSO3GramAdjoint Chapter22ActualSO3CotangentLift
  Chapter22ActualSO3CotangentExterior Chapter22ActualSO3CotangentJoint
  Chapter22ActualSO3NativeAngular Chapter22ActualSO3CoadjointAngular Chapter22ActualSO3AxialRiesz
  Chapter24ActualSO3CoadjointNormalPlane Chapter24ActualSO3CoadjointLocalSphere
  Chapter24ActualSO3CoadjointRotatedAtlas Chapter24ActualSO3NativeKksMoment
  Chapter24ActualSO3ShiftedProduct Chapter24ActualSO3AngularRadiusRegular
  Chapter24ActualSO3AngularDualRegular

attribute [local instance] actualSO3GramChartedSpace actualSO3Gram_isManifold
local notation "IG" => (𝓘(ℝ,Skew))
local notation "IC" => (ModelWithCorners.prod (𝓘(ℝ,Position)) (𝓘(ℝ,Cov)))
local notation "IP" => (𝓘(ℝ,Position))
local notation "IDu" => (𝓘(ℝ,NativeSkewDual))
local notation "IR" => (𝓘(ℝ,ℝ))


variable {x : Position} {hx : x ≠ 0}
local notation "IO" => (𝓘(ℝ,OrthogonalPlane x))
local notation "IS" => (ModelWithCorners.prod IC IO)

/-- The same cotangent-native moment derivative on its model tangent W. -/
def nativeCotangentAngularDualD (q : NativeCotangent) : W →L[ℝ] NativeSkewDual :=
  mfderiv IC IDu actualSO3AngularDual q

/-- The literal derivative on this fixed actual atlas and product model. -/
def actualNativeShiftDifferential (A : NativeSO3CoadjointSpherePatch x hx)
    (z : ActualShiftSpace x) : ActualShiftTangent x →L[ℝ] NativeSkewDual :=
  letI := actualCoadjointRotatedChartedSpace A
  mfderiv IS IDu (@actualNativeShiftMoment x) z

private def actualShiftLeftMoment (z : ActualShiftSpace x) : NativeSkewDual :=
  actualSO3AngularDual z.1

private def actualShiftRightMoment (z : ActualShiftSpace x) : NativeSkewDual :=
  actualOrbitInclusionMoment z.2

private theorem actualShiftLeft_mdifferentiableAt
    (A : NativeSO3CoadjointSpherePatch x hx) (z : ActualShiftSpace x) :
    letI := actualCoadjointRotatedChartedSpace A
    MDifferentiableAt IS IDu (@actualShiftLeftMoment x) z := by
  letI := actualCoadjointRotatedChartedSpace A
  have hs := Chapter24ActualSO3CoadjointShiftRank.actualSO3AngularDual_smooth
  have hF : ContMDiff IS IC ∞ (@Prod.fst NativeCotangent (ActualAxialOrbit x)) := contMDiff_fst
  have h : ContMDiff IS IDu ∞ ((actualSO3AngularDual) ∘ Prod.fst) := hs.comp hF
  exact (h z).mdifferentiableAt (by simp)

private theorem actualShiftRight_mdifferentiableAt
    (A : NativeSO3CoadjointSpherePatch x hx) (z : ActualShiftSpace x) :
    letI := actualCoadjointRotatedChartedSpace A
    MDifferentiableAt IS IDu (@actualShiftRightMoment x) z := by
  letI := actualCoadjointRotatedChartedSpace A
  have hS : ContMDiff IS IO ∞ (@Prod.snd NativeCotangent (ActualAxialOrbit x)) := contMDiff_snd
  have h : ContMDiff IS IDu ∞ ((@actualOrbitInclusionMoment x) ∘ Prod.snd) :=
    (actualOrbitInclusionMoment_smooth A).comp hS
  exact (h z).mdifferentiableAt (by simp)

private theorem actualShiftLeft_on_cotangent
    (A : NativeSO3CoadjointSpherePatch x hx) (z : ActualShiftSpace x) (v : W) :
    letI := actualCoadjointRotatedChartedSpace A
    (show ActualShiftTangent x →L[ℝ] NativeSkewDual from
      mfderiv IS IDu (@actualShiftLeftMoment x) z) (v,0) = nativeCotangentAngularDualD z.1 v := by
  letI := actualCoadjointRotatedChartedSpace A
  let f : ActualShiftSpace x → NativeCotangent := Prod.fst
  let L := nativeCotangentAngularDualD z.1
  let P := ContinuousLinearMap.fst ℝ W (OrthogonalPlane x)
  have hF : HasMFDerivAt IS IC f z P := hasMFDerivAt_fst (I := IC) (I' := IO) z
  have hL : HasMFDerivAt IC IDu actualSO3AngularDual (f z) L :=
    ((Chapter24ActualSO3CoadjointShiftRank.actualSO3AngularDual_smooth z.1).mdifferentiableAt
      (by simp)).hasMFDerivAt
  have hh : HasMFDerivAt IS IDu (@actualShiftLeftMoment x) z (L.comp P) :=
    HasMFDerivAt.comp (I := IS) (I' := IC) (I'' := IDu)
      (f := f) (g := actualSO3AngularDual) z hL hF
  let T : ActualShiftTangent x →L[ℝ] NativeSkewDual :=
    mfderiv IS IDu (@actualShiftLeftMoment x) z
  have hd : T = L.comp P := hh.mfderiv
  change T (v,0) = L v
  have H := congrArg (fun U : ActualShiftTangent x →L[ℝ] NativeSkewDual => U (v,0)) hd
  change T (v,0) = L v at H
  exact H

private theorem actualShiftRight_on_cotangent
    (A : NativeSO3CoadjointSpherePatch x hx) (z : ActualShiftSpace x) (v : W) :
    letI := actualCoadjointRotatedChartedSpace A
    (mfderiv IS IDu (@actualShiftRightMoment x) z (v,0) : NativeSkewDual) = 0 := by
  letI := actualCoadjointRotatedChartedSpace A
  let f : ActualShiftSpace x → ActualAxialOrbit x := Prod.snd
  let R : OrthogonalPlane x →L[ℝ] NativeSkewDual :=
    mfderiv IO IDu (@actualOrbitInclusionMoment x) z.2
  let Q := ContinuousLinearMap.snd ℝ W (OrthogonalPlane x)
  have hF : HasMFDerivAt IS IO f z Q := hasMFDerivAt_snd (I := IC) (I' := IO) z
  have hR : HasMFDerivAt IO IDu (@actualOrbitInclusionMoment x) (f z) R :=
    (((actualOrbitInclusionMoment_smooth A) z.2).mdifferentiableAt (by simp)).hasMFDerivAt
  have hh : HasMFDerivAt IS IDu (@actualShiftRightMoment x) z (R.comp Q) :=
    HasMFDerivAt.comp (I := IS) (I' := IO) (I'' := IDu)
      (f := f) (g := @actualOrbitInclusionMoment x) z hR hF
  have hVal := congrArg (fun T : ActualShiftTangent x →L[ℝ] NativeSkewDual => T (v,0)) hh.mfderiv
  exact hVal.trans (map_zero R)

/-- The actual derivative restricted to the original native cotangent
factor is exactly the original angular dual differential. -/
theorem actualNativeShiftDifferential_cotangent
    (A : NativeSO3CoadjointSpherePatch x hx) (z : ActualShiftSpace x) (v : W) :
    actualNativeShiftDifferential A z (v,0) =
      nativeCotangentAngularDualD z.1 v := by
  letI := actualCoadjointRotatedChartedSpace A
  change (mfderiv IS IDu ((@actualShiftLeftMoment x) - (@actualShiftRightMoment x)) z
    (v,0) : NativeSkewDual) = _
  rw [mfderiv_sub (actualShiftLeft_mdifferentiableAt A z) (actualShiftRight_mdifferentiableAt A z)]
  let L : ActualShiftTangent x →L[ℝ] NativeSkewDual :=
    mfderiv IS IDu (@actualShiftLeftMoment x) z
  let K : ActualShiftTangent x →L[ℝ] NativeSkewDual :=
    mfderiv IS IDu (@actualShiftRightMoment x) z
  change (Sub.sub (L (v,0)) (K (v,0)) : NativeSkewDual) = _
  have hL : L (v,0) = nativeCotangentAngularDualD z.1 v :=
    actualShiftLeft_on_cotangent A z v
  have hK : K (v,0) = 0 := actualShiftRight_on_cotangent A z v
  rw [hL,hK]
  exact sub_zero (nativeCotangentAngularDualD z.1 v)

private theorem actualShiftZero_angular_nonzero (hx : x ≠ 0)
    (z : ActualShiftSpace x) (hz : actualNativeShiftMoment z = 0) :
    actualNativeAngularMomentum z.1 ≠ 0 := by
  have hr := actualAngularRadiusSquare_pos_of_shift_zero hx z.1 z.2 hz
  intro h
  simp [actualAngularRadiusSquare,h] at hr

/-- Literal zero of the shifted angular moment is regular on the
actual native product whenever the reference coadjoint orbit is nonzero. -/
theorem actualNativeShiftMoment_zero_regular (A : NativeSO3CoadjointSpherePatch x hx)
    (z : ActualShiftSpace x) (hz : actualNativeShiftMoment z = 0) :
    letI := actualCoadjointRotatedChartedSpace A
    Surjective (mfderiv IS IDu (@actualNativeShiftMoment x) z) := by
  letI := actualCoadjointRotatedChartedSpace A
  change Surjective (actualNativeShiftDifferential A z)
  have hn := actualShiftZero_angular_nonzero hx z hz
  intro ξ
  obtain ⟨v,hv⟩ := actualAngularDualDifferential_surjective z.1 hn ξ
  refine ⟨(v,0),?_⟩
  exact (actualNativeShiftDifferential_cotangent A z v).trans hv


/-- The splitting can be taken wholly in the physical cotangent factor;
no new independent orbit normal is used. -/
theorem actualNativeShiftDifferential_exists_supported_rightInverse
    (A : NativeSO3CoadjointSpherePatch x hx) (z : ActualShiftSpace x)
    (hz : actualNativeShiftMoment z = 0) :
    ∃ J : NativeSkewDual →L[ℝ] ActualShiftTangent x,
      RightInverse J (actualNativeShiftDifferential A z) ∧ ∀ ξ, (J ξ).2 = 0 := by
  letI := actualCoadjointRotatedChartedSpace A
  have hn := actualShiftZero_angular_nonzero hx z hz
  letI : FiniteDimensional ℝ NativeSkewDual :=
    actualDualAxialIdentification.toLinearEquiv.finiteDimensional
  let L := nativeCotangentAngularDualD z.1
  have htop : L.range = ⊤ :=
    LinearMap.range_eq_top_of_surjective L.toLinearMap (actualAngularDualDifferential_surjective z.1 hn)
  obtain ⟨J,hJ⟩ := ContinuousLinearMap.exists_rightInverse_of_surjective
    (𝕜 := ℝ) (E := W) (F := NativeSkewDual) L htop
  refine ⟨(ContinuousLinearMap.inl ℝ W (OrthogonalPlane x)).comp J,?_,fun _ => rfl⟩
  intro ξ
  change actualNativeShiftDifferential A z (J ξ,0) = ξ
  exact (actualNativeShiftDifferential_cotangent A z (J ξ)).trans
    (congrArg (fun T : NativeSkewDual →L[ℝ] NativeSkewDual => T ξ) hJ)

#print axioms actualNativeShiftDifferential_cotangent
#print axioms actualNativeShiftMoment_zero_regular
#print axioms actualNativeShiftDifferential_exists_supported_rightInverse

end CannasHarness.Chapter24ActualSO3NativeShiftRegular
