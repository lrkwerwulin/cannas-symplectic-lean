import CannasHarness.Chapter24ActualSO3AngularRadiusRegular

/-! Cannas da Silva §24.4, PDF p. 158:b002. Regularity of the actual
nonzero angular moment on the original native cotangent manifold. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 65000

noncomputable section
open Set Function Matrix
open scoped Manifold ContDiff Matrix Matrix.Norms.Operator Topology

namespace CannasHarness.Chapter24ActualSO3AngularVectorRegular

open Chapter22ActualSO3GramIdentityChart Chapter22ActualSO3GramAtlas
  Chapter22ActualSO3GramAdjoint Chapter22ActualSO3CotangentLift
  Chapter22ActualSO3CotangentExterior Chapter22ActualSO3CotangentJoint
  Chapter22ActualSO3NativeAngular Chapter22ActualSO3CoadjointAngular Chapter22ActualSO3AxialRiesz
  Chapter24ActualSO3CoadjointNormalPlane Chapter24ActualSO3CoadjointLocalSphere
  Chapter24ActualSO3CoadjointRotatedAtlas Chapter24ActualSO3NativeKksMoment
  Chapter24ActualSO3ShiftedProduct Chapter24ActualSO3AngularRadiusRegular

attribute [local instance] actualSO3GramChartedSpace actualSO3Gram_isManifold
local notation "IG" => (𝓘(ℝ,Skew))
local notation "IC" => (ModelWithCorners.prod (𝓘(ℝ,Position)) (𝓘(ℝ,Cov)))
local notation "IP" => (𝓘(ℝ,Position))
local notation "IDu" => (𝓘(ℝ,NativeSkewDual))
local notation "IR" => (𝓘(ℝ,ℝ))

private theorem actualAngularAxial_smooth : ContMDiff IC IP ∞ actualNativeAngularMomentum := by
  let R : NativeSkewDual →L[ℝ] Position := actualDualAxialIdentification.symm.toContinuousLinearMap
  have hEq : actualNativeAngularMomentum = R ∘ actualSO3AngularDual := by
    funext q
    change actualNativeAngularMomentum q = actualDualAxialIdentification.symm (actualSO3AngularDual q)
    rw [actualAngularDual_in_axial_Riesz,actualDualAxialIdentification.symm_apply_apply]
  rw [hEq]
  exact R.contDiff.contMDiff.comp Chapter24ActualSO3CoadjointShiftRank.actualSO3AngularDual_smooth

/-- This is the derivative in the native cotangent tangent, with target the
literal oriented axial coordinates of the original angular momentum. -/
def actualAngularAxialDifferential (q : NativeCotangent) : W →L[ℝ] Position :=
  mfderiv IC IP actualNativeAngularMomentum q

/-- The same base-only scale which gives the squared-radius normal also
gives the full radial vector of the original moment derivative. -/
theorem actualAngularAxialDifferential_radial (q : NativeCotangent) :
    actualAngularAxialDifferential q (q.proj,0) = actualNativeAngularMomentum q := by
  let f := actualAngularBaseScale q
  have hF : MDifferentiableAt IR IC f 1 := by
    let c : Cov := q.snd
    have h₁ : ContDiff ℝ ∞ (fun t : ℝ => t • q.proj) := contDiff_id.smul contDiff_const
    have h₂ : ContDiff ℝ ∞ (fun _ : ℝ => c) := contDiff_const
    exact ((cotPack_smooth.comp (h₁.prodMk h₂).contMDiff) 1).mdifferentiableAt (by simp)
  have hD := mfderiv_comp (1 : ℝ)
    ((actualAngularAxial_smooth (f 1)).mdifferentiableAt (by simp)) hF
  change mfderiv IR IP (actualNativeAngularMomentum ∘ f) 1 =
    (mfderiv IC IP actualNativeAngularMomentum (f 1)).comp (mfderiv IR IC f 1) at hD
  have hm : (actualNativeAngularMomentum ∘ f) =
      fun t : ℝ => t • actualNativeAngularMomentum q := funext (actualAngularBaseScale_momentum q)
  have hf : f 1 = q := actualAngularBaseScale_one q
  have hf' : mfderiv IR IC f 1 =
      ContinuousLinearMap.toSpanSingleton ℝ ((q.proj,(0 : Cov)) : W) :=
    actualAngularBaseScale_derivative q
  let y := actualNativeAngularMomentum q
  have hL : HasFDerivAt (fun t : ℝ => t • y) (ContinuousLinearMap.toSpanSingleton ℝ y) 1 :=
    (ContinuousLinearMap.toSpanSingleton ℝ y).hasFDerivAt
  rw [hm,hf,hf',mfderiv_eq_fderiv,hL.fderiv] at hD
  have h := congrArg (fun T : ℝ →L[ℝ] Position => T 1) hD
  change (1 : ℝ) • y = actualAngularAxialDifferential q ((1 : ℝ) • (q.proj,0)) at h
  simpa only [one_smul] using h.symm

/-- The perpendicular angular directions come from the actual derivative of
the physical rotation orbit through q, not from an abstract range hypothesis. -/
theorem actualAngularAxialDifferential_orbit (q : NativeCotangent) :
    (actualAngularAxialDifferential q).comp (mfderiv IG IC (actualSO3Orbit q) 1) =
      mfderiv IG IP (actualAxialCoadjointOrbit (actualNativeAngularMomentum q)) 1 := by
  have hEq : actualNativeAngularMomentum ∘ actualSO3Orbit q =
      actualAxialCoadjointOrbit (actualNativeAngularMomentum q) := by
    funext g
    change actualNativeAngularMomentum (nativeCotangentRotation g q) =
      actualDualAxialIdentification.symm
        (actualSO3Coadjoint g (actualDualAxialIdentification (actualNativeAngularMomentum q)))
    rw [actualPrintedAngularMomentum_rotation,actualCoadjoint_is_original_rotation,
      actualDualAxialIdentification.symm_apply_apply]
  have hOne : actualSO3Orbit q (1 : G) = q := nativeCotangentRotation_one q
  have h := mfderiv_comp (1 : G)
    ((actualAngularAxial_smooth (actualSO3Orbit q 1)).mdifferentiableAt (by simp))
    (((actualSO3Orbit_isSmooth q) 1).mdifferentiableAt (by simp))
  rw [hEq,hOne] at h
  exact h.symm

/-- At every nonzero angular moment, its genuine differential has full
three-dimensional range: the orbit plane plus the base-scale direction. -/
theorem actualAngularAxialDifferential_surjective (q : NativeCotangent)
    (hq : actualNativeAngularMomentum q ≠ 0) :
    Surjective (actualAngularAxialDifferential q) := by
  let y := actualNativeAngularMomentum q
  have hy : inner ℝ y y ≠ 0 := inner_self_ne_zero.mpr hq
  intro w
  let c := inner ℝ y w / inner ℝ y y
  let wp := w - c • y
  have hp : inner ℝ y wp = 0 := by
    dsimp only [wp,c]
    rw [inner_sub_right,inner_smul_right,div_mul_cancel₀ _ hy,sub_self]
  have hmem : wp ∈ Set.range (fun B : Skew =>
      (show Position from mfderiv IG IP (actualAxialCoadjointOrbit y) 1 B)) := by
    rw [actualAxialCoadjointOrbit_range_one y hq]
    exact hp
  obtain ⟨B,hB⟩ := hmem
  let v : W := mfderiv IG IC (actualSO3Orbit q) 1 B
  have hv : actualAngularAxialDifferential q v = wp :=
    (congrArg (fun T : Skew →L[ℝ] Position => T B)
      (actualAngularAxialDifferential_orbit q)).trans hB
  refine ⟨v + c • ((q.proj,(0 : Cov)) : W),?_⟩
  rw [map_add,map_smul,hv,actualAngularAxialDifferential_radial]
  change (w - c • y) + c • y = w
  exact sub_add_cancel w (c • y)

#print axioms actualAngularAxialDifferential_radial
#print axioms actualAngularAxialDifferential_orbit
#print axioms actualAngularAxialDifferential_surjective

end CannasHarness.Chapter24ActualSO3AngularVectorRegular
