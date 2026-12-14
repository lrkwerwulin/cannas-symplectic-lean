import CannasHarness.Chapter24ActualSO3ShiftedProduct

/-! Cannas da Silva §24.4, PDF p. 158:b002. The actual physical
base-only scaling of the original cotangent angular momentum gives the
normal direction to its nonzero squared-radius level. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 180000

noncomputable section
open Set Function Matrix
open scoped Manifold ContDiff Matrix Matrix.Norms.Operator Topology

namespace CannasHarness.Chapter24ActualSO3AngularRadiusRegular

open Chapter22ActualSO3GramIdentityChart Chapter22ActualSO3GramAtlas
  Chapter22ActualSO3GramAdjoint Chapter22ActualSO3CotangentLift
  Chapter22ActualSO3CotangentExterior Chapter22ActualSO3CotangentJoint
  Chapter22ActualSO3NativeAngular Chapter22ActualSO3CoadjointAngular Chapter22ActualSO3AxialRiesz
  Chapter24ActualSO3CoadjointNormalPlane Chapter24ActualSO3CoadjointLocalSphere
  Chapter24ActualSO3CoadjointRotatedAtlas Chapter24ActualSO3AmbientKks
  Chapter24ActualSO3NativeKksMoment Chapter24ActualSO3ShiftedProduct

attribute [local instance] actualSO3GramChartedSpace actualSO3Gram_isManifold
local notation "IC" => (ModelWithCorners.prod (𝓘(ℝ,Position)) (𝓘(ℝ,Cov)))
local notation "IW" => (𝓘(ℝ,W))
local notation "IP" => (𝓘(ℝ,Position))
local notation "IDu" => (𝓘(ℝ,NativeSkewDual))
local notation "IR" => (𝓘(ℝ,ℝ))

/-- The genuine squared Euclidean radius of the original angular momentum. -/
def actualAngularRadiusSquare (q : NativeCotangent) : ℝ :=
  inner ℝ (actualNativeAngularMomentum q) (actualNativeAngularMomentum q)

private theorem actualAngularAxial_smooth :
    ContMDiff IC IP ∞ actualNativeAngularMomentum := by
  let R : NativeSkewDual → Position := actualDualAxialIdentification.symm
  have hR : IsBoundedLinearMap ℝ R :=
    (IsBoundedLinearMap.isLinearMap_and_continuous_iff_isBoundedLinearMap (𝕜 := ℝ) R).mp
      ⟨actualDualAxialIdentification.symm.toLinearEquiv.toLinearMap.isLinear,
        actualDualAxialIdentification.symm.continuous⟩
  have hEq : actualNativeAngularMomentum = R ∘ actualSO3AngularDual := by
    funext q
    change actualNativeAngularMomentum q = actualDualAxialIdentification.symm (actualSO3AngularDual q)
    rw [actualAngularDual_in_axial_Riesz,actualDualAxialIdentification.symm_apply_apply]
  rw [hEq]
  exact hR.contDiff.contMDiff.comp Chapter24ActualSO3CoadjointShiftRank.actualSO3AngularDual_smooth

theorem actualAngularRadiusSquare_smooth : ContMDiff IC IR ∞ actualAngularRadiusSquare :=
  actualAxialRadiusSquare_smooth.contMDiff.comp actualAngularAxial_smooth

/-- This is the physical position scale, with the actual covector coordinate
left fixed, not a simultaneous phase-space dilation. -/
def actualAngularBaseScale (q : NativeCotangent) (t : ℝ) : NativeCotangent :=
  cotPack (t • q.proj,q.snd)

theorem actualAngularBaseScale_one (q : NativeCotangent) : actualAngularBaseScale q 1 = q := by
  unfold actualAngularBaseScale
  rw [one_smul]
  exact cotPack_coords q

private theorem bookCross_left_scale (t : ℝ) (a b : Position) :
    bookCross (t • a) b = t • bookCross a b := by
  ext i
  fin_cases i <;> simp [bookCross,PiLp.smul_apply,smul_eq_mul] <;> ring

theorem actualAngularBaseScale_momentum (q : NativeCotangent) (t : ℝ) :
    actualNativeAngularMomentum (actualAngularBaseScale q t) = t • actualNativeAngularMomentum q := by
  change bookCross (t • q.proj) (rieszVector q.snd) =
    t • bookCross q.proj (rieszVector q.snd)
  exact bookCross_left_scale t q.proj (rieszVector q.snd)

theorem actualAngularBaseScale_radius (q : NativeCotangent) (t : ℝ) :
    actualAngularRadiusSquare (actualAngularBaseScale q t) = t^2 * actualAngularRadiusSquare q := by
  unfold actualAngularRadiusSquare
  rw [actualAngularBaseScale_momentum,inner_smul_left,inner_smul_right]
  simp only [RCLike.conj_to_real]
  ring

private theorem actualAngular_cotPack_derivative (z : W) :
    mfderiv IW IC cotPack z = ContinuousLinearMap.id ℝ W := by
  have h := mfderivWithin_range_extChartAt_symm (I := IC) (x := cotPack z)
  rw [ModelWithCorners.range_eq_univ IC,mfderivWithin_univ,
    preferredNativeCotangentChart_inverse,cotangent_extChart_coordinates,cotCoords_pack] at h
  exact h

/-- True native tangent at unit physical scale. -/
theorem actualAngularBaseScale_derivative (q : NativeCotangent) :
    mfderiv IR IC (actualAngularBaseScale q) 1 =
      ContinuousLinearMap.toSpanSingleton ℝ ((q.proj,(0 : Cov)) : W) := by
  let f : ℝ → W := fun t => (t • q.proj,q.snd)
  have hx : HasDerivAt (fun t : ℝ => t • q.proj) q.proj 1 := by
    simpa only [id,one_smul] using (hasDerivAt_id (1 : ℝ)).smul_const q.proj
  let c : Cov := q.snd
  have hc : HasDerivAt (fun _ : ℝ => c) 0 1 := hasDerivAt_const (1 : ℝ) c
  have hf : HasFDerivAt f (ContinuousLinearMap.toSpanSingleton ℝ ((q.proj,(0 : Cov)) : W)) 1 := by
    have h := hx.hasFDerivAt.prodMk hc.hasFDerivAt
    have he : (ContinuousLinearMap.toSpanSingleton ℝ q.proj).prod
        (ContinuousLinearMap.toSpanSingleton ℝ (0 : Cov)) =
        ContinuousLinearMap.toSpanSingleton ℝ ((q.proj,(0 : Cov)) : W) := by
      apply ContinuousLinearMap.ext
      intro t
      rfl
    rwa [he] at h
  have hmd := hf.hasMFDerivAt
  change mfderiv IR IC (cotPack ∘ f) 1 = _
  rw [mfderiv_comp (1 : ℝ) ((cotPack_smooth (f 1)).mdifferentiableAt (by simp))
    hmd.mdifferentiableAt,actualAngular_cotPack_derivative,hmd.mfderiv]
  apply ContinuousLinearMap.ext
  intro t
  rfl

def actualAngularRadiusDifferential (q : NativeCotangent) : W →L[ℝ] ℝ :=
  mfderiv IC IR actualAngularRadiusSquare q

/-- The genuine cotangent coordinates transport the same native derivative
to the derivative of the actual radius in its Euclidean chart. -/
theorem actualAngularRadiusSquare_chart_derivative (q : NativeCotangent) :
    HasFDerivAt (actualAngularRadiusSquare ∘ cotPack) (actualAngularRadiusDifferential q) (cotCoords q) := by
  let z := cotCoords q
  have hs := actualAngularRadiusSquare_smooth.comp cotPack_smooth
  have hmd := (hs z).mdifferentiableAt (by simp)
  have hd := mfderiv_comp z ((actualAngularRadiusSquare_smooth (cotPack z)).mdifferentiableAt (by simp))
    ((cotPack_smooth z).mdifferentiableAt (by simp))
  have hEq : cotPack z = q := cotPack_coords q
  rw [hEq,actualAngular_cotPack_derivative] at hd
  have h := hmd.hasMFDerivAt
  rw [hd] at h
  have hc : (mfderiv IC IR actualAngularRadiusSquare q).comp (ContinuousLinearMap.id ℝ W) =
      actualAngularRadiusDifferential q := by
    apply ContinuousLinearMap.ext
    intro v
    rfl
  rw [hc] at h
  exact h.hasFDerivAt

/-- This is the derivative on the same genuine cotangent vector, and the
factor of two comes from squared radius, not an arbitrary regularity premise. -/
theorem actualAngularRadiusDifferential_radial (q : NativeCotangent) :
    actualAngularRadiusDifferential q (q.proj,0) = 2 * actualAngularRadiusSquare q := by
  let f := actualAngularBaseScale q
  have hF : MDifferentiableAt IR IC f 1 := by
    let c : Cov := q.snd
    have h1 : ContDiff ℝ ∞ (fun t : ℝ => t • q.proj) := contDiff_id.smul contDiff_const
    have h2 : ContDiff ℝ ∞ (fun _ : ℝ => c) := contDiff_const
    have h : ContDiff ℝ ∞ (fun t : ℝ => (t • q.proj,c)) := h1.prodMk h2
    exact ((cotPack_smooth.comp h.contMDiff) 1).mdifferentiableAt (by simp)
  have hD := mfderiv_comp (1 : ℝ)
    ((actualAngularRadiusSquare_smooth (f 1)).mdifferentiableAt (by simp)) hF
  change mfderiv IR IR (actualAngularRadiusSquare ∘ f) 1 =
    (mfderiv IC IR actualAngularRadiusSquare (f 1)).comp (mfderiv IR IC f 1) at hD
  have hb : (actualAngularRadiusSquare ∘ f) = fun t : ℝ => t^2 * actualAngularRadiusSquare q :=
    funext (actualAngularBaseScale_radius q)
  have hf : f 1 = q := actualAngularBaseScale_one q
  have hm : mfderiv IR IC f 1 =
      ContinuousLinearMap.toSpanSingleton ℝ ((q.proj,(0 : Cov)) : W) :=
    actualAngularBaseScale_derivative q
  have hR : HasDerivAt (fun t : ℝ => t^2 * actualAngularRadiusSquare q)
      (2 * actualAngularRadiusSquare q) 1 := by
    have h1 := hasDerivAt_id (1 : ℝ)
    have hpow : HasDerivAt (fun t : ℝ => t^2) 2 1 := by
      have hh := HasDerivAt.mul h1 h1
      change HasDerivAt (fun t : ℝ => t*t) ((1 : ℝ)*1+1*1) 1 at hh
      norm_num at hh
      simpa only [pow_two] using hh
    exact hpow.mul_const (actualAngularRadiusSquare q)
  rw [hb,hf,hm,mfderiv_eq_fderiv,hR.hasFDerivAt.fderiv] at hD
  have hEval := congrArg (fun T : ℝ →L[ℝ] ℝ => T 1) hD
  change (1 : ℝ) • (2 * actualAngularRadiusSquare q) =
    actualAngularRadiusDifferential q ((1 : ℝ) • ((q.proj,(0 : Cov)) : W)) at hEval
  simpa only [one_smul] using hEval.symm

/-- The shifted zero points for a genuine nonzero orbit meet the positive
radius branch, with no separate cotangent nonzero assumption. -/
theorem actualAngularRadiusSquare_pos_of_shift_zero {x : Position} (hx : x ≠ 0)
    (q : NativeCotangent) (p : ActualAxialOrbit x)
    (hz : actualNativeShiftMoment (q,p) = 0) : 0 < actualAngularRadiusSquare q := by
  change actualSO3AngularDual q - actualDualAxialIdentification p.val = 0 at hz
  have hd : actualSO3AngularDual q = actualDualAxialIdentification p.val := sub_eq_zero.mp hz
  rw [actualAngularDual_in_axial_Riesz] at hd
  have hm : actualNativeAngularMomentum q = p.val := actualDualAxialIdentification.injective hd
  have hval : rotationCLM (actualOrbitRepresentative p) x = p.val :=
    congrArg Subtype.val (actualOrbitRepresentative_center p)
  have hp : p.val ≠ 0 := by
    intro e
    apply hx
    exact (rotationDiffeomorph (actualOrbitRepresentative p)).injective
      (hval.trans (e.trans ((rotationCLM (actualOrbitRepresentative p)).map_zero).symm))
  have hμ : actualNativeAngularMomentum q ≠ 0 := by rwa [hm]
  exact real_inner_self_pos.mpr hμ

/-- The exact physical right inverse normalized by the true squared radius. -/
def actualAngularRadiusNormal (q : NativeCotangent) : ℝ →L[ℝ] W :=
  (ContinuousLinearMap.id ℝ ℝ).smulRight
    (((2 * actualAngularRadiusSquare q)⁻¹ : ℝ) • ((q.proj,(0 : Cov)) : W))

theorem actualAngularRadiusNormal_rightInverse (q : NativeCotangent)
    (hq : 0 < actualAngularRadiusSquare q) :
    RightInverse (actualAngularRadiusNormal q) (actualAngularRadiusDifferential q) := by
  intro c
  change actualAngularRadiusDifferential q
    (c • ((2 * actualAngularRadiusSquare q)⁻¹ • ((q.proj,(0 : Cov)) : W))) = c
  rw [map_smul,map_smul,actualAngularRadiusDifferential_radial,smul_eq_mul,smul_eq_mul,
    inv_mul_cancel₀ (ne_of_gt (mul_pos (by norm_num : (0 : ℝ) < 2) hq)),mul_one]

/-- The native scalar derivative is genuinely onto and has the explicit
radial complement to its actual kernel on the positive level. -/
def actualAngularRadiusSplit (q : NativeCotangent) (hq : 0 < actualAngularRadiusSquare q) :
    W ≃L[ℝ] ℝ × (actualAngularRadiusDifferential q).ker :=
  ContinuousLinearEquiv.equivOfRightInverse (actualAngularRadiusDifferential q)
    (actualAngularRadiusNormal q) (actualAngularRadiusNormal_rightInverse q hq)

theorem actualAngularRadiusDifferential_surjective
    (q : NativeCotangent) (hq : 0 < actualAngularRadiusSquare q) :
    Surjective (actualAngularRadiusDifferential q) :=
  (actualAngularRadiusNormal_rightInverse q hq).surjective

theorem actualAngularRadiusSplit_components (q : NativeCotangent)
    (hq : 0 < actualAngularRadiusSquare q) (v : W) :
    (actualAngularRadiusSplit q hq v).1 = actualAngularRadiusDifferential q v ∧
    ((actualAngularRadiusSplit q hq v).2 : W) =
      v - (actualAngularRadiusDifferential q v / (2 * actualAngularRadiusSquare q)) •
        ((q.proj,(0 : Cov)) : W) := by
  refine ⟨rfl,?_⟩
  change v - actualAngularRadiusNormal q (actualAngularRadiusDifferential q v) = _
  simp only [actualAngularRadiusNormal,ContinuousLinearMap.smulRight_apply,
    ContinuousLinearMap.id_apply,smul_smul,div_eq_mul_inv]

#print axioms actualAngularRadiusSquare_smooth
#print axioms actualAngularBaseScale_momentum
#print axioms actualAngularBaseScale_radius
#print axioms actualAngularBaseScale_derivative
#print axioms actualAngularRadiusSquare_chart_derivative
#print axioms actualAngularRadiusDifferential_radial
#print axioms actualAngularRadiusSquare_pos_of_shift_zero
#print axioms actualAngularRadiusNormal_rightInverse
#print axioms actualAngularRadiusDifferential_surjective
#print axioms actualAngularRadiusSplit_components

end CannasHarness.Chapter24ActualSO3AngularRadiusRegular
