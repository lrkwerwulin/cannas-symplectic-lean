import CannasHarness.Chapter24ActualSO3ShiftedProduct

/-! Concrete §24.4 local zero-graph coordinates on the actual positive cap.
A smooth coordinate shear exhibits the exact local zero set as the graph of
the projected moment over the same genuine angular radius level. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 180000

noncomputable section
open Set Function Matrix
open scoped Manifold ContDiff Matrix Matrix.Norms.Operator Topology

namespace CannasHarness.Chapter24ActualSO3ShiftedZeroChart

open Chapter22ActualSO3GramIdentityChart Chapter22ActualSO3GramAtlas
  Chapter22ActualSO3GramAdjoint Chapter22ActualSO3CotangentLift
  Chapter22ActualSO3CotangentExterior Chapter22ActualSO3NativeAngular
  Chapter22ActualSO3CoadjointAngular Chapter22ActualSO3AxialRiesz
  Chapter24ActualSO3CoadjointNormalPlane Chapter24ActualSO3CoadjointLocalSphere
  Chapter24ActualSO3CoadjointRotatedAtlas Chapter24ActualSO3NativeKksMoment
  Chapter24ActualSO3ShiftedProduct

attribute [local instance] actualSO3GramChartedSpace actualSO3Gram_isManifold
local notation "IC" => (ModelWithCorners.prod (𝓘(ℝ,Position)) (𝓘(ℝ,Cov)))
local notation "IW" => (𝓘(ℝ,W))
local notation "IDu" => (𝓘(ℝ,NativeSkewDual))

variable {x : Position} {hx : x ≠ 0}
local notation "IO" => (𝓘(ℝ,OrthogonalPlane x))

/-- The original cotangent momentum in the literal rotated axial chart. -/
def actualShiftCapAngular (g : G) (z : W) : Position :=
  rotationCLM g⁻¹ (actualNativeAngularMomentum (cotPack z))

theorem actualShiftCapAngular_smooth (g : G) : ContDiff ℝ ∞ (actualShiftCapAngular g) := by
  let L : NativeSkewDual → Position := actualDualAxialIdentification.symm
  have hL : IsBoundedLinearMap ℝ L :=
    (IsBoundedLinearMap.isLinearMap_and_continuous_iff_isBoundedLinearMap (𝕜 := ℝ) L).mp
      ⟨actualDualAxialIdentification.symm.toLinearEquiv.toLinearMap.isLinear,
        actualDualAxialIdentification.symm.continuous⟩
  have hA : ContMDiff IW IDu ∞ (actualSO3AngularDual ∘ cotPack) :=
    Chapter24ActualSO3CoadjointShiftRank.actualSO3AngularDual_smooth.comp cotPack_smooth
  have he : actualShiftCapAngular g = rotationCLM g⁻¹ ∘ L ∘ actualSO3AngularDual ∘ cotPack := by
    funext z
    change rotationCLM g⁻¹ (actualNativeAngularMomentum (cotPack z)) =
      rotationCLM g⁻¹ (actualDualAxialIdentification.symm (actualSO3AngularDual (cotPack z)))
    rw [actualAngularDual_in_axial_Riesz,actualDualAxialIdentification.symm_apply_apply]
  rw [he]
  exact (rotationCLM g⁻¹).contDiff.comp (hL.contDiff.comp hA.contDiff)

def actualShiftProjectedMoment (x : Position) (hx : x ≠ 0) (g : G) (z : W) : OrthogonalPlane x :=
  axialPlaneProjection x hx (actualShiftCapAngular g z)

/-- Genuine smooth ambient shear and its explicit inverse in the actual
cotangent/rotated-cap coordinates. It fixes every original base coordinate. -/
def actualShiftZeroChartShear (x : Position) (hx : x ≠ 0) (g : G) :
    Diffeomorph 𝓘(ℝ,ActualShiftTangent x) 𝓘(ℝ,ActualShiftTangent x)
      (ActualShiftTangent x) (ActualShiftTangent x) ∞ where
  toFun z := (z.1,z.2 - actualShiftProjectedMoment x hx g z.1)
  invFun z := (z.1,z.2 + actualShiftProjectedMoment x hx g z.1)
  left_inv z := Prod.ext rfl (sub_add_cancel _ _)
  right_inv z := Prod.ext rfl (add_sub_cancel_right _ _)
  contMDiff_toFun := by
    have hp : ContDiff ℝ ∞ (actualShiftProjectedMoment x hx g) :=
      (axialPlaneProjection x hx).contDiff.comp (actualShiftCapAngular_smooth g)
    have hq : ContDiff ℝ ∞ (fun z : ActualShiftTangent x =>
        actualShiftProjectedMoment x hx g z.1) := hp.comp contDiff_fst
    exact (contDiff_fst.prodMk (contDiff_snd.sub hq)).contMDiff
  contMDiff_invFun := by
    have hp : ContDiff ℝ ∞ (actualShiftProjectedMoment x hx g) :=
      (axialPlaneProjection x hx).contDiff.comp (actualShiftCapAngular_smooth g)
    have hq : ContDiff ℝ ∞ (fun z : ActualShiftTangent x =>
        actualShiftProjectedMoment x hx g z.1) := hp.comp contDiff_fst
    exact (contDiff_fst.prodMk (contDiff_snd.add hq)).contMDiff

private theorem actualShiftZero_iff_printed_momentum {q : NativeCotangent}
    (p : ActualAxialOrbit x) :
    actualNativeShiftMoment (q,p) = 0 ↔ actualNativeAngularMomentum q = p.val := by
  change actualSO3AngularDual q - actualDualAxialIdentification p.val = 0 ↔
    actualNativeAngularMomentum q = p.val
  calc
    _ ↔ actualSO3AngularDual q = actualDualAxialIdentification p.val := sub_eq_zero
    _ ↔ actualNativeAngularMomentum q = p.val := by
      rw [actualAngularDual_in_axial_Riesz]
      exact actualDualAxialIdentification.injective.eq_iff

/-- Exact zero-graph comparison in each true rotated cap. The only base
constraint is the squared radius of the actual angular moment, and the
fiber equation is zero in the explicit smooth shear. No global graph atlas
or reduced quotient is supplied. -/
theorem actualShiftZero_in_true_rotated_cap
    (A : NativeSO3CoadjointSpherePatch x hx) (g : G) (z : W) (v : OrthogonalPlane x)
    (hv : v ∈ A.coordinates) :
    actualNativeShiftMoment (cotPack z,(rotatedNativeOrbitChart A g).symm v) = 0 ↔
      actualShiftCapAngular g z ∈ axialSphereWindow x hx A.coordinates ∧
      inner ℝ (actualShiftCapAngular g z) (actualShiftCapAngular g z) = inner ℝ x x ∧
      (actualShiftZeroChartShear x hx g (z,v)).2 = 0 := by
  let y := actualShiftCapAngular g z
  let p := (rotatedNativeOrbitChart A g).symm v
  have hp : p.val = rotationCLM g (A.parameter v) :=
    rotatedNativeOrbitChart_symm_apply A g v hv
  have hEy : actualNativeAngularMomentum (cotPack z) = p.val ↔ y = A.parameter v := by
    change actualNativeAngularMomentum (cotPack z) = p.val ↔
      rotationCLM g⁻¹ (actualNativeAngularMomentum (cotPack z)) = A.parameter v
    rw [hp]
    constructor
    · intro h
      rw [h]
      exact (rotationDiffeomorph g).left_inv (A.parameter v)
    · intro h
      rw [← h]
      exact ((rotationDiffeomorph g).right_inv (actualNativeAngularMomentum (cotPack z))).symm
  rw [actualShiftZero_iff_printed_momentum p,hEy]
  change y = A.parameter v ↔ y ∈ axialSphereWindow x hx A.coordinates ∧
    inner ℝ y y = inner ℝ x x ∧ v - axialPlaneProjection x hx y = 0
  constructor
  · intro h
    have hp' : A.parameter v ∈ A.parameter '' A.coordinates := ⟨v,hv,rfl⟩
    rw [← A.positive_sphere_intersection] at hp'
    refine ⟨h.symm ▸ hp'.2,h.symm ▸ hp'.1,?_⟩
    rw [h,A.onto_coordinates v hv,sub_self]
  · rintro ⟨hw,hr,hd⟩
    have hm : y ∈ {w : Position | inner ℝ w w = inner ℝ x x} ∩
        axialSphereWindow x hx A.coordinates := ⟨hr,hw⟩
    rw [A.positive_sphere_intersection] at hm
    obtain ⟨u,hu,he⟩ := hm
    have h : v = u := by
      have hd' := sub_eq_zero.mp hd
      rwa [← he,A.onto_coordinates u hu] at hd'
    exact he.symm.trans (congrArg A.parameter h.symm)

/-- The exact image of the true local shifted zero locus under the genuine
smooth coordinate shear, with no extra ambient-cap premise on the level. -/
theorem actualShiftZero_shear_image_true_level
    (A : NativeSO3CoadjointSpherePatch x hx) (g : G) :
    actualShiftZeroChartShear x hx g ''
      {u : ActualShiftTangent x | u.2 ∈ A.coordinates ∧
        actualNativeShiftMoment (cotPack u.1,(rotatedNativeOrbitChart A g).symm u.2) = 0} =
      {z : W | actualShiftCapAngular g z ∈ axialSphereWindow x hx A.coordinates ∧
        inner ℝ (actualShiftCapAngular g z) (actualShiftCapAngular g z) = inner ℝ x x} ×ˢ
        ({0} : Set (OrthogonalPlane x)) := by
  ext u
  constructor
  · rintro ⟨w,hw,rfl⟩
    have hm := (actualShiftZero_in_true_rotated_cap A g w.1 w.2 hw.1).mp hw.2
    exact ⟨⟨hm.1,hm.2.1⟩,hm.2.2⟩
  · intro hu
    rcases hu with ⟨⟨hu₁,hu₂⟩,hu₃⟩
    let v := axialPlaneProjection x hx (actualShiftCapAngular g u.1)
    have hv : v ∈ A.coordinates := hu₁.2
    have hz : (actualShiftZeroChartShear x hx g (u.1,v)).2 = 0 := sub_self v
    refine ⟨(u.1,v),⟨hv,?_⟩,?_⟩
    · exact (actualShiftZero_in_true_rotated_cap A g u.1 v hv).mpr ⟨hu₁,hu₂,hz⟩
    · exact Prod.ext rfl (hz.trans hu₃.symm)

#print axioms actualShiftCapAngular_smooth
#print axioms actualShiftZeroChartShear
#print axioms actualShiftZero_in_true_rotated_cap
#print axioms actualShiftZero_shear_image_true_level
end CannasHarness.Chapter24ActualSO3ShiftedZeroChart
