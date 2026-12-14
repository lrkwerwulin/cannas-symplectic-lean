import CannasHarness.Chapter24ActualSO3NativeShiftedZeroChart
import CannasHarness.Chapter24ActualSO3NativeShiftRegular

/-! Cannas da Silva §24.4 (printed p. 150, PDF p. 158:b002).
The actual local zero-level inclusion and its true native tangent. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 70000

noncomputable section
open Set Filter Function Matrix
open scoped ContDiff Manifold Matrix Matrix.Norms.Operator Topology

namespace CannasHarness.Chapter24ActualSO3NativeShiftLevelInclusion

open Chapter22ActualSO3GramIdentityChart Chapter22ActualSO3GramAtlas
  Chapter22ActualSO3GramAdjoint Chapter22ActualSO3AxialRiesz Chapter22ActualSO3NativeAngular
  Chapter22ActualSO3CotangentLift Chapter22ActualSO3CotangentExterior
  Chapter24ActualSO3CoadjointNormalPlane Chapter24ActualSO3CoadjointLocalSphere
  Chapter24ActualSO3CoadjointRotatedAtlas Chapter24ActualSO3ShiftedProduct
  Chapter24ActualSO3AngularRadiusRegular Chapter24ActualSO3AngularRadiusLevelChart
  Chapter24ActualSO3NativeShiftedZeroChart Chapter24ActualSO3NativeShiftRegular
  Chapter24ActualSO3SmoothKks

attribute [local instance] actualSO3GramChartedSpace actualSO3Gram_isManifold

variable {x : Position} {hx : x ≠ 0} {q : NativeCotangent} {hq : 0 < actualAngularRadiusSquare q}
local notation "E" => (OrthogonalPlane x)
local notation "V" => (ActualShiftTangent x)
local notation "K" => (ActualAngularRadiusKernel q)
local notation "F" => (ActualShiftedNormalChartModel q x)
local notation "IC" => (ModelWithCorners.prod (𝓘(ℝ,Position)) (𝓘(ℝ,Cov)))
local notation "IO" => (𝓘(ℝ,OrthogonalPlane x))
local notation "IS" => (ModelWithCorners.prod IC IO)
local notation "IK" => (𝓘(ℝ,ActualAngularRadiusKernel q))
local notation "IF" => (𝓘(ℝ,ActualShiftedNormalChartModel q x))
local notation "IDu" => (𝓘(ℝ,NativeSkewDual))

local instance levelKernelNormed (r : NativeCotangent) :
    NormedAddCommGroup (ActualAngularRadiusKernel r) :=
  Submodule.normedAddCommGroup (actualAngularRadiusDifferential r).ker
local instance levelKernelSpace (r : NativeCotangent) :
    NormedSpace ℝ (ActualAngularRadiusKernel r) :=
  Submodule.normedSpace (actualAngularRadiusDifferential r).ker
local instance levelRadiusModelSpace (r : NativeCotangent) :
    NormedSpace ℝ (ActualAngularRadiusLevelModel r) := Prod.normedSpace
local instance levelNormalModelSpace (r : NativeCotangent) (a : Position) :
    NormedSpace ℝ (ActualShiftedNormalChartModel r a) := Prod.normedSpace

/-- Inclusion of the true zero-normal slice into the already fixed normal chart
model. Neither normal coordinate is supplied as a geometric assumption. -/
def actualShiftedSliceLinear (r : NativeCotangent) (a : Position) :
    ActualAngularRadiusKernel r →L[ℝ] ActualShiftedNormalChartModel r a :=
  (ContinuousLinearMap.inr ℝ ℝ (ActualAngularRadiusKernel r)).prod
    (0 : ActualAngularRadiusKernel r →L[ℝ] OrthogonalPlane a)

@[simp] theorem actualShiftedSliceLinear_apply (u : K) :
    actualShiftedSliceLinear q x u = (((0,u),0) : F) := rfl

private theorem actualShiftedSliceLinear_injective : Injective (actualShiftedSliceLinear q x) := by
  intro u v h
  exact congrArg (fun m : F => m.1.2) h

def actualShiftedSliceWindow (A : NativeSO3CoadjointSpherePatch x hx)
    (B : ActualAngularRadiusRegularChart q hq) (g : G) : Set K :=
  actualShiftedSliceLinear q x ⁻¹' (actualNativeShiftedZeroChart A B g).target

theorem actualShiftedSliceWindow_open (A : NativeSO3CoadjointSpherePatch x hx)
    (B : ActualAngularRadiusRegularChart q hq) (g : G) :
    IsOpen (actualShiftedSliceWindow A B g) :=
  (actualNativeShiftedZeroChart A B g).open_target.preimage (actualShiftedSliceLinear q x).continuous

/-- The inclusion into the actual native shifted product in the coordinates of
the literal local zero level. Only the stated open window is a level chart. -/
def actualShiftedSliceInclusion (A : NativeSO3CoadjointSpherePatch x hx)
    (B : ActualAngularRadiusRegularChart q hq) (g : G) : K → ActualShiftSpace x :=
  (actualNativeShiftedZeroChart A B g).symm ∘ actualShiftedSliceLinear q x

theorem actualShiftedSliceInclusion_source (A : NativeSO3CoadjointSpherePatch x hx)
    (B : ActualAngularRadiusRegularChart q hq) (g : G) (u : K)
    (hu : u ∈ actualShiftedSliceWindow A B g) :
    actualShiftedSliceInclusion A B g u ∈ (actualNativeShiftedZeroChart A B g).source :=
  (actualNativeShiftedZeroChart A B g).map_target hu

theorem actualShiftedSliceInclusion_chart (A : NativeSO3CoadjointSpherePatch x hx)
    (B : ActualAngularRadiusRegularChart q hq) (g : G) (u : K)
    (hu : u ∈ actualShiftedSliceWindow A B g) :
    actualNativeShiftedZeroChart A B g (actualShiftedSliceInclusion A B g u) =
      actualShiftedSliceLinear q x u := (actualNativeShiftedZeroChart A B g).right_inv hu

theorem actualShiftedSliceInclusion_zero (A : NativeSO3CoadjointSpherePatch x hx)
    (B : ActualAngularRadiusRegularChart q hq) (g : G)
    (hr : actualAngularRadiusSquare q = inner ℝ x x) (u : K)
    (hu : u ∈ actualShiftedSliceWindow A B g) :
    actualNativeShiftMoment (actualShiftedSliceInclusion A B g u) = 0 := by
  let z := actualShiftedSliceInclusion A B g u
  apply (actualNativeShiftedZeroChart_zero_iff A B g hr z
    (actualShiftedSliceInclusion_source A B g u hu)).mpr
  change (actualNativeShiftedZeroChart A B g (actualShiftedSliceInclusion A B g u)).1.1 = 0 ∧
    (actualNativeShiftedZeroChart A B g (actualShiftedSliceInclusion A B g u)).2 = 0
  rw [actualShiftedSliceInclusion_chart A B g u hu, actualShiftedSliceLinear_apply]
  exact ⟨rfl,rfl⟩

theorem actualShiftedSliceInclusion_image (A : NativeSO3CoadjointSpherePatch x hx)
    (B : ActualAngularRadiusRegularChart q hq) (g : G)
    (hr : actualAngularRadiusSquare q = inner ℝ x x) :
    actualShiftedSliceInclusion A B g '' actualShiftedSliceWindow A B g =
      (actualNativeShiftedZeroChart A B g).source ∩ {z | actualNativeShiftMoment z = 0} := by
  let N := actualNativeShiftedZeroChart A B g
  ext z
  constructor
  · rintro ⟨u,hu,rfl⟩
    exact ⟨actualShiftedSliceInclusion_source A B g u hu,
      actualShiftedSliceInclusion_zero A B g hr u hu⟩
  · rintro ⟨hz,h0⟩
    have hm := (actualNativeShiftedZeroChart_zero_iff A B g hr z hz).mp h0
    let u : K := (N z).1.2
    have he : actualShiftedSliceLinear q x u = N z := by
      rw [actualShiftedSliceLinear_apply]
      exact Prod.ext (Prod.ext hm.1.symm rfl) hm.2.symm
    have hu : u ∈ actualShiftedSliceWindow A B g := by
      change actualShiftedSliceLinear q x u ∈ N.target
      rw [he]
      exact N.map_source hz
    refine ⟨u,hu,?_⟩
    change N.symm (actualShiftedSliceLinear q x u) = z
    rw [he,N.left_inv hz]

theorem actualShiftedSliceInclusion_smooth (A : NativeSO3CoadjointSpherePatch x hx)
    (B : ActualAngularRadiusRegularChart q hq) (g : G) :
    letI := actualCoadjointRotatedChartedSpace A
    ContMDiffOn IK IS ∞ (actualShiftedSliceInclusion A B g) (actualShiftedSliceWindow A B g) := by
  letI := actualCoadjointRotatedChartedSpace A
  let J := actualShiftedSliceLinear q x
  have hJ : ContDiff ℝ ∞ (J : K → F) := ContinuousLinearMap.contDiff (𝕜 := ℝ) («E» := K) («F» := F) J
  have hJM : ContMDiff IK IF ∞ (J : K → F) := hJ.contMDiff
  exact (actualNativeShiftedZeroChart_inverse_smooth A B g).comp hJM.contMDiffOn (fun _ h => h)

theorem actualShiftedSliceInclusion_center (A : NativeSO3CoadjointSpherePatch x hx)
    (B : ActualAngularRadiusRegularChart q hq) (p : ActualAxialOrbit x)
    (h0 : actualNativeShiftMoment (q,p) = 0) :
    let g := actualOrbitRepresentative p
    (0 : K) ∈ actualShiftedSliceWindow A B g ∧ actualShiftedSliceInclusion A B g 0 = (q,p) := by
  let g := actualOrbitRepresentative p
  let N := actualNativeShiftedZeroChart A B g
  obtain ⟨hS,hZ,_⟩ := actualNativeShiftedZeroChart_center A B p h0
  have hE : actualShiftedSliceLinear q x (0 : K) = N (q,p) := by
    rw [map_zero]
    exact hZ.symm
  refine ⟨?_,?_⟩
  · change actualShiftedSliceLinear q x (0 : K) ∈ N.target
    rw [hE]
    exact N.map_source hS
  · change N.symm (actualShiftedSliceLinear q x (0 : K)) = (q,p)
    rw [hE,N.left_inv hS]


/-- Actual native derivative of the local level's inclusion parameter. -/
def actualShiftedSliceDerivative (A : NativeSO3CoadjointSpherePatch x hx)
    (B : ActualAngularRadiusRegularChart q hq) (g : G) (u : K) : K →L[ℝ] V :=
  letI := actualCoadjointRotatedChartedSpace A
  mfderiv IK IS (actualShiftedSliceInclusion A B g) u

private theorem actualShiftedSliceInclusion_mdifferentiableAt
    (A : NativeSO3CoadjointSpherePatch x hx) (B : ActualAngularRadiusRegularChart q hq)
    (g : G) (u : K) (hu : u ∈ actualShiftedSliceWindow A B g) :
    letI := actualCoadjointRotatedChartedSpace A
    MDifferentiableAt IK IS (actualShiftedSliceInclusion A B g) u := by
  letI := actualCoadjointRotatedChartedSpace A
  exact ((actualShiftedSliceInclusion_smooth A B g u hu).mdifferentiableWithinAt
    (by simp)).mdifferentiableAt ((actualShiftedSliceWindow_open A B g).mem_nhds hu)

private theorem actualShiftedSliceLinear_mfderiv (u : K) :
    mfderiv IK IF (actualShiftedSliceLinear q x : K → F) u = actualShiftedSliceLinear q x := by
  let J := actualShiftedSliceLinear q x
  have h := ContinuousLinearMap.hasFDerivAt (𝕜 := ℝ) («E» := K) («F» := F) J (x := u)
  rw [mfderiv_eq_fderiv]
  exact h.fderiv

/-- Differentiating the genuine local ambient chart after the native
level inclusion gives the literal zero-normal linear inclusion. -/
theorem actualShiftedSliceDerivative_chart_comp
    (A : NativeSO3CoadjointSpherePatch x hx) (B : ActualAngularRadiusRegularChart q hq)
    (g : G) (u : K) (hu : u ∈ actualShiftedSliceWindow A B g) :
    letI := actualCoadjointRotatedChartedSpace A
    (show V →L[ℝ] F from mfderiv IS IF (actualNativeShiftedZeroChart A B g)
      (actualShiftedSliceInclusion A B g u)).comp (actualShiftedSliceDerivative A B g u) =
      actualShiftedSliceLinear q x := by
  letI := actualCoadjointRotatedChartedSpace A
  let N := actualNativeShiftedZeroChart A B g
  let f := actualShiftedSliceInclusion A B g
  let J := actualShiftedSliceLinear q x
  have hsrc : f u ∈ N.source := actualShiftedSliceInclusion_source A B g u hu
  have hN : MDifferentiableAt IS IF (N : ActualShiftSpace x → F) (f u) :=
    ((actualNativeShiftedZeroChart_smooth A B g (f u) hsrc).mdifferentiableWithinAt
      (by simp)).mdifferentiableAt (N.open_source.mem_nhds hsrc)
  have hf : MDifferentiableAt IK IS f u := actualShiftedSliceInclusion_mdifferentiableAt A B g u hu
  have hLoc : ((N : ActualShiftSpace x → F) ∘ f) =ᶠ[𝓝 u] (J : K → F) := by
    filter_upwards [(actualShiftedSliceWindow_open A B g).mem_nhds hu] with v hv
    exact actualShiftedSliceInclusion_chart A B g v hv
  have hEq := Filter.EventuallyEq.mfderiv_eq (I := IK) (I' := IF) hLoc
  have hComp := mfderiv_comp (I := IK) (I' := IS) (I'' := IF)
    (f := f) (g := (N : ActualShiftSpace x → F)) u hN hf
  exact hComp.symm.trans (hEq.trans (actualShiftedSliceLinear_mfderiv u))

theorem actualShiftedSliceDerivative_injective
    (A : NativeSO3CoadjointSpherePatch x hx) (B : ActualAngularRadiusRegularChart q hq)
    (g : G) (u : K) (hu : u ∈ actualShiftedSliceWindow A B g) :
    Injective (actualShiftedSliceDerivative A B g u) := by
  letI := actualCoadjointRotatedChartedSpace A
  let L : V →L[ℝ] F := mfderiv IS IF (actualNativeShiftedZeroChart A B g)
    (actualShiftedSliceInclusion A B g u)
  let D := actualShiftedSliceDerivative A B g u
  have he : L.comp D = actualShiftedSliceLinear q x :=
    actualShiftedSliceDerivative_chart_comp A B g u hu
  intro v w hv
  apply actualShiftedSliceLinear_injective (x := x) (q := q)
  rw [← he]
  exact congrArg (fun z : V => L z) hv

/-- The literal shifted differential kills the entire native local level
tangent. This follows by differentiating its zero restriction, not by
identifying the derivative with a mere zero-locus equation. -/
theorem actualShiftedSliceDerivative_moment_comp_zero
    (A : NativeSO3CoadjointSpherePatch x hx) (B : ActualAngularRadiusRegularChart q hq)
    (g : G) (hr : actualAngularRadiusSquare q = inner ℝ x x) (u : K)
    (hu : u ∈ actualShiftedSliceWindow A B g) :
    letI := actualCoadjointRotatedChartedSpace A
    (show V →L[ℝ] NativeSkewDual from mfderiv IS IDu (@actualNativeShiftMoment x)
      (actualShiftedSliceInclusion A B g u)).comp (actualShiftedSliceDerivative A B g u) = 0 := by
  letI := actualCoadjointRotatedChartedSpace A
  let f := actualShiftedSliceInclusion A B g
  let Z : K → NativeSkewDual := fun _ => 0
  have hM : MDifferentiableAt IS IDu (@actualNativeShiftMoment x) (f u) :=
    ((actualNativeShiftMoment_smooth A) (f u)).mdifferentiableAt (by simp)
  have hf : MDifferentiableAt IK IS f u := actualShiftedSliceInclusion_mdifferentiableAt A B g u hu
  have hLoc : ((@actualNativeShiftMoment x) ∘ f) =ᶠ[𝓝 u] Z := by
    filter_upwards [(actualShiftedSliceWindow_open A B g).mem_nhds hu] with v hv
    exact actualShiftedSliceInclusion_zero A B g hr v hv
  have hEq := Filter.EventuallyEq.mfderiv_eq (I := IK) (I' := IDu) hLoc
  have hComp := mfderiv_comp (I := IK) (I' := IS) (I'' := IDu)
    (f := f) (g := @actualNativeShiftMoment x) u hM hf
  have hZ : mfderiv IK IDu Z u = (0 : K →L[ℝ] NativeSkewDual) := by
    unfold Z
    rw [mfderiv_const]
  exact hComp.symm.trans (hEq.trans hZ)

#print axioms actualShiftedSliceWindow_open
#print axioms actualShiftedSliceInclusion_image
#print axioms actualShiftedSliceInclusion_smooth
#print axioms actualShiftedSliceInclusion_center
#print axioms actualShiftedSliceDerivative_chart_comp
#print axioms actualShiftedSliceDerivative_injective
#print axioms actualShiftedSliceDerivative_moment_comp_zero

/-- The calibrated angular covector target has true real dimension three. -/
private theorem nativeShiftDual_finrank_three : Module.finrank ℝ NativeSkewDual = 3 := by
  exact actualDualAxialIdentification.toLinearEquiv.finrank_eq.symm.trans finrank_euclideanSpace_fin

private theorem shiftedSliceModel_finrank (q : NativeCotangent)
    (hq : 0 < actualAngularRadiusSquare q) :
    Module.finrank ℝ (ActualAngularRadiusKernel q) + 1 = Module.finrank ℝ W := by
  have h := (actualAngularRadiusSplit q hq).toLinearEquiv.finrank_eq
  change Module.finrank ℝ W = Module.finrank ℝ (ℝ × ActualAngularRadiusKernel q) at h
  have hprod : Module.finrank ℝ (ℝ × ActualAngularRadiusKernel q) =
      1 + Module.finrank ℝ (ActualAngularRadiusKernel q) := by
    calc
      _ = Module.finrank ℝ ℝ + Module.finrank ℝ (ActualAngularRadiusKernel q) := Module.finrank_prod
      _ = _ := by rw [Module.finrank_self]
  rw [hprod] at h
  omega

/-- The native parameter has exactly the original shifted differential
kernel as its tangent range. Inclusion alone used local flatness; the
reverse inclusion uses genuine native surjectivity and the normal rank. -/
theorem actualShiftedSliceDerivative_range_eq_kernel
    (A : NativeSO3CoadjointSpherePatch x hx) (B : ActualAngularRadiusRegularChart q hq)
    (g : G) (hr : actualAngularRadiusSquare q = inner ℝ x x) (u : K)
    (hu : u ∈ actualShiftedSliceWindow A B g) :
    (actualShiftedSliceDerivative A B g u).toLinearMap.range =
      (actualNativeShiftDifferential A (actualShiftedSliceInclusion A B g u)).ker := by
  letI := actualCoadjointRotatedChartedSpace A
  let z := actualShiftedSliceInclusion A B g u
  let T := actualShiftedSliceDerivative A B g u
  let D := actualNativeShiftDifferential A z
  have hz : actualNativeShiftMoment z = 0 := actualShiftedSliceInclusion_zero A B g hr u hu
  have hD : Surjective D := actualNativeShiftMoment_zero_regular A z hz
  have hT : Injective T := actualShiftedSliceDerivative_injective A B g u hu
  have hComp : D.comp T = 0 := actualShiftedSliceDerivative_moment_comp_zero A B g hr u hu
  have hle : T.toLinearMap.range ≤ D.ker := by
    rintro v ⟨w,rfl⟩
    change D (T w) = 0
    exact congrArg (fun U : K →L[ℝ] NativeSkewDual => U w) hComp
  have hInj : Injective T.toLinearMap := hT
  have hR : Module.finrank ℝ T.toLinearMap.range = Module.finrank ℝ K :=
    (LinearEquiv.ofInjective T.toLinearMap hInj).finrank_eq.symm
  have hdimV : Module.finrank ℝ V = Module.finrank ℝ W + 2 := by
    change Module.finrank ℝ (W × OrthogonalPlane x) = _
    rw [Module.finrank_prod, actualKksModel_finrank_two x hx]
  have hDtop : D.toLinearMap.range = ⊤ :=
    LinearMap.range_eq_top_of_surjective D.toLinearMap hD
  have hrk := LinearMap.finrank_range_add_finrank_ker («K» := ℝ) («V» := ActualShiftTangent x)
    (V₂ := NativeSkewDual) D.toLinearMap
  rw [hDtop, finrank_top, nativeShiftDual_finrank_three, hdimV] at hrk
  change 3 + Module.finrank ℝ D.ker = Module.finrank ℝ W + 2 at hrk
  have hk := shiftedSliceModel_finrank q hq
  apply Submodule.eq_of_le_of_finrank_le hle
  rw [hR]
  omega

#print axioms actualShiftedSliceDerivative_range_eq_kernel

end CannasHarness.Chapter24ActualSO3NativeShiftLevelInclusion
