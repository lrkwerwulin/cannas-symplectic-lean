import CannasHarness.Chapter24ActualSO3ShiftedZeroChart
import CannasHarness.Chapter24ActualSO3AngularRadiusLevelChart

/-! Cannas §24.4, PDF p. 158:b002. A literal local native chart of the
shifted product cuts out its true zero set by the scalar regular-radius
coordinate and the genuine orbit two-plane coordinate. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 190000

noncomputable section
open Set Function Matrix
open scoped ContDiff Manifold Matrix Matrix.Norms.Operator Topology

namespace CannasHarness.Chapter24ActualSO3NativeShiftedZeroChart

open Chapter22ActualSO3GramIdentityChart Chapter22ActualSO3GramAtlas
  Chapter22ActualSO3GramAdjoint Chapter22ActualSO3AxialRiesz Chapter22ActualSO3NativeAngular
  Chapter22ActualSO3CotangentLift Chapter22ActualSO3CotangentExterior
  Chapter24ActualSO3CoadjointNormalPlane Chapter24ActualSO3CoadjointLocalSphere
  Chapter24ActualSO3CoadjointRotatedAtlas Chapter24ActualSO3ShiftedProduct
  Chapter24ActualSO3ShiftedZeroChart Chapter24ActualSO3AngularRadiusRegular
  Chapter24ActualSO3AngularRadiusLevelChart

attribute [local instance] actualSO3GramChartedSpace actualSO3Gram_isManifold

variable {x : Position} {hx : x ≠ 0} {q : NativeCotangent} {hq : 0 < actualAngularRadiusSquare q}
local notation "E" => (OrthogonalPlane x)
local notation "V" => (ActualShiftTangent x)
local notation "K" => (ActualAngularRadiusKernel q)
local notation "BModel" => (ActualAngularRadiusLevelModel q)
abbrev ActualShiftedNormalChartModel (q : NativeCotangent) (x : Position) :=
  ActualAngularRadiusLevelModel q × OrthogonalPlane x
local notation "F" => (ActualShiftedNormalChartModel q x)
local notation "IC" => (ModelWithCorners.prod (𝓘(ℝ,Position)) (𝓘(ℝ,Cov)))
local notation "IW" => (𝓘(ℝ,W))
local notation "IO" => (𝓘(ℝ,OrthogonalPlane x))
local notation "IS" => (ModelWithCorners.prod IC IO)
local notation "IV" => (𝓘(ℝ,ActualShiftTangent x))
local notation "IF" => (𝓘(ℝ,ActualShiftedNormalChartModel q x))

local instance shiftNormalKernelNormed (r : NativeCotangent) :
    NormedAddCommGroup (ActualAngularRadiusKernel r) :=
  Submodule.normedAddCommGroup (actualAngularRadiusDifferential r).ker
local instance shiftNormalKernelSpace (r : NativeCotangent) :
    NormedSpace ℝ (ActualAngularRadiusKernel r) :=
  Submodule.normedSpace (actualAngularRadiusDifferential r).ker
local instance shiftNormalRadiusModelSpace (r : NativeCotangent) :
    NormedSpace ℝ (ActualAngularRadiusLevelModel r) := Prod.normedSpace
local instance shiftNormalModelSpace (r : NativeCotangent) (a : Position) :
    NormedSpace ℝ (ActualShiftedNormalChartModel r a) := Prod.normedSpace

def actualShiftedCapBaseWindow (A : NativeSO3CoadjointSpherePatch x hx) (g : G) : Set W :=
  (actualShiftCapAngular g) ⁻¹' axialSphereWindow x hx A.coordinates

theorem actualShiftedCapBaseWindow_open (A : NativeSO3CoadjointSpherePatch x hx) (g : G) :
    IsOpen (actualShiftedCapBaseWindow A g) :=
  (axialSphereWindow_open x hx A.coordinates_open).preimage (actualShiftCapAngular_smooth g).continuous

private def rawShiftedNormalChart
    (B : ActualAngularRadiusRegularChart q hq) (g : G) : OpenPartialHomeomorph V F :=
  (actualShiftZeroChartShear x hx g).toHomeomorph.transOpenPartialHomeomorph
    (B.chart.prod (OpenPartialHomeomorph.refl E))

/-- Radial normal splitting after the actual orbit shear, shrunk to exactly
the open base window and the actual orbit chart's coordinate domain. -/
def actualShiftedNormalModelChart (A : NativeSO3CoadjointSpherePatch x hx)
    (B : ActualAngularRadiusRegularChart q hq) (g : G) : OpenPartialHomeomorph V F :=
  (rawShiftedNormalChart (x := x) (hx := hx) B g).restrOpen
    (actualShiftedCapBaseWindow A g ×ˢ A.coordinates)
    ((actualShiftedCapBaseWindow_open A g).prod A.coordinates_open)

theorem actualShiftedNormalModelChart_source (A : NativeSO3CoadjointSpherePatch x hx)
    (B : ActualAngularRadiusRegularChart q hq) (g : G) :
    (actualShiftedNormalModelChart A B g).source =
      (B.chart.source ∩ actualShiftedCapBaseWindow A g) ×ˢ A.coordinates := by
  ext v
  change (v.1 ∈ B.chart.source ∧ v.2 - actualShiftProjectedMoment x hx g v.1 ∈ univ) ∧
      (v.1 ∈ actualShiftedCapBaseWindow A g ∧ v.2 ∈ A.coordinates) ↔
      (v.1 ∈ B.chart.source ∧ v.1 ∈ actualShiftedCapBaseWindow A g) ∧ v.2 ∈ A.coordinates
  simp [and_assoc]

theorem actualShiftedNormalModelChart_apply (A : NativeSO3CoadjointSpherePatch x hx)
    (B : ActualAngularRadiusRegularChart q hq) (g : G) (u : V) :
    actualShiftedNormalModelChart A B g u =
      (B.chart u.1,u.2 - actualShiftProjectedMoment x hx g u.1) := rfl

theorem actualShiftedNormalModelChart_symm_apply (A : NativeSO3CoadjointSpherePatch x hx)
    (B : ActualAngularRadiusRegularChart q hq) (g : G) (u : F) :
    (actualShiftedNormalModelChart A B g).symm u =
      (B.chart.symm u.1,u.2 + actualShiftProjectedMoment x hx g (B.chart.symm u.1)) := rfl

theorem actualShiftedNormalModelChart_target (A : NativeSO3CoadjointSpherePatch x hx)
    (B : ActualAngularRadiusRegularChart q hq) (g : G) :
    (actualShiftedNormalModelChart A B g).target =
      {u : F | u.1 ∈ B.chart.target ∧ B.chart.symm u.1 ∈ actualShiftedCapBaseWindow A g ∧
        u.2 + actualShiftProjectedMoment x hx g (B.chart.symm u.1) ∈ A.coordinates} := by
  ext u
  change (u.1 ∈ B.chart.target ∧ u.2 ∈ univ) ∧
      (B.chart.symm u.1 ∈ actualShiftedCapBaseWindow A g ∧
        u.2 + actualShiftProjectedMoment x hx g (B.chart.symm u.1) ∈ A.coordinates) ↔ _
  simp

private theorem projected_shift_moment_smooth (g : G) :
    ContDiff ℝ ∞ (actualShiftProjectedMoment x hx g) :=
  (axialPlaneProjection x hx).contDiff.comp (actualShiftCapAngular_smooth g)

theorem actualShiftedNormalModelChart_smooth (A : NativeSO3CoadjointSpherePatch x hx)
    (B : ActualAngularRadiusRegularChart q hq) (g : G) :
    ContDiff ℝ ∞ (actualShiftedNormalModelChart A B g : V → F) := by
  have h₁ : ContDiff ℝ ∞ (fun u : V => B.chart u.1) := by
    change ContDiff ℝ ∞ ((B.chart : W → BModel) ∘ (@Prod.fst W E))
    rw [B.formula]
    exact (actualAngularRadiusLevelCoordinates_smooth q hq).comp contDiff_fst
  have h₂ : ContDiff ℝ ∞ (fun u : V => actualShiftProjectedMoment x hx g u.1) :=
    (projected_shift_moment_smooth (x := x) (hx := hx) g).comp contDiff_fst
  exact h₁.prodMk (contDiff_snd.sub h₂)

theorem actualShiftedNormalModelChart_inverse_smooth (A : NativeSO3CoadjointSpherePatch x hx)
    (B : ActualAngularRadiusRegularChart q hq) (g : G) :
    ContDiffOn ℝ ∞ ((actualShiftedNormalModelChart A B g).symm : F → V)
      (actualShiftedNormalModelChart A B g).target := by
  let S := (actualShiftedNormalModelChart A B g).target
  have hF : MapsTo (@Prod.fst BModel E) S B.chart.target := by
    intro u hu
    change u ∈ (actualShiftedNormalModelChart A B g).target at hu
    rw [actualShiftedNormalModelChart_target] at hu
    exact hu.1
  have h₁ : ContDiffOn ℝ ∞ (fun u : F => B.chart.symm u.1) S :=
    B.inverse_smooth.comp contDiff_fst.contDiffOn hF
  have h₂ : ContDiffOn ℝ ∞ (fun u : F => actualShiftProjectedMoment x hx g (B.chart.symm u.1)) S :=
    (projected_shift_moment_smooth (x := x) (hx := hx) g).comp_contDiffOn h₁
  exact h₁.prodMk (contDiff_snd.contDiffOn.add h₂)

private def nativeCotCoordHomeomorph : NativeCotangent ≃ₜ W where
  toFun := cotCoords
  invFun := cotPack
  left_inv := cotPack_coords
  right_inv := cotCoords_pack
  continuous_toFun := cotCoords_smooth.continuous
  continuous_invFun := cotPack_smooth.continuous

def actualNativeCapProductCoordinates (A : NativeSO3CoadjointSpherePatch x hx) (g : G) :
    OpenPartialHomeomorph (ActualShiftSpace x) V :=
  (nativeCotCoordHomeomorph.toOpenPartialHomeomorph).prod (rotatedNativeOrbitChart A g)

theorem actualNativeCapProductCoordinates_forward_smooth
    (A : NativeSO3CoadjointSpherePatch x hx) (g : G) :
    letI := actualCoadjointRotatedChartedSpace A
    ContMDiffOn IS IV ∞ (actualNativeCapProductCoordinates A g)
      (actualNativeCapProductCoordinates A g).source := by
  letI := actualCoadjointRotatedChartedSpace A
  letI := actualCoadjointRotated_isManifold A
  let e := rotatedNativeOrbitChart A g
  have hm : e ∈ atlas E (ActualAxialOrbit x) := ⟨g,rfl⟩
  have h := IsManifold.subset_maximalAtlas (I := IO) (n := ∞) hm
  have he : ContMDiffOn IO IO ∞ e e.source := contMDiffOn_of_mem_maximalAtlas h
  let S := (actualNativeCapProductCoordinates A g).source
  have h₁ : ContMDiff IS IW ∞ (fun p : ActualShiftSpace x => cotCoords p.1) :=
    cotCoords_smooth.comp contMDiff_fst
  have h₂ : ContMDiffOn IS IO ∞ (fun p : ActualShiftSpace x => e p.2) S :=
    he.comp contMDiffOn_snd (fun _ hp => hp.2)
  exact h₁.contMDiffOn.prodMk_space h₂

theorem actualNativeCapProductCoordinates_inverse_smooth
    (A : NativeSO3CoadjointSpherePatch x hx) (g : G) :
    letI := actualCoadjointRotatedChartedSpace A
    ContMDiffOn IV IS ∞ (actualNativeCapProductCoordinates A g).symm
      (actualNativeCapProductCoordinates A g).target := by
  letI := actualCoadjointRotatedChartedSpace A
  letI := actualCoadjointRotated_isManifold A
  let e := rotatedNativeOrbitChart A g
  have hm : e ∈ atlas E (ActualAxialOrbit x) := ⟨g,rfl⟩
  have h := IsManifold.subset_maximalAtlas (I := IO) (n := ∞) hm
  have he : ContMDiffOn IO IO ∞ e.symm e.target := contMDiffOn_symm_of_mem_maximalAtlas h
  let S := (actualNativeCapProductCoordinates A g).target
  have hF : ContMDiff IV IW ∞ (@Prod.fst W E) := contDiff_fst.contMDiff
  have hS : ContMDiff IV IO ∞ (@Prod.snd W E) := contDiff_snd.contMDiff
  have h₁ : ContMDiff IV IC ∞ (fun p : V => cotPack p.1) := cotPack_smooth.comp hF
  have h₂ : ContMDiffOn IV IO ∞ (fun p : V => e.symm p.2) S :=
    he.comp hS.contMDiffOn (fun _ hp => hp.2)
  exact h₁.contMDiffOn.prodMk h₂

/-- The actual native chart on the same original shifted product. -/
def actualNativeShiftedZeroChart (A : NativeSO3CoadjointSpherePatch x hx)
    (B : ActualAngularRadiusRegularChart q hq) (g : G) : OpenPartialHomeomorph (ActualShiftSpace x) F :=
  (actualNativeCapProductCoordinates A g).trans (actualShiftedNormalModelChart A B g)

theorem actualNativeShiftedZeroChart_source (A : NativeSO3CoadjointSpherePatch x hx)
    (B : ActualAngularRadiusRegularChart q hq) (g : G) :
    (actualNativeShiftedZeroChart A B g).source =
      {p : ActualShiftSpace x | cotCoords p.1 ∈ B.chart.source ∧
        cotCoords p.1 ∈ actualShiftedCapBaseWindow A g ∧ p.2 ∈ (rotatedNativeOrbitChart A g).source} := by
  unfold actualNativeShiftedZeroChart
  rw [OpenPartialHomeomorph.trans_source,actualShiftedNormalModelChart_source]
  ext p
  let e := rotatedNativeOrbitChart A g
  change (p.1 ∈ univ ∧ p.2 ∈ e.source) ∧
      ((cotCoords p.1 ∈ B.chart.source ∧ cotCoords p.1 ∈ actualShiftedCapBaseWindow A g) ∧
        e p.2 ∈ A.coordinates) ↔
      cotCoords p.1 ∈ B.chart.source ∧ cotCoords p.1 ∈ actualShiftedCapBaseWindow A g ∧ p.2 ∈ e.source
  constructor
  · rintro ⟨⟨_,hs⟩,⟨⟨hq₁,hq₂⟩,_⟩⟩
    exact ⟨hq₁,hq₂,hs⟩
  · rintro ⟨hq₁,hq₂,hs⟩
    exact ⟨⟨mem_univ _,hs⟩,⟨⟨hq₁,hq₂⟩,e.map_source hs⟩⟩

theorem actualNativeShiftedZeroChart_target (A : NativeSO3CoadjointSpherePatch x hx)
    (B : ActualAngularRadiusRegularChart q hq) (g : G) :
    (actualNativeShiftedZeroChart A B g).target = (actualShiftedNormalModelChart A B g).target := by
  unfold actualNativeShiftedZeroChart
  rw [OpenPartialHomeomorph.trans_target]
  ext u
  let M := actualShiftedNormalModelChart A B g
  change (u ∈ M.target ∧ (M.symm u).1 ∈ univ ∧ (M.symm u).2 ∈ A.coordinates) ↔ u ∈ M.target
  constructor
  · exact And.left
  · intro hu
    have h := M.map_target hu
    rw [actualShiftedNormalModelChart_source] at h
    exact ⟨hu,mem_univ _,h.2⟩

theorem actualNativeShiftedZeroChart_smooth (A : NativeSO3CoadjointSpherePatch x hx)
    (B : ActualAngularRadiusRegularChart q hq) (g : G) :
    letI := actualCoadjointRotatedChartedSpace A
    ContMDiffOn IS IF ∞ (actualNativeShiftedZeroChart A B g)
      (actualNativeShiftedZeroChart A B g).source := by
  letI := actualCoadjointRotatedChartedSpace A
  let N := actualNativeCapProductCoordinates A g
  let M := actualShiftedNormalModelChart A B g
  have hf : ContMDiffOn IS IV ∞ N (N.trans M).source :=
    (actualNativeCapProductCoordinates_forward_smooth A g).mono
      (fun _ hp => (OpenPartialHomeomorph.trans_source N M ▸ hp).1)
  have hm : ContMDiff IV IF ∞ M := (actualShiftedNormalModelChart_smooth A B g).contMDiff
  exact hm.comp_contMDiffOn hf

theorem actualNativeShiftedZeroChart_inverse_smooth (A : NativeSO3CoadjointSpherePatch x hx)
    (B : ActualAngularRadiusRegularChart q hq) (g : G) :
    letI := actualCoadjointRotatedChartedSpace A
    ContMDiffOn IF IS ∞ (actualNativeShiftedZeroChart A B g).symm
      (actualNativeShiftedZeroChart A B g).target := by
  letI := actualCoadjointRotatedChartedSpace A
  let N := actualNativeCapProductCoordinates A g
  let M := actualShiftedNormalModelChart A B g
  have hm : ContMDiffOn IF IV ∞ M.symm (N.trans M).target :=
    (actualShiftedNormalModelChart_inverse_smooth A B g).contMDiffOn.mono
      (fun _ hp => (OpenPartialHomeomorph.trans_target N M ▸ hp).1)
  have hMaps : MapsTo M.symm (N.trans M).target N.target :=
    fun _ hp => (OpenPartialHomeomorph.trans_target N M ▸ hp).2
  exact (actualNativeCapProductCoordinates_inverse_smooth A g).comp hm hMaps

private theorem shiftCapSquaredRadius (g : G) (z : W) :
    inner ℝ (actualShiftCapAngular g z) (actualShiftCapAngular g z) =
      actualAngularRadiusSquare (cotPack z) := by
  let y := actualNativeAngularMomentum (cotPack z)
  let k := g⁻¹
  change inner ℝ (rotationCLM k y) (rotationCLM k y) = inner ℝ y y
  calc
    _ = actualDualAxialIdentification (rotationCLM k y) (actualAxialIdentification (rotationCLM k y)) :=
      (actualDualAxialIdentification_eval _ _).symm
    _ = actualDualAxialIdentification y (actualAxialIdentification y) := by
      rw [← actualCoadjoint_is_original_rotation,← actualAdjoint_is_original_rotation]
      unfold actualSO3Coadjoint
      rw [ContinuousLinearMap.comp_apply,← actualSO3Adjoint_mul,inv_mul_cancel,actualSO3Adjoint_one]
    _ = _ := actualDualAxialIdentification_eval _ _

/-- Exactly the original shifted moment zero, expressed in the actual
native chart, is the zero scalar radius-normal and zero orbit-normal. -/
theorem actualNativeShiftedZeroChart_zero_iff (A : NativeSO3CoadjointSpherePatch x hx)
    (B : ActualAngularRadiusRegularChart q hq) (g : G)
    (hr : actualAngularRadiusSquare q = inner ℝ x x) (p : ActualShiftSpace x)
    (hp : p ∈ (actualNativeShiftedZeroChart A B g).source) :
    actualNativeShiftMoment p = 0 ↔
      (actualNativeShiftedZeroChart A B g p).1.1 = 0 ∧
      (actualNativeShiftedZeroChart A B g p).2 = 0 := by
  rw [actualNativeShiftedZeroChart_source] at hp
  let e := rotatedNativeOrbitChart A g
  let z := cotCoords p.1
  let v := e p.2
  have hv : v ∈ A.coordinates := e.map_source hp.2.2
  have h := actualShiftZero_in_true_rotated_cap A g z v hv
  rw [cotPack_coords,e.left_inv hp.2.2] at h
  change actualNativeShiftMoment p = 0 ↔
    (B.chart z).1 = 0 ∧ (actualShiftZeroChartShear x hx g (z,v)).2 = 0
  rw [h,shiftCapSquaredRadius g z,← hr]
  exact ⟨fun hh => ⟨(actualAngularRadiusRegularChart_level B z).mp hh.2.1,hh.2.2⟩,
    fun hh => ⟨hp.2.1,(actualAngularRadiusRegularChart_level B z).mpr hh.1,hh.2⟩⟩

theorem actualNativeShiftedZeroChart_image (A : NativeSO3CoadjointSpherePatch x hx)
    (B : ActualAngularRadiusRegularChart q hq) (g : G)
    (hr : actualAngularRadiusSquare q = inner ℝ x x) :
    (actualNativeShiftedZeroChart A B g) ''
      ((actualNativeShiftedZeroChart A B g).source ∩ {p | actualNativeShiftMoment p = 0}) =
      (actualNativeShiftedZeroChart A B g).target ∩ {u | u.1.1 = 0 ∧ u.2 = 0} := by
  let N := actualNativeShiftedZeroChart A B g
  ext u
  constructor
  · rintro ⟨p,⟨hp,hz⟩,rfl⟩
    exact ⟨N.map_source hp,(actualNativeShiftedZeroChart_zero_iff A B g hr p hp).mp hz⟩
  · rintro ⟨hu,hz⟩
    have hp : N.symm u ∈ N.source := N.map_target hu
    refine ⟨N.symm u,⟨hp,?_⟩,N.right_inv hu⟩
    apply (actualNativeShiftedZeroChart_zero_iff A B g hr (N.symm u) hp).mpr
    change (N (N.symm u)).1.1 = 0 ∧ (N (N.symm u)).2 = 0
    rwa [N.right_inv hu]

/-- At each original shifted-zero point over a nonzero orbit, the canonical
rotated cap actually contains the point and the chart is centered at zero. -/
theorem actualNativeShiftedZeroChart_center
    (A : NativeSO3CoadjointSpherePatch x hx) (B : ActualAngularRadiusRegularChart q hq)
    (p : ActualAxialOrbit x) (hz : actualNativeShiftMoment (q,p) = 0) :
    let g := actualOrbitRepresentative p
    (q,p) ∈ (actualNativeShiftedZeroChart A B g).source ∧
      actualNativeShiftedZeroChart A B g (q,p) = 0 ∧
      actualAngularRadiusSquare q = inner ℝ x x := by
  let g := actualOrbitRepresentative p
  let e := rotatedNativeOrbitChart A g
  let z := cotCoords q
  let v := e p
  have hp := rotatedNativeOrbitChart_center A g
  rw [actualOrbitRepresentative_center p] at hp
  have hv : v ∈ A.coordinates := e.map_source hp.1
  have h := actualShiftZero_in_true_rotated_cap A g z v hv
  have hL : cotPack z = q := cotPack_coords q
  have hR : (rotatedNativeOrbitChart A g).symm v = p := e.left_inv hp.1
  rw [hL,hR] at h
  have hW := h.mp hz
  refine ⟨?_,?_⟩
  · rw [actualNativeShiftedZeroChart_source]
    exact ⟨B.center_source,hW.1,hp.1⟩
  · refine ⟨?_,?_⟩
    · change (B.chart z,(actualShiftZeroChartShear x hx g (z,v)).2) = 0
      exact Prod.ext B.center_image hW.2.2
    · have hRad := shiftCapSquaredRadius g z
      rw [hL] at hRad
      exact hRad.symm.trans hW.2.1

#print axioms actualShiftedNormalModelChart_source
#print axioms actualShiftedNormalModelChart_target
#print axioms actualNativeShiftedZeroChart_source
#print axioms actualNativeShiftedZeroChart_target
#print axioms actualNativeShiftedZeroChart_smooth
#print axioms actualNativeShiftedZeroChart_inverse_smooth
#print axioms actualNativeShiftedZeroChart_zero_iff
#print axioms actualNativeShiftedZeroChart_image
#print axioms actualNativeShiftedZeroChart_center

end CannasHarness.Chapter24ActualSO3NativeShiftedZeroChart
