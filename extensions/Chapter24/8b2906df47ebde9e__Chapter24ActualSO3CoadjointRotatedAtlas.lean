import CannasHarness.Chapter24ActualSO3CoadjointLocalSphere

/-! The genuine smooth atlas on the actual nonzero SO(3) coadjoint
orbit, by transporting one verified native cap by actual rotations.
All charts use the same real orthogonal plane, and transitions are
computed on their complete actual overlaps. No KKS closedness here. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 16000000
noncomputable section
open Set Function Filter Matrix
open scoped Matrix Matrix.Norms.Operator Manifold ContDiff Topology

namespace CannasHarness.Chapter24ActualSO3CoadjointRotatedAtlas
open Chapter22ActualSO3GramIdentityChart Chapter22ActualSO3GramAtlas
  Chapter22ActualSO3GramAdjoint Chapter22ActualSO3CotangentLift
  Chapter22ActualSO3AxialRiesz Chapter24ActualSO3CoadjointNormalPlane
  Chapter24ActualSO3CoadjointLocalSphere

attribute [local instance] actualSO3GramChartedSpace actualSO3Gram_isManifold

private theorem native_orbit_is_actual_rotation (x : Position) (g : G) :
    actualAxialCoadjointOrbit x g = rotationCLM g x := by
  unfold actualAxialCoadjointOrbit
  rw [actualCoadjoint_is_original_rotation,actualDualAxialIdentification.symm_apply_apply]

private theorem rotationCLM_multiply (g h : G) (x : Position) :
    rotationCLM g (rotationCLM h x) = rotationCLM (g*h) x := by
  rw [rotation_coordinates,rotation_coordinates,rotation_coordinates]
  change WithLp.toLp 2 (g.val *ᵥ (h.val *ᵥ x.ofLp)) =
    WithLp.toLp 2 ((g.val*h.val) *ᵥ x.ofLp)
  rw [Matrix.mulVec_mulVec]

theorem rotate_original_coadjoint_orbit_value (x : Position) (g h : G) :
    rotationCLM g (actualAxialCoadjointOrbit x h) = actualAxialCoadjointOrbit x (g*h) := by
  rw [native_orbit_is_actual_rotation,native_orbit_is_actual_rotation]
  exact rotationCLM_multiply g h x

private theorem native_orbit_at_identity (x : Position) :
    actualAxialCoadjointOrbit x (1 : G) = x := by
  unfold actualAxialCoadjointOrbit
  rw [actualSO3Coadjoint_one,actualDualAxialIdentification.symm_apply_apply]

def actualOrbitBase (x : Position) : ActualAxialOrbit x :=
  ⟨x,⟨1,native_orbit_at_identity x⟩⟩

private def orbitRotatePoint (x : Position) (g : G) (y : ActualAxialOrbit x) :
    ActualAxialOrbit x := by
  refine ⟨rotationCLM g y.val,?_⟩
  obtain ⟨k,hk⟩ := y.property
  exact ⟨g*k,(rotate_original_coadjoint_orbit_value x g k).symm.trans
    (congrArg (rotationCLM g) hk)⟩

/-- Restrict the true original ambient rotation and its inverse to the
same original coadjoint orbit, using its original subtype topology. -/
def actualOrbitRotation (x : Position) (g : G) : ActualAxialOrbit x ≃ₜ ActualAxialOrbit x where
  toFun := orbitRotatePoint x g
  invFun := orbitRotatePoint x g⁻¹
  left_inv y := by
    apply Subtype.ext
    exact (rotationDiffeomorph g).left_inv y.val
  right_inv y := by
    apply Subtype.ext
    exact (rotationDiffeomorph g).right_inv y.val
  continuous_toFun := Topology.IsInducing.subtypeVal.continuous_iff.mpr
    ((rotationCLM g).continuous.comp continuous_subtype_val)
  continuous_invFun := Topology.IsInducing.subtypeVal.continuous_iff.mpr
    ((rotationCLM g⁻¹).continuous.comp continuous_subtype_val)

theorem actualOrbitRotation_apply (x : Position) (g : G) (y : ActualAxialOrbit x) :
    ((actualOrbitRotation x g) y).val = rotationCLM g y.val := rfl

theorem actualOrbitRotation_symm_apply (x : Position) (g : G) (y : ActualAxialOrbit x) :
    ((actualOrbitRotation x g).symm y).val = rotationCLM g⁻¹ y.val := rfl

theorem actualOrbitRotation_center (x : Position) (g : G) :
    (actualOrbitRotation x g (actualOrbitBase x)).val = actualAxialCoadjointOrbit x g :=
  (native_orbit_is_actual_rotation x g).symm

variable {x : Position} {hx : x ≠ 0}

/-- One fixed original cap, translated by a true group element. The
model plane is still the plane at x, not a different chosen plane. -/
def rotatedNativeOrbitChart (A : NativeSO3CoadjointSpherePatch x hx) (g : G) :
    OpenPartialHomeomorph (ActualAxialOrbit x) (OrthogonalPlane x) :=
  (actualOrbitRotation x g).symm.transOpenPartialHomeomorph A.localOrbitChart

theorem rotatedNativeOrbitChart_target (A : NativeSO3CoadjointSpherePatch x hx) (g : G) :
    (rotatedNativeOrbitChart A g).target = A.coordinates := rfl

theorem rotatedNativeOrbitChart_apply (A : NativeSO3CoadjointSpherePatch x hx) (g : G)
    (y : ActualAxialOrbit x) :
    rotatedNativeOrbitChart A g y = axialPlaneProjection x hx (rotationCLM g⁻¹ y.val) := rfl

theorem rotatedNativeOrbitChart_symm_apply (A : NativeSO3CoadjointSpherePatch x hx) (g : G)
    (u : OrthogonalPlane x) (hu : u ∈ A.coordinates) :
    ((rotatedNativeOrbitChart A g).symm u).val = rotationCLM g (A.parameter u) := by
  change rotationCLM g (A.localOrbitChart.symm u).val = _
  rw [A.localOrbitChart_inverse_ambient_apply u hu]

theorem rotatedNativeOrbitChart_center (A : NativeSO3CoadjointSpherePatch x hx) (g : G) :
    actualOrbitRotation x g (actualOrbitBase x) ∈ (rotatedNativeOrbitChart A g).source ∧
      rotatedNativeOrbitChart A g (actualOrbitRotation x g (actualOrbitBase x)) = 0 := by
  have hB : actualOrbitBase x ∈ A.localOrbitChart.source := by
    change 0 < inner ℝ x x ∧ axialPlaneProjection x hx x ∈ A.coordinates
    have hP : axialPlaneProjection x hx x = 0 := by
      have e := A.onto_coordinates 0 A.center_coordinates
      rwa [A.parameter_center] at e
    exact ⟨real_inner_self_pos.mpr hx,hP ▸ A.center_coordinates⟩
  refine ⟨?_,?_⟩
  · change (actualOrbitRotation x g).symm
        (actualOrbitRotation x g (actualOrbitBase x)) ∈ A.localOrbitChart.source
    rwa [Homeomorph.symm_apply_apply]
  · change A.localOrbitChart ((actualOrbitRotation x g).symm
      (actualOrbitRotation x g (actualOrbitBase x))) = 0
    rw [Homeomorph.symm_apply_apply]
    change axialPlaneProjection x hx x = 0
    have e := A.onto_coordinates 0 A.center_coordinates
    rwa [A.parameter_center] at e

theorem rotatedNativeOrbitChart_inverse_smooth (A : NativeSO3CoadjointSpherePatch x hx) (g : G) :
    ContDiffOn ℝ ∞ (fun u => ((rotatedNativeOrbitChart A g).symm u).val)
      (rotatedNativeOrbitChart A g).target :=
  ((rotationCLM g).contDiff.comp_contDiffOn A.parameter_smooth).congr
    (fun u hu => rotatedNativeOrbitChart_symm_apply A g u hu)

theorem rotatedNativeOrbitChart_inverse_center_derivative
    (A : NativeSO3CoadjointSpherePatch x hx) (g : G) :
    HasFDerivAt (fun u => ((rotatedNativeOrbitChart A g).symm u).val)
      ((rotationCLM g).comp (OrthogonalPlane x).subtypeL) 0 := by
  have hd := (rotationCLM g).hasFDerivAt.comp (0 : OrthogonalPlane x) A.parameter_tangent
  refine hd.congr_of_eventuallyEq ?_
  filter_upwards [A.coordinates_open.mem_nhds A.center_coordinates] with u hu
  exact rotatedNativeOrbitChart_symm_apply A g u hu

/-- The actual overlap transition is the original forward projection
after a *relative* physical rotation and the true cap inverse. -/
theorem rotatedNativeOrbitChart_overlap (A : NativeSO3CoadjointSpherePatch x hx) (g h : G) :
    let B := rotatedNativeOrbitChart A g
    let C := rotatedNativeOrbitChart A h
    let D := (B.symm.trans C).source
    D = A.coordinates ∩ B.symm ⁻¹' C.source ∧
      EqOn (B.symm.trans C)
        (fun u => axialPlaneProjection x hx (rotationCLM (h⁻¹*g) (A.parameter u))) D ∧
      ContDiffOn ℝ ∞ (B.symm.trans C) D := by
  let B := rotatedNativeOrbitChart A g
  let C := rotatedNativeOrbitChart A h
  let D := (B.symm.trans C).source
  have hD : D = A.coordinates ∩ B.symm ⁻¹' C.source :=
    OpenPartialHomeomorph.trans_source _ _
  have hEq : EqOn (B.symm.trans C)
      (fun u => axialPlaneProjection x hx (rotationCLM (h⁻¹*g) (A.parameter u))) D := by
    intro u hu
    have huv : u ∈ A.coordinates := ((show u ∈ A.coordinates ∩ B.symm ⁻¹' C.source by rwa [← hD])).1
    change rotatedNativeOrbitChart A h ((rotatedNativeOrbitChart A g).symm u) =
      axialPlaneProjection x hx (rotationCLM (h⁻¹*g) (A.parameter u))
    rw [rotatedNativeOrbitChart_apply,rotatedNativeOrbitChart_symm_apply A g u huv,rotationCLM_multiply]
  have hs : ContDiffOn ℝ ∞
      (fun u => axialPlaneProjection x hx (rotationCLM (h⁻¹*g) (A.parameter u))) A.coordinates :=
    (axialPlaneProjection x hx).contDiff.comp_contDiffOn
      ((rotationCLM (h⁻¹*g)).contDiff.comp_contDiffOn A.parameter_smooth)
  have hsub : D ⊆ A.coordinates := by
    rw [hD]
    exact inter_subset_left
  exact ⟨hD,hEq,(hs.mono hsub).congr hEq⟩

def actualOrbitRepresentative (y : ActualAxialOrbit x) : G :=
  Classical.choose y.property

theorem actualOrbitRepresentative_center (y : ActualAxialOrbit x) :
    actualOrbitRotation x (actualOrbitRepresentative y) (actualOrbitBase x) = y := by
  apply Subtype.ext
  exact (actualOrbitRotation_center x (actualOrbitRepresentative y)).trans
    (Classical.choose_spec y.property)

/-- The native atlas covers the entire original orbit, using its own
representatives and retaining the fixed plane model of the initial cap. -/
@[reducible]
def actualCoadjointRotatedChartedSpace (A : NativeSO3CoadjointSpherePatch x hx) :
    ChartedSpace (OrthogonalPlane x) (ActualAxialOrbit x) where
  atlas := Set.range (rotatedNativeOrbitChart A)
  chartAt y := rotatedNativeOrbitChart A (actualOrbitRepresentative y)
  mem_chart_source y := by
    have h := (rotatedNativeOrbitChart_center A (actualOrbitRepresentative y)).1
    rwa [actualOrbitRepresentative_center] at h
  chart_mem_atlas y := ⟨actualOrbitRepresentative y,rfl⟩

theorem actualCoadjointRotated_open_cover (A : NativeSO3CoadjointSpherePatch x hx) :
    (⋃ g : G,(rotatedNativeOrbitChart A g).source) = univ := by
  apply eq_univ_of_forall
  intro y
  refine mem_iUnion.2 ⟨actualOrbitRepresentative y,?_⟩
  have h := (rotatedNativeOrbitChart_center A (actualOrbitRepresentative y)).1
  rwa [actualOrbitRepresentative_center] at h

theorem actualCoadjointRotated_chartAt_center (A : NativeSO3CoadjointSpherePatch x hx)
    (y : ActualAxialOrbit x) :
    letI := actualCoadjointRotatedChartedSpace A
    chartAt (OrthogonalPlane x) y y = 0 := by
  letI := actualCoadjointRotatedChartedSpace A
  have h := (rotatedNativeOrbitChart_center A (actualOrbitRepresentative y)).2
  rwa [actualOrbitRepresentative_center] at h

/-- Genuine stock smooth manifold compatibility on the original
coadjoint orbit subtype, not only a selected chart at the basepoint. -/
theorem actualCoadjointRotated_isManifold (A : NativeSO3CoadjointSpherePatch x hx) :
    letI := actualCoadjointRotatedChartedSpace A
    IsManifold 𝓘(ℝ,OrthogonalPlane x) ∞ (ActualAxialOrbit x) := by
  letI := actualCoadjointRotatedChartedSpace A
  apply isManifold_of_contDiffOn
  intro a b ha hb
  change a ∈ Set.range (rotatedNativeOrbitChart A) at ha
  change b ∈ Set.range (rotatedNativeOrbitChart A) at hb
  obtain ⟨g,rfl⟩ := ha
  obtain ⟨h,rfl⟩ := hb
  simpa only [modelWithCornersSelf_coe,modelWithCornersSelf_coe_symm,Set.range_id,
    Set.preimage_id_eq,id_eq,Set.inter_univ,Function.id_comp,Function.comp_id] using
    (rotatedNativeOrbitChart_overlap A g h).2.2

/-- Smooth inclusion in the original axial ambient space, using the
same stock smooth atlas and no assumed separate immersion structure. -/
theorem actualCoadjointRotated_inclusion_smooth (A : NativeSO3CoadjointSpherePatch x hx) :
    letI := actualCoadjointRotatedChartedSpace A
    ContMDiff 𝓘(ℝ,OrthogonalPlane x) 𝓘(ℝ,Position) ∞
      (Subtype.val : ActualAxialOrbit x → Position) := by
  let E := OrthogonalPlane x
  letI := actualCoadjointRotatedChartedSpace A
  letI := actualCoadjointRotated_isManifold A
  apply contMDiff_iff.mpr
  refine ⟨continuous_subtype_val,?_⟩
  intro y z
  let B := rotatedNativeOrbitChart A (actualOrbitRepresentative y)
  have ht : (extChartAt 𝓘(ℝ,E) y).target = B.target := by
    rw [extChartAt_target,modelWithCornersSelf_coe_symm,Set.preimage_id_eq,
      ModelWithCorners.range_eq_univ,Set.inter_univ]
    rfl
  have hF : (extChartAt 𝓘(ℝ,Position) z) ∘ (Subtype.val : ActualAxialOrbit x → Position) ∘
      (extChartAt 𝓘(ℝ,E) y).symm = (fun u => (B.symm u).val) := by
    rw [extChartAt_model_space_eq_id,PartialEquiv.refl_coe,Function.id_comp,
      extChartAt_coe_symm,modelWithCornersSelf_coe_symm,Function.comp_id]
    rfl
  rw [hF]
  exact (rotatedNativeOrbitChart_inverse_smooth A (actualOrbitRepresentative y)).mono
    (fun u hu => ht ▸ hu.1)

/-- In the actual chosen centered chart, the native ambient derivative
is the literal orthogonal inclusion followed by the original rotation. -/
theorem actualCoadjointRotated_inclusion_mfderiv (A : NativeSO3CoadjointSpherePatch x hx)
    (y : ActualAxialOrbit x) :
    letI := actualCoadjointRotatedChartedSpace A
    mfderiv 𝓘(ℝ,OrthogonalPlane x) 𝓘(ℝ,Position)
      (Subtype.val : ActualAxialOrbit x → Position) y =
      (rotationCLM (actualOrbitRepresentative y)).comp (OrthogonalPlane x).subtypeL := by
  let E := OrthogonalPlane x
  letI := actualCoadjointRotatedChartedSpace A
  have ht : extChartAt 𝓘(ℝ,E) y y = 0 := by
    rw [extChartAt_coe,modelWithCornersSelf_coe,Function.id_comp]
    exact actualCoadjointRotated_chartAt_center A y
  have hF : writtenInExtChartAt 𝓘(ℝ,E) 𝓘(ℝ,Position) y
      (Subtype.val : ActualAxialOrbit x → Position) =
      (fun u => ((rotatedNativeOrbitChart A (actualOrbitRepresentative y)).symm u).val) := by
    rw [writtenInExtChartAt,extChartAt_model_space_eq_id,PartialEquiv.refl_coe,Function.id_comp,
      extChartAt_coe_symm,modelWithCornersSelf_coe_symm,Function.comp_id]
    rfl
  have hd : HasMFDerivAt 𝓘(ℝ,E) 𝓘(ℝ,Position) (Subtype.val : ActualAxialOrbit x → Position) y
      ((rotationCLM (actualOrbitRepresentative y)).comp (OrthogonalPlane x).subtypeL) := by
    refine ⟨continuous_subtype_val.continuousAt,?_⟩
    rw [ModelWithCorners.range_eq_univ,hasFDerivWithinAt_univ,hF,ht]
    exact rotatedNativeOrbitChart_inverse_center_derivative A (actualOrbitRepresentative y)
  exact hd.mfderiv

#print axioms rotate_original_coadjoint_orbit_value
#print axioms actualOrbitRotation
#print axioms rotatedNativeOrbitChart_center
#print axioms rotatedNativeOrbitChart_inverse_smooth
#print axioms rotatedNativeOrbitChart_inverse_center_derivative
#print axioms rotatedNativeOrbitChart_overlap
#print axioms actualCoadjointRotatedChartedSpace
#print axioms actualCoadjointRotated_open_cover
#print axioms actualCoadjointRotated_chartAt_center
#print axioms actualCoadjointRotated_isManifold
#print axioms actualCoadjointRotated_inclusion_smooth
#print axioms actualCoadjointRotated_inclusion_mfderiv
end CannasHarness.Chapter24ActualSO3CoadjointRotatedAtlas
