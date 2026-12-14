import CannasHarness.Chapter24ActualSO3CoadjointRotatedAtlas
import CannasHarness.Chapter22ActualSO3CotangentGlobal

/-! Cannas da Silva §24.4, PDF p.158:b002. Joint native coadjoint
action on the literal nonzero SO(3) orbit, using its accepted
smooth rotated-cap atlas. No smooth action on the orbit is assumed. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 400000

noncomputable section
open Set Function Matrix
open scoped ContDiff Manifold Matrix Matrix.Norms.Operator Topology

namespace CannasHarness.Chapter24ActualSO3CoadjointOrbitAction

open Chapter22ActualSO3GramIdentityChart Chapter22ActualSO3GramAtlas
  Chapter22ActualSO3GramAdjoint Chapter22ActualSO3CotangentLift
  Chapter22ActualSO3CotangentJoint Chapter22ActualSO3CotangentGlobal
  Chapter22ActualSO3AxialRiesz Chapter24ActualSO3CoadjointNormalPlane
  Chapter24ActualSO3CoadjointLocalSphere Chapter24ActualSO3CoadjointRotatedAtlas

attribute [local instance] actualSO3GramChartedSpace actualSO3Gram_isManifold
local notation "IG" => (𝓘(ℝ,Skew))
local notation "IP" => (𝓘(ℝ,Position))
local notation "IT" => (ModelWithCorners.prod IP (𝓘(ℝ,Cov)))

variable {x : Position} {hx : x ≠ 0}
local notation "IO" => (𝓘(ℝ,OrthogonalPlane x))

/-- Restrict the actual coadjoint representation along the accepted axial/Riesz
identification, leaving its original orbit subtype unchanged. -/
def actualOrbitJointAction (p : G × ActualAxialOrbit x) : ActualAxialOrbit x :=
  actualOrbitRotation x p.1 p.2

theorem actualOrbitJointAction_dual (g : G) (p : ActualAxialOrbit x) :
    actualDualAxialIdentification (actualOrbitJointAction (g,p)).val =
      actualSO3Coadjoint g (actualDualAxialIdentification p.val) := by
  change actualDualAxialIdentification (rotationCLM g p.val) = _
  exact (actualCoadjoint_is_original_rotation g p.val).symm

/-- The acting group is the actual native Gram SO(3), not its axial model. -/
@[reducible] def actualOrbitMulAction (x : Position) : MulAction G (ActualAxialOrbit x) where
  smul g p := actualOrbitJointAction (g,p)
  one_smul p := by
    apply Subtype.ext
    apply actualDualAxialIdentification.injective
    show actualDualAxialIdentification (actualOrbitJointAction (1,p)).val =
      actualDualAxialIdentification p.val
    rw [actualOrbitJointAction_dual,actualSO3Coadjoint_one]
  mul_smul g h p := by
    apply Subtype.ext
    apply actualDualAxialIdentification.injective
    show actualDualAxialIdentification (actualOrbitJointAction (g*h,p)).val =
      actualDualAxialIdentification (actualOrbitJointAction (g,actualOrbitJointAction (h,p))).val
    simp only [actualOrbitJointAction_dual,actualSO3Coadjoint_mul]

private theorem actualJointBaseRotation_smooth :
    ContMDiff (ModelWithCorners.prod IG IP) IP ∞ (fun p : G × Position => rotationCLM p.1 p.2) := by
  have hi : ContMDiff IP (𝓘(ℝ,Phase)) ∞ (fun y : Position => (y,(0 : Position))) :=
    (contDiff_id.prodMk contDiff_const).contMDiff
  have hP : ContMDiff (ModelWithCorners.prod IG IP) (ModelWithCorners.prod IG IT) ∞
      (fun p : G × Position => (p.1, phaseRieszPack (p.2,0))) :=
    contMDiff_fst.prodMk ((phaseRieszPack_isSmooth.comp hi).comp contMDiff_snd)
  exact cotProj_smooth.comp (originalCotangentRotation_global_smooth.comp hP)

private theorem jointAmbientRotation_comp_right
    {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace M] [ChartedSpace E M] {incl : M → Position}
    (h : ContMDiff 𝓘(ℝ,E) IP ∞ incl) :
    ContMDiff (ModelWithCorners.prod IG 𝓘(ℝ,E)) IP ∞
      (fun p : G × M => rotationCLM p.1 (incl p.2)) := by
  let F : G × M → G × Position := Prod.map id incl
  have hG : ContMDiff IG IG ∞ (@id G) := contMDiff_id
  have hP : ContMDiff (ModelWithCorners.prod IG 𝓘(ℝ,E)) (ModelWithCorners.prod IG IP) ∞ F :=
    hG.prodMap h
  have hEq : (fun p : G × M => rotationCLM p.1 (incl p.2)) =
      (fun q : G × Position => rotationCLM q.1 q.2) ∘ F := rfl
  rw [hEq]
  exact actualJointBaseRotation_smooth.comp hP

private theorem actualOrbitJointAction_ambient_smooth
    (A : NativeSO3CoadjointSpherePatch x hx) :
    letI := actualCoadjointRotatedChartedSpace A
    ContMDiff (ModelWithCorners.prod IG IO) IP ∞
      (fun p : G × ActualAxialOrbit x => (actualOrbitJointAction p).val) := by
  letI := actualCoadjointRotatedChartedSpace A
  have he (p : G × ActualAxialOrbit x) :
      (actualOrbitJointAction p).val = rotationCLM p.1 p.2.val :=
    actualOrbitRotation_apply x p.1 p.2
  simpa only [he] using
    (jointAmbientRotation_comp_right (actualCoadjointRotated_inclusion_smooth A))

private theorem actualOrbitTargetCoordinateFormula
    (A : NativeSO3CoadjointSpherePatch x hx) (y : ActualAxialOrbit x) :
    letI := actualCoadjointRotatedChartedSpace A
    extChartAt IO y ∘ (@actualOrbitJointAction x) =
      fun p : G × ActualAxialOrbit x =>
        axialPlaneProjection x hx
          (rotationCLM (actualOrbitRepresentative y)⁻¹ (actualOrbitJointAction p).val) := by
  letI := actualCoadjointRotatedChartedSpace A
  rw [extChartAt_coe,modelWithCornersSelf_coe,Function.id_comp]
  funext p
  exact rotatedNativeOrbitChart_apply A (actualOrbitRepresentative y) (actualOrbitJointAction p)

private theorem actualOrbitJointAction_target_smooth
    (A : NativeSO3CoadjointSpherePatch x hx) (y : ActualAxialOrbit x) :
    letI := actualCoadjointRotatedChartedSpace A
    ContMDiff (ModelWithCorners.prod IG IO) IO ∞
      (extChartAt IO y ∘ (@actualOrbitJointAction x)) := by
  letI := actualCoadjointRotatedChartedSpace A
  rw [actualOrbitTargetCoordinateFormula A y]
  let R : Position →L[ℝ] OrthogonalPlane x :=
    (axialPlaneProjection x hx).comp (rotationCLM (actualOrbitRepresentative y)⁻¹)
  have hR : ContMDiff IP IO ∞ (R : Position → OrthogonalPlane x) :=
    R.contDiff.contMDiff
  exact hR.comp (actualOrbitJointAction_ambient_smooth A)

/-- Smoothness of the actual restricted orbit action; the exact target-chart
coordinates are smooth by a true projected rotation of the ambient action. -/
theorem actualOrbitJointAction_smooth (A : NativeSO3CoadjointSpherePatch x hx) :
    letI := actualCoadjointRotatedChartedSpace A
    ContMDiff (ModelWithCorners.prod IG IO) IO ∞ (@actualOrbitJointAction x) := by
  letI := actualCoadjointRotatedChartedSpace A
  have hV : Continuous (fun p : G × ActualAxialOrbit x => (actualOrbitJointAction p).val) :=
    (actualOrbitJointAction_ambient_smooth A).continuous
  have h : Continuous (@actualOrbitJointAction x) :=
    Topology.IsInducing.subtypeVal.continuous_iff.mpr hV
  intro p
  exact contMDiffAt_iff_target.mpr
    ⟨h.continuousAt,(actualOrbitJointAction_target_smooth A (actualOrbitJointAction p)).contMDiffAt⟩

/-- Package the very same verified action in Mathlib's native smooth-action class. -/
theorem actualOrbit_contMDiffSMul (A : NativeSO3CoadjointSpherePatch x hx) :
    letI := actualCoadjointRotatedChartedSpace A
    letI := actualOrbitMulAction x
    ContMDiffSMul IG IO ∞ G (ActualAxialOrbit x) :=
  by
    letI := actualCoadjointRotatedChartedSpace A
    letI := actualOrbitMulAction x
    exact ⟨actualOrbitJointAction_smooth A⟩

/-- The genuine native infinitesimal generator, in the exact centered
rotated chart at p. -/
def actualOrbitFundamental (A : NativeSO3CoadjointSpherePatch x hx)
    (B : Skew) (p : ActualAxialOrbit x) : OrthogonalPlane x :=
  letI := actualCoadjointRotatedChartedSpace A
  mfderiv IG IO (fun g : G => actualOrbitJointAction (g,p)) 1 B

/-- Under the actual orbit's inclusion derivative, the genuine fundamental
vector is exactly the originally verified unscaled axial cross product. -/
theorem actualOrbitFundamental_under_inclusion (A : NativeSO3CoadjointSpherePatch x hx)
    (a : Position) (p : ActualAxialOrbit x) :
    letI := actualCoadjointRotatedChartedSpace A
    mfderiv IO IP (Subtype.val : ActualAxialOrbit x → Position) p
      (actualOrbitFundamental A (bookAxialSkew a) p) = bookCross a p.val := by
  letI := actualCoadjointRotatedChartedSpace A
  letI := actualCoadjointRotated_isManifold A
  let K : G → ActualAxialOrbit x := fun g => actualOrbitJointAction (g,p)
  have hK : ContMDiff IG IO ∞ K :=
    (actualOrbitJointAction_smooth A).comp (contMDiff_id.prodMk contMDiff_const)
  have hone : K 1 = p := by
    letI := actualOrbitMulAction x
    exact one_smul G p
  have hV : (Subtype.val : ActualAxialOrbit x → Position) ∘ K =
      actualAxialCoadjointOrbit p.val := by
    funext g
    change rotationCLM g p.val = _
    unfold actualAxialCoadjointOrbit
    rw [actualCoadjoint_is_original_rotation,actualDualAxialIdentification.symm_apply_apply]
  have hd := mfderiv_comp (1 : G)
    ((actualCoadjointRotated_inclusion_smooth A (K 1)).mdifferentiableAt (by simp))
    ((hK (1 : G)).mdifferentiableAt (by simp))
  rw [hV,hone] at hd
  change (mfderiv IO IP (Subtype.val : ActualAxialOrbit x → Position) p).comp
    (mfderiv IG IO K 1) (bookAxialSkew a) = _
  rw [← hd]
  exact actualAxialCoadjointOrbit_mfderiv_one p.val a

#print axioms actualOrbitJointAction_dual
#print axioms actualOrbitMulAction
#print axioms actualOrbitJointAction_smooth
#print axioms actualOrbit_contMDiffSMul
#print axioms actualOrbitFundamental_under_inclusion

end CannasHarness.Chapter24ActualSO3CoadjointOrbitAction
