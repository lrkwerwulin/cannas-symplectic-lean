import CannasHarness.Chapter24ActualSO3CoadjointOrbitAction
import CannasHarness.Chapter24ActualSO3SmoothKks

/-! Cannas da Silva §24.4, PDF p.158:b002. The coadjoint orbit factor
of the actual nonabelian shifted product has the true dual inclusion as its
moment map and preserves the exact native KKS form. No generic assumed KKS
input or assumed infinitesimal action is used. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 220000

noncomputable section
open Set Function Matrix
open scoped ContDiff Manifold Matrix Matrix.Norms.Operator Topology

namespace CannasHarness.Chapter24ActualSO3NativeKksMoment

open Chapter22ActualSO3GramIdentityChart Chapter22ActualSO3GramAtlas
  Chapter22ActualSO3GramAdjoint Chapter22ActualSO3CotangentLift
  Chapter22ActualSO3CoadjointAngular Chapter22ActualSO3AxialRiesz Chapter22ActualSO3CotangentJoint
  Chapter24ActualSO3CoadjointNormalPlane Chapter24ActualSO3CoadjointLocalSphere
  Chapter24ActualSO3CoadjointRotatedAtlas Chapter24ActualSO3AmbientKks
  Chapter24ActualSO3AxialKks Chapter24ActualSO3SmoothKks
  Chapter24ActualSO3CoadjointOrbitAction

attribute [local instance] actualSO3GramChartedSpace actualSO3Gram_isManifold
local notation "IG" => (𝓘(ℝ,Skew))
local notation "IP" => (𝓘(ℝ,Position))
local notation "ID" => (𝓘(ℝ,NativeSkewDual))
local notation "IR" => (𝓘(ℝ,ℝ))
variable {x : Position} {hx : x ≠ 0}
local notation "IO" => (𝓘(ℝ,OrthogonalPlane x))

def actualOrbitInclusionMoment (p : ActualAxialOrbit x) : NativeSkewDual :=
  actualDualAxialIdentification p.val

theorem actualOrbitInclusionMoment_smooth (A : NativeSO3CoadjointSpherePatch x hx) :
    letI := actualCoadjointRotatedChartedSpace A
    ContMDiff IO ID ∞ (@actualOrbitInclusionMoment x) := by
  letI := actualCoadjointRotatedChartedSpace A
  have hLin : IsLinearMap ℝ (actualDualAxialIdentification : Position → NativeSkewDual) :=
    actualDualAxialIdentification.toLinearEquiv.toLinearMap.isLinear
  have hCont : Continuous (actualDualAxialIdentification : Position → NativeSkewDual) :=
    actualDualAxialIdentification.continuous
  have hBound : IsBoundedLinearMap ℝ (actualDualAxialIdentification : Position → NativeSkewDual) :=
    (IsBoundedLinearMap.isLinearMap_and_continuous_iff_isBoundedLinearMap
      (𝕜 := ℝ) (actualDualAxialIdentification : Position → NativeSkewDual)).mp ⟨hLin,hCont⟩
  exact hBound.contDiff.contMDiff.comp (actualCoadjointRotated_inclusion_smooth A)

theorem actualOrbitInclusionMoment_equivariant (g : G) (p : ActualAxialOrbit x) :
    actualOrbitInclusionMoment (actualOrbitJointAction (g,p)) =
      actualSO3Coadjoint g (actualOrbitInclusionMoment p) :=
  actualOrbitJointAction_dual g p

private theorem actualMovingOrbitPoint_ne_zero (p : ActualAxialOrbit x) (hx : x ≠ 0) :
    p.val ≠ 0 := by
  have he : rotationCLM (actualOrbitRepresentative p) x = p.val :=
    congrArg Subtype.val (actualOrbitRepresentative_center p)
  intro hz
  apply hx
  exact (rotationDiffeomorph (actualOrbitRepresentative p)).injective
    (he.trans (hz.trans ((rotationCLM (actualOrbitRepresentative p)).map_zero).symm))

/-- Hamilton's equation with the source's positive KKS form and the differential
of the true orbit inclusion paired against a Lie element. -/
theorem actualOrbitInclusionMoment_Hamilton (A : NativeSO3CoadjointSpherePatch x hx)
    (B : Skew) (p : ActualAxialOrbit x) (v : OrthogonalPlane x) :
    letI := actualCoadjointRotatedChartedSpace A
    actualNativeOrbitKks A p ![actualOrbitFundamental A B p,v] =
      mfderiv IO IR (fun q : ActualAxialOrbit x => actualOrbitInclusionMoment q B) p v := by
  letI := actualCoadjointRotatedChartedSpace A
  letI := actualCoadjointRotated_isManifold A
  obtain ⟨a,rfl⟩ := bookAxialSkew_surjective B
  let D : OrthogonalPlane x →L[ℝ] Position :=
    mfderiv IO IP (Subtype.val : ActualAxialOrbit x → Position) p
  have him := actualNativeOrbit_inclusion_image A p
  change Set.range D = ActualOrbitImage p.val at him
  have hv : D v ∈ ActualOrbitImage p.val := him ▸ Set.mem_range_self v
  have hG := actualOrbitFundamental_under_inclusion A a p
  change D (actualOrbitFundamental A (bookAxialSkew a) p) = bookCross a p.val at hG
  let T : Position →L[ℝ] ℝ :=
    (ContinuousLinearMap.apply ℝ ℝ (bookAxialSkew a)).comp
      actualDualAxialIdentification.toContinuousLinearMap
  have hT : (fun q : ActualAxialOrbit x => actualOrbitInclusionMoment q (bookAxialSkew a)) =
      T ∘ Subtype.val := rfl
  rw [hT,mfderiv_comp p T.mdifferentiableAt
    ((actualCoadjointRotated_inclusion_smooth A p).mdifferentiableAt (by simp)),
    T.mfderiv_eq]
  unfold actualNativeOrbitKks
  rw [ContinuousAlternatingMap.compContinuousLinearMap_apply,actualAmbientKksForm_eval]
  change actualAxialKksArea p.val (D (actualOrbitFundamental A (bookAxialSkew a) p)) (D v)
    = T (D v)
  rw [hG]
  have hc := actualAxialKksArea_contract p.val (actualMovingOrbitPoint_ne_zero p hx) a (D v) hv
  rw [actualAxialCoadjointOrbit_mfderiv_one] at hc
  change actualAxialKksArea p.val (bookCross a p.val) (D v) =
    fderiv ℝ (T : Position → ℝ) p.val (D v) at hc
  rwa [T.hasFDerivAt.fderiv] at hc

private theorem actualKksRotation_inner (g : G) (y z : Position) :
    inner ℝ (rotationCLM g y) (rotationCLM g z) = inner ℝ y z := by
  calc
    _ = actualDualAxialIdentification (rotationCLM g y)
          (actualAxialIdentification (rotationCLM g z)) :=
      (actualDualAxialIdentification_eval _ _).symm
    _ = actualDualAxialIdentification y (actualAxialIdentification z) := by
      rw [← actualCoadjoint_is_original_rotation,← actualAdjoint_is_original_rotation]
      unfold actualSO3Coadjoint
      rw [ContinuousLinearMap.comp_apply,← actualSO3Adjoint_mul,inv_mul_cancel,
        actualSO3Adjoint_one]
    _ = _ := actualDualAxialIdentification_eval _ _

private theorem actualOrbitFixedRotation_smooth
    (A : NativeSO3CoadjointSpherePatch x hx) (g : G) :
    letI := actualCoadjointRotatedChartedSpace A
    ContMDiff IO IO ∞ (actualOrbitRotation x g : ActualAxialOrbit x → ActualAxialOrbit x) := by
  letI := actualCoadjointRotatedChartedSpace A
  let F := actualOrbitRotation x g
  let incl : ActualAxialOrbit x → Position := Subtype.val
  intro p
  let r := actualOrbitRepresentative (F p)
  let L : Position →L[ℝ] OrthogonalPlane x :=
    (axialPlaneProjection x hx).comp ((rotationCLM r⁻¹).comp (rotationCLM g))
  have he : extChartAt IO (F p) ∘ F = L ∘ incl := by
    rw [extChartAt_coe,modelWithCornersSelf_coe,Function.id_comp]
    funext y
    exact rotatedNativeOrbitChart_apply A r (F y)
  have h := L.contDiff.contMDiff.comp (actualCoadjointRotated_inclusion_smooth A)
  apply contMDiffAt_iff_target.mpr
  exact ⟨F.continuous.continuousAt, by rw [he]; exact h.contMDiffAt⟩

/-- The genuine rotation preserves KKS via the native derivative of the
fixed-group-element map, on the same continuous alternating form on the orbit. -/
theorem actualNativeOrbitKks_preserved (A : NativeSO3CoadjointSpherePatch x hx)
    (g : G) (p : ActualAxialOrbit x) :
    letI := actualCoadjointRotatedChartedSpace A
    let F := actualOrbitRotation x g
    (actualNativeOrbitKks A (F p)).compContinuousLinearMap (mfderiv IO IO F p) =
      actualNativeOrbitKks A p := by
  letI := actualCoadjointRotatedChartedSpace A
  letI := actualCoadjointRotated_isManifold A
  let F := actualOrbitRotation x g
  let incl : ActualAxialOrbit x → Position := Subtype.val
  have hF : ContMDiff IO IO ∞ (F : ActualAxialOrbit x → ActualAxialOrbit x) :=
    actualOrbitFixedRotation_smooth A g
  have hi := actualCoadjointRotated_inclusion_smooth A
  have he : incl ∘ F = rotationCLM g ∘ incl := rfl
  have hD₁ := mfderiv_comp p ((hi (F p)).mdifferentiableAt (by simp))
    ((hF p).mdifferentiableAt (by simp))
  change mfderiv IO IP (incl ∘ F) p =
    (mfderiv IO IP incl (F p)).comp (mfderiv IO IO F p) at hD₁
  have hD₂ := mfderiv_comp p (rotationCLM g).mdifferentiableAt
    ((hi p).mdifferentiableAt (by simp))
  change mfderiv IO IP (rotationCLM g ∘ incl) p =
    (mfderiv IP IP (rotationCLM g) (incl p)).comp (mfderiv IO IP incl p) at hD₂
  rw [(rotationCLM g).mfderiv_eq] at hD₂
  have hD : (mfderiv IO IP incl (F p)).comp (mfderiv IO IO F p) =
      (rotationCLM g).comp (mfderiv IO IP incl p) := by
    rw [← hD₁,he,hD₂]
  change (actualNativeOrbitKks A (F p)).compContinuousLinearMap (mfderiv IO IO F p) =
    actualNativeOrbitKks A p
  ext v
  unfold actualNativeOrbitKks
  simp only [ContinuousAlternatingMap.compContinuousLinearMap_apply,
    actualAmbientKksForm_eval,Function.comp_apply]
  let D : OrthogonalPlane x →L[ℝ] Position := mfderiv IO IP incl p
  have hD' (u : OrthogonalPlane x) :
      mfderiv IO IP incl (F p) (mfderiv IO IO F p u) = rotationCLM g (D u) :=
    congrArg (fun L : OrthogonalPlane x →L[ℝ] Position => L u) hD
  change actualAxialKksArea (F p).val
    (mfderiv IO IP incl (F p) (mfderiv IO IO F p (v 0)))
    (mfderiv IO IP incl (F p) (mfderiv IO IO F p (v 1))) =
      ((actualAmbientKksForm p.val).compContinuousLinearMap D) v
  rw [ContinuousAlternatingMap.compContinuousLinearMap_apply,actualAmbientKksForm_eval]
  have hval : (F p).val = rotationCLM g p.val := actualOrbitRotation_apply x g p
  rw [hD',hD',hval]
  simp only [Function.comp_apply,actualAxialKksArea,bookCross_rotation,actualKksRotation_inner]

#print axioms actualOrbitInclusionMoment_smooth
#print axioms actualOrbitInclusionMoment_equivariant
#print axioms actualOrbitInclusionMoment_Hamilton
#print axioms actualNativeOrbitKks_preserved

end CannasHarness.Chapter24ActualSO3NativeKksMoment
