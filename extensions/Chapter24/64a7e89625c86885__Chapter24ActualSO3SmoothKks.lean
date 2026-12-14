import CannasHarness.Chapter24ActualSO3CoadjointRotatedAtlas
import CannasHarness.Chapter24ActualSO3AmbientKks
import Mathlib.LinearAlgebra.Determinant
import Mathlib.Geometry.Manifold.ContMDiff.Atlas

/-! The literal SO(3) coadjoint-orbit KKS form in the exact rotation
atlas: the verified normalized ambient alternating form is pulled
back along the true native inclusion. Smoothness is operator-norm
smoothness on each full actual chart, not only scalarwise smoothness. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 16000000
noncomputable section
open Set Function Filter Matrix
open scoped Matrix Matrix.Norms.Operator Manifold ContDiff Topology

namespace CannasHarness.Chapter24ActualSO3SmoothKks
open Chapter22ActualSO3GramIdentityChart Chapter22ActualSO3GramAtlas Chapter22ActualSO3GramAdjoint
  Chapter22ActualSO3CotangentLift
  Chapter22ActualSO3AxialRiesz Chapter24ActualSO3CoadjointNormalPlane Chapter24ActualSO3CoadjointLocalSphere
  Chapter24ActualSO3CoadjointRotatedAtlas Chapter24ActualSO3AmbientKks Chapter24ActualSO3AxialKks

variable {x : Position} {hx : x ≠ 0}
local notation "IP" => (𝓘(ℝ,Position))
local notation "IO" => (𝓘(ℝ,OrthogonalPlane x))
attribute [local instance] actualSO3GramChartedSpace actualSO3Gram_isManifold

theorem actualKksModel_finrank_two (x : Position) (hx : x ≠ 0) :
    Module.finrank ℝ (OrthogonalPlane x) = 2 := by
  have h : (mfderiv 𝓘(ℝ,Skew) IP (actualAxialCoadjointOrbit x) (1 : G)).toLinearMap.range =
      OrthogonalPlane x := by
    ext u
    exact Set.ext_iff.mp (actualAxialCoadjointOrbit_range_one x hx) u
  have hr := actualAxialCoadjointOrbit_rank_one x hx
  rwa [h] at hr

private theorem nonzero_native_orbit_value (p : ActualAxialOrbit x) (hx : x ≠ 0) :
    p.val ≠ 0 := by
  have e : rotationCLM (actualOrbitRepresentative p) x = p.val :=
    congrArg Subtype.val (actualOrbitRepresentative_center p)
  rw [← e]
  intro he
  apply hx
  exact (rotationDiffeomorph (actualOrbitRepresentative p)).injective
    (he.trans ((rotationCLM (actualOrbitRepresentative p)).map_zero).symm)

/-- The true native tangent two-form, by restricting the verified
literal axial area to the actual differential of the orbit inclusion. -/
def actualNativeOrbitKks (A : NativeSO3CoadjointSpherePatch x hx) (p : ActualAxialOrbit x) :
    OrthogonalPlane x [⋀^Fin 2]→L[ℝ] ℝ :=
  letI := actualCoadjointRotatedChartedSpace A
  (actualAmbientKksForm p.val).compContinuousLinearMap
    (mfderiv IO IP (Subtype.val : ActualAxialOrbit x → Position) p)

theorem actualNativeOrbitKks_eval (A : NativeSO3CoadjointSpherePatch x hx)
    (p : ActualAxialOrbit x) (v : Fin 2 → OrthogonalPlane x) :
    actualNativeOrbitKks A p v =
      actualAxialKksArea p.val
        (rotationCLM (actualOrbitRepresentative p) (v 0).val)
        (rotationCLM (actualOrbitRepresentative p) (v 1).val) := by
  letI := actualCoadjointRotatedChartedSpace A
  unfold actualNativeOrbitKks
  rw [actualCoadjointRotated_inclusion_mfderiv A p,
    ContinuousAlternatingMap.compContinuousLinearMap_apply,actualAmbientKksForm_eval]
  rfl

private theorem axialRotation_inner (g : G) (a b : Position) :
    inner ℝ (rotationCLM g a) (rotationCLM g b) = inner ℝ a b := by
  calc
    _ = actualDualAxialIdentification (rotationCLM g a)
          (actualAxialIdentification (rotationCLM g b)) :=
      (actualDualAxialIdentification_eval _ _).symm
    _ = actualDualAxialIdentification a (actualAxialIdentification b) := by
      rw [← actualCoadjoint_is_original_rotation,← actualAdjoint_is_original_rotation]
      unfold actualSO3Coadjoint
      rw [ContinuousLinearMap.comp_apply,← actualSO3Adjoint_mul,inv_mul_cancel,
        actualSO3Adjoint_one]
    _ = _ := actualDualAxialIdentification_eval _ _

/-- The inclusion's actual native range is the genuine coadjoint
derivative image at the moving point, not just a chosen copy of ℝ². -/
theorem actualNativeOrbit_inclusion_image (A : NativeSO3CoadjointSpherePatch x hx)
    (p : ActualAxialOrbit x) :
    letI := actualCoadjointRotatedChartedSpace A
    Set.range (fun v : OrthogonalPlane x => (show Position from
      mfderiv IO IP (Subtype.val : ActualAxialOrbit x → Position) p v)) =
      ActualOrbitImage p.val := by
  letI := actualCoadjointRotatedChartedSpace A
  let g := actualOrbitRepresentative p
  have hp : rotationCLM g x = p.val := congrArg Subtype.val (actualOrbitRepresentative_center p)
  change Set.range (fun v : OrthogonalPlane x => (show Position from
    mfderiv IO IP (Subtype.val : ActualAxialOrbit x → Position) p v)) =
      Set.range (fun Z : Skew => (show Position from
        mfderiv 𝓘(ℝ,Skew) IP (actualAxialCoadjointOrbit p.val) (1 : G) Z))
  rw [actualCoadjointRotated_inclusion_mfderiv A p,
    actualAxialCoadjointOrbit_range_one p.val (nonzero_native_orbit_value p hx)]
  change Set.range (fun v : OrthogonalPlane x => rotationCLM g v.val) =
    {u : Position | inner ℝ p.val u = 0}
  ext u
  constructor
  · rintro ⟨v,rfl⟩
    change inner ℝ p.val (rotationCLM g v.val) = 0
    rw [← hp,axialRotation_inner]
    exact v.property
  · intro hu
    change inner ℝ p.val u = 0 at hu
    have hrot : rotationCLM g (rotationCLM g⁻¹ u) = u :=
      (rotationDiffeomorph g).right_inv u
    have hperp : inner ℝ x (rotationCLM g⁻¹ u) = 0 := by
      rw [← axialRotation_inner g x (rotationCLM g⁻¹ u),hp,hrot]
      exact hu
    exact ⟨⟨rotationCLM g⁻¹ u,hperp⟩,hrot⟩

/-- The verified pointwise nondegeneracy on original orbit velocities
is exactly nondegeneracy of the new native orbit two-form. -/
theorem actualNativeOrbitKks_nondegenerate (A : NativeSO3CoadjointSpherePatch x hx)
    (p : ActualAxialOrbit x) (v : OrthogonalPlane x)
    (h : ∀ w : OrthogonalPlane x, actualNativeOrbitKks A p ![v,w] = 0) :
    v = 0 := by
  letI := actualCoadjointRotatedChartedSpace A
  let g := actualOrbitRepresentative p
  let D : OrthogonalPlane x →L[ℝ] Position := (rotationCLM g).comp (OrthogonalPlane x).subtypeL
  have him := actualNativeOrbit_inclusion_image A p
  dsimp only at him
  rw [actualCoadjointRotated_inclusion_mfderiv A p] at him
  change Set.range D = ActualOrbitImage p.val at him
  have hv : D v ∈ ActualOrbitImage p.val := him ▸ Set.mem_range_self v
  have hzero : D v = 0 := by
    apply actualAxialKksArea_nondegenerate_on_true_image p.val (nonzero_native_orbit_value p hx) _ hv
    intro z hz
    have hz' : z ∈ Set.range D := him.symm ▸ hz
    obtain ⟨w,rfl⟩ := hz'
    have he := actualNativeOrbitKks_eval A p ![v,w]
    rw [h w] at he
    exact he.symm
  apply Subtype.ext
  change v.val = 0
  apply (rotationDiffeomorph g).injective
  change D v = rotationCLM g 0
  rw [hzero,map_zero]

def actualOrbitChartKksPullback (A : NativeSO3CoadjointSpherePatch x hx) (g : G)
    (u : OrthogonalPlane x) : OrthogonalPlane x [⋀^Fin 2]→L[ℝ] ℝ :=
  letI := actualCoadjointRotatedChartedSpace A
  let e := rotatedNativeOrbitChart A g
  (actualNativeOrbitKks A (e.symm u)).compContinuousLinearMap (mfderiv IO IO e.symm u)

/-- The literal ambient parameterization of the inverse rotated chart,
on the exact previously verified cap. -/
def actualOrbitChartAmbient (A : NativeSO3CoadjointSpherePatch x hx) (g : G)
    (u : OrthogonalPlane x) : Position := ((rotatedNativeOrbitChart A g).symm u).val

/-- No compatibility or smoothness of the comparison is supplied:
the genuine manifold chart inverse and smooth original inclusion give
this exact pullback through their true native chain rule. -/
theorem actualOrbitChartKksPullback_eq_ambient (A : NativeSO3CoadjointSpherePatch x hx) (g : G)
    (u : OrthogonalPlane x) (hu : u ∈ (rotatedNativeOrbitChart A g).target) :
    actualOrbitChartKksPullback A g u =
      (actualAmbientKksForm (actualOrbitChartAmbient A g u)).compContinuousLinearMap
        (fderiv ℝ (actualOrbitChartAmbient A g) u) := by
  letI := actualCoadjointRotatedChartedSpace A
  letI := actualCoadjointRotated_isManifold A
  let e := rotatedNativeOrbitChart A g
  have hm : e ∈ atlas (OrthogonalPlane x) (ActualAxialOrbit x) := ⟨g,rfl⟩
  have he := IsManifold.subset_maximalAtlas (I := IO) (n := ∞) hm
  have hEs : ContMDiffOn IO IO ∞ e.symm e.target := contMDiffOn_symm_of_mem_maximalAtlas he
  have huN := e.open_target.mem_nhds hu
  have hE := (hEs.contMDiffAt huN).mdifferentiableAt (by simp)
  have hI := (actualCoadjointRotated_inclusion_smooth A).mdifferentiableAt
    (x := e.symm u) (by simp)
  have H := mfderiv_comp u hI hE
  change mfderiv IO IP (actualOrbitChartAmbient A g) u =
      (mfderiv IO IP (Subtype.val : ActualAxialOrbit x → Position) (e.symm u)).comp
        (mfderiv IO IO e.symm u) at H
  rw [mfderiv_eq_fderiv] at H
  apply ContinuousAlternatingMap.ext
  intro v
  change actualAmbientKksForm (e.symm u).val (fun i =>
      (mfderiv IO IP (Subtype.val : ActualAxialOrbit x → Position) (e.symm u))
        (mfderiv IO IO e.symm u (v i))) =
    actualAmbientKksForm (e.symm u).val (fun i => fderiv ℝ (actualOrbitChartAmbient A g) u (v i))
  rw [H]
  rfl

private def actualKksPlaneBasis (x : Position) (hx : x ≠ 0) :
    Module.Basis (Fin 2) ℝ (OrthogonalPlane x) :=
  Module.finBasisOfFinrankEq ℝ (OrthogonalPlane x) (actualKksModel_finrank_two x hx)

private def actualKksPlaneDet (x : Position) (hx : x ≠ 0) :
    OrthogonalPlane x [⋀^Fin 2]→L[ℝ] ℝ where
  toAlternatingMap := (actualKksPlaneBasis x hx).det
  cont := by
    let B := actualKksPlaneBasis x hx
    change Continuous (fun v : Fin 2 → OrthogonalPlane x => B.det v)
    simp_rw [Module.Basis.det_apply,Matrix.det_fin_two,Module.Basis.toMatrix_apply]
    have h (i j : Fin 2) :
        Continuous (fun v : Fin 2 → OrthogonalPlane x => B.repr (v j) i) :=
      ((B.coord i).continuous_of_finiteDimensional).comp (continuous_apply j)
    exact ((h 0 0).mul (h 1 1)).sub ((h 0 1).mul (h 1 0))

private theorem actualKksPlane_equation (x : Position) (hx : x ≠ 0)
    (η : OrthogonalPlane x [⋀^Fin 2]→L[ℝ] ℝ) :
    η = η (actualKksPlaneBasis x hx) • actualKksPlaneDet x hx := by
  apply ContinuousAlternatingMap.toAlternatingMap_injective
  exact η.toAlternatingMap.eq_smul_basis_det (actualKksPlaneBasis x hx)

private theorem actual_axial_inner_cross_contDiffOn {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] {S : Set E}
    {f v w : E → Position} (hf : ContDiffOn ℝ ∞ f S)
    (hv : ContDiffOn ℝ ∞ v S) (hw : ContDiffOn ℝ ∞ w S) :
    ContDiffOn ℝ ∞ (fun u => inner ℝ (f u) (bookCross (v u) (w u))) S := by
  let F (i : Fin 3) := axialPositionEntry i ∘ f
  let V (i : Fin 3) := axialPositionEntry i ∘ v
  let W (i : Fin 3) := axialPositionEntry i ∘ w
  have Fh (i : Fin 3) : ContDiffOn ℝ ∞ (F i) S :=
    (axialPositionEntry i).contDiff.comp_contDiffOn hf
  have Vh (i : Fin 3) : ContDiffOn ℝ ∞ (V i) S :=
    (axialPositionEntry i).contDiff.comp_contDiffOn hv
  have Wh (i : Fin 3) : ContDiffOn ℝ ∞ (W i) S :=
    (axialPositionEntry i).contDiff.comp_contDiffOn hw
  have he : (fun u => inner ℝ (f u) (bookCross (v u) (w u))) =
      (fun u => F 0 u * (V 1 u * W 2 u - V 2 u * W 1 u) +
        F 1 u * (V 2 u * W 0 u - V 0 u * W 2 u) +
        F 2 u * (V 0 u * W 1 u - V 1 u * W 0 u)) := by
    funext u
    simp [F,V,W,axialPositionEntry_apply,bookCross,PiLp.inner_apply,Fin.sum_univ_three]
    ring
  rw [he]
  exact (((Fh 0).mul (((Vh 1).mul (Wh 2)).sub ((Vh 2).mul (Wh 1)))).add
    ((Fh 1).mul (((Vh 2).mul (Wh 0)).sub ((Vh 0).mul (Wh 2))))).add
    ((Fh 2).mul (((Vh 0).mul (Wh 1)).sub ((Vh 1).mul (Wh 0))))

/-- Operator-norm smoothness of the actual chart pullback. The
rank-two coefficient is evaluated in a genuine basis of the actual
plane; its determinant form is a fixed continuous alternating map. -/
theorem actualOrbitChartKksPullback_smooth (A : NativeSO3CoadjointSpherePatch x hx) (g : G) :
    ContDiffOn ℝ ∞ (actualOrbitChartKksPullback A g) (rotatedNativeOrbitChart A g).target := by
  let e := rotatedNativeOrbitChart A g
  let F := actualOrbitChartAmbient A g
  let D := fderiv ℝ F
  let B := actualKksPlaneBasis x hx
  have hF : ContDiffOn ℝ ∞ F e.target := rotatedNativeOrbitChart_inverse_smooth A g
  have hD : ContDiffOn ℝ ∞ D e.target := hF.fderiv_of_isOpen e.open_target (by simp)
  have hV (i : Fin 2) : ContDiffOn ℝ ∞ (fun u => D u (B i)) e.target :=
    hD.clm_apply contDiffOn_const
  let C := fun u => actualAxialKksArea (F u) (D u (B 0)) (D u (B 1))
  have hC : ContDiffOn ℝ ∞ C e.target := by
    exact (actual_axial_inner_cross_contDiffOn hF (hV 0) (hV 1)).div
      (actualAxialRadiusSquare_smooth.comp_contDiffOn hF)
      (fun u _ => inner_self_ne_zero.mpr (nonzero_native_orbit_value (e.symm u) hx))
  have he : EqOn (actualOrbitChartKksPullback A g)
      (fun u => C u • actualKksPlaneDet x hx) e.target := by
    intro u hu
    have eq :=
      actualKksPlane_equation x hx ((actualAmbientKksForm (F u)).compContinuousLinearMap (D u))
    rw [actualOrbitChartKksPullback_eq_ambient A g u hu]
    rw [ContinuousAlternatingMap.compContinuousLinearMap_apply,actualAmbientKksForm_eval] at eq
    exact eq
  letI : IsBoundedSMul ℝ (OrthogonalPlane x [⋀^Fin 2]→L[ℝ] ℝ) :=
    IsBoundedSMul.of_norm_smul_le (fun c (η : OrthogonalPlane x [⋀^Fin 2]→L[ℝ] ℝ) => by
      change ‖c • η.toContinuousMultilinearMap‖ ≤ ‖c‖ * ‖η.toContinuousMultilinearMap‖
      exact η.toContinuousMultilinearMap.opNorm_smul_le c)
  have h0 : ContDiffOn ℝ ∞ (fun _ : OrthogonalPlane x => actualKksPlaneDet x hx) e.target :=
    contDiffOn_const
  have hS : ContDiffOn ℝ ∞ (fun u => C u • actualKksPlaneDet x hx) e.target := hC.smul h0
  exact hS.congr he

#print axioms actualKksModel_finrank_two
#print axioms actualNativeOrbitKks
#print axioms actualNativeOrbitKks_eval
#print axioms actualNativeOrbit_inclusion_image
#print axioms actualNativeOrbitKks_nondegenerate
#print axioms actualOrbitChartKksPullback_eq_ambient
#print axioms actualOrbitChartKksPullback_smooth
end CannasHarness.Chapter24ActualSO3SmoothKks
