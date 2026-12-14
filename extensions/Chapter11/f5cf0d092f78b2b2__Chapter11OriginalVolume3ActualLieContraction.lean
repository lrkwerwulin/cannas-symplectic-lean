import CannasHarness.Chapter11OriginalVolume3PullbackJets
import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.Analysis.Calculus.FDeriv.Symmetric

/-! The actual zero-time generator and its derivative for the
same jointly C² coordinate family. The needed mixed jet follows
from the true second derivative and its symmetry, not a supplied
commutation of finite differences or time and space derivatives. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 5500000
noncomputable section
open scoped BigOperators
namespace CannasHarness.Smooth.Ch11OriginalVolumeContraction

abbrev TimeSpace3 := ℝ × X3

def actualSpaceEntry3 : X3 →L[ℝ] TimeSpace3 := ContinuousLinearMap.inr ℝ ℝ X3
def actualTimeEntry3 : ℝ →L[ℝ] TimeSpace3 := ContinuousLinearMap.inl ℝ ℝ X3

def actualVolumeSlice3 (Γ : TimeSpace3 → X3) (t : ℝ) (x : X3) := Γ (t,x)

def actualZeroTimeGenerator3 (Γ : TimeSpace3 → X3) (x : X3) : X3 :=
  fderiv ℝ Γ (0,x) (1,0)

def actualGeneratorSpatialDerivative3 (Γ : TimeSpace3 → X3) (x : X3) : X3 →L[ℝ] X3 :=
  (ContinuousLinearMap.apply ℝ X3 (show TimeSpace3 from (1,0))).comp
    ((fderiv ℝ (fderiv ℝ Γ) (0,x)).comp actualSpaceEntry3)

theorem actual_spatial_line_derivative3 (t : ℝ) (p : X3) :
    HasFDerivAt (fun q : X3 => (t,q)) actualSpaceEntry3 p := by
  simpa only [actualSpaceEntry3,ContinuousLinearMap.inr_apply,Prod.mk_add_mk,zero_add,add_zero] using
    (actualSpaceEntry3.hasFDerivAt (x:=p)).add_const (t,0)

theorem actual_temporal_line_derivative3 (p : X3) (t : ℝ) :
    HasDerivAt (fun s : ℝ => (s,p)) (show TimeSpace3 from (1,0)) t := by
  have h := ((actualTimeEntry3.hasFDerivAt (x:=t)).add_const (0,p)).hasDerivAt
  simpa only [actualTimeEntry3,ContinuousLinearMap.inl_apply,Prod.mk_add_mk,zero_add,add_zero] using h

theorem actual_volume_slice_true_spatial_fderiv3
    {Γ : TimeSpace3 → X3} (hΓ : ContDiff ℝ 2 Γ) (t : ℝ) (p : X3) :
    fderiv ℝ (actualVolumeSlice3 Γ t) p = (fderiv ℝ Γ (t,p)).comp actualSpaceEntry3 :=
  (((hΓ.differentiable two_ne_zero (t,p)).hasFDerivAt).comp p
    (actual_spatial_line_derivative3 t p)).fderiv

theorem actual_zero_time_velocity3 {Γ : TimeSpace3 → X3} (hΓ : ContDiff ℝ 2 Γ) (p : X3) :
    HasDerivAt (fun t => actualVolumeSlice3 Γ t p) (actualZeroTimeGenerator3 Γ p) 0 :=
  ((hΓ.differentiable two_ne_zero (0,p)).hasFDerivAt).comp_hasDerivAt 0
    (actual_temporal_line_derivative3 p 0)

theorem actual_family_second_fderiv_at3 {Γ : TimeSpace3 → X3}
    (hΓ : ContDiff ℝ 2 Γ) (p : X3) :
    HasFDerivAt (fderiv ℝ Γ) (fderiv ℝ (fderiv ℝ Γ) (0,p)) (0,p) :=
  ((hΓ.fderiv_right (m:=1) (by norm_num)).differentiable one_ne_zero (0,p)).hasFDerivAt

theorem actual_zero_time_generator_true_spatial_derivative3
    {Γ : TimeSpace3 → X3} (hΓ : ContDiff ℝ 2 Γ) (p : X3) :
    HasFDerivAt (actualZeroTimeGenerator3 Γ) (actualGeneratorSpatialDerivative3 Γ p) p := by
  let E := ContinuousLinearMap.apply ℝ X3 (show TimeSpace3 from (1,0))
  exact E.hasFDerivAt.comp p
    ((actual_family_second_fderiv_at3 hΓ p).comp p (actual_spatial_line_derivative3 0 p))

theorem actual_zero_time_jacobian_derivative_is_generator_spatial_jet3
    {Γ : TimeSpace3 → X3} (hΓ : ContDiff ℝ 2 Γ) (p : X3) (i j : Fin 3) :
    HasDerivAt (fun t => actualJacobianRows3 (actualVolumeSlice3 Γ t) p i j)
      (actualGeneratorSpatialDerivative3 Γ p (coordinateBasis3 i) j) 0 := by
  let E := ContinuousLinearMap.apply ℝ X3 (actualSpaceEntry3 (coordinateBasis3 i))
  let P := ContinuousLinearMap.proj (R:=ℝ) (φ:=fun _ : Fin 3 => ℝ) j
  let L := fderiv ℝ (fderiv ℝ Γ) (0,p)
  have hT := (actual_family_second_fderiv_at3 hΓ p).comp_hasDerivAt 0
    (actual_temporal_line_derivative3 p 0)
  have hE := E.hasFDerivAt.comp_hasDerivAt 0 hT
  have hP := P.hasFDerivAt.comp_hasDerivAt 0 hE
  have hF : (fun t => actualJacobianRows3 (actualVolumeSlice3 Γ t) p i j) =
      fun t => fderiv ℝ Γ (t,p) (actualSpaceEntry3 (coordinateBasis3 i)) j := by
    funext t
    change fderiv ℝ (actualVolumeSlice3 Γ t) p (coordinateBasis3 i) j = _
    rw [actual_volume_slice_true_spatial_fderiv3 hΓ t p]
    rfl
  have hS : IsSymmSndFDerivAt ℝ Γ (0,p) :=
    hΓ.contDiffAt.isSymmSndFDerivAt (by simp)
  rw [hF]
  change HasDerivAt _ (L (actualSpaceEntry3 (coordinateBasis3 i)) (1,0) j) 0
  rw [hS.eq (actualSpaceEntry3 (coordinateBasis3 i)) (1,0)]
  exact hP

def actualLieVolume3AtZero (g : X3 → ℝ) (Γ : TimeSpace3 → X3) (p : X3) : Top3 :=
  deriv (fun t => actualPullbackVolume3 g (actualVolumeSlice3 Γ) t p) 0

theorem actual_original_coordinate_lie_volume_is_exterior_contraction
    (g : X3 → ℝ) (Γ : TimeSpace3 → X3) (p : X3)
    (hg : DifferentiableAt ℝ g p) (hΓ : ContDiff ℝ 2 Γ)
    (h0 : actualVolumeSlice3 Γ 0 = id) :
    actualLieVolume3AtZero g Γ p =
      actualContractedVolume3Exterior g (actualZeroTimeGenerator3 Γ) p := by
  unfold actualLieVolume3AtZero
  exact (actual_pullback_volume_derivative_from_exact_jets g (actualVolumeSlice3 Γ)
    (actualZeroTimeGenerator3 Γ) p (fderiv ℝ g p) (actualGeneratorSpatialDerivative3 Γ p)
    hg.hasFDerivAt (actual_zero_time_generator_true_spatial_derivative3 hΓ p) h0
    (actual_zero_time_velocity3 hΓ p) (actual_zero_time_jacobian_derivative_is_generator_spatial_jet3 hΓ p)).deriv

theorem actual_cannas_p65_coordinate_lie_zero_iff_contracted_volume_closed
    (g : X3 → ℝ) (Γ : TimeSpace3 → X3) (p : X3)
    (hg : DifferentiableAt ℝ g p) (hΓ : ContDiff ℝ 2 Γ)
    (h0 : actualVolumeSlice3 Γ 0 = id) :
    actualLieVolume3AtZero g Γ p = 0 ↔
      actualContractedVolume3Exterior g (actualZeroTimeGenerator3 Γ) p = 0 := by
  rw [actual_original_coordinate_lie_volume_is_exterior_contraction g Γ p hg hΓ h0]

#print axioms actual_zero_time_generator_true_spatial_derivative3
#print axioms actual_zero_time_jacobian_derivative_is_generator_spatial_jet3
#print axioms actual_original_coordinate_lie_volume_is_exterior_contraction
#print axioms actual_cannas_p65_coordinate_lie_zero_iff_contracted_volume_closed
end CannasHarness.Smooth.Ch11OriginalVolumeContraction
