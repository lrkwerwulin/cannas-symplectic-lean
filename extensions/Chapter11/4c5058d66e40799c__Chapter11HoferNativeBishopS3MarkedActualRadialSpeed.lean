import CannasHarness.Chapter11HoferNativeBishopS3MarkedUndoGeometricImages
import CannasHarness.Chapter11HoferNativeBishopS3MobiusTrueNearMaximumDepth

/-! The exact original observer sees vanishing speeds on the repaired radial
parametrization. This comparison concerns the true selected datum, not
estimates for all marked disks. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 24000000
set_option synthInstance.maxHeartbeats 1400000
noncomputable section
open Set Filter Complex Manifold Bundle
open scoped ContDiff Manifold Topology
namespace CannasHarness.Smooth.Ch11HoferNativeBubble
open Ch11ActualStandardS3Radial Ch11HoferNativeStandardS3 Ch11HoferNativeSphereTangentLift
open Ch11HoferEnergy Ch11HoferNativeDisk
local notation "P" => CylinderModel
local notation "CE" => Complex.equivRealProdCLM
local notation "S3" => NativeWeinsteinS3
local notation "IP" => 𝓘(ℝ,P)
local notation "IS" => 𝓘(ℝ,E₃)
local notation "G" => nativeBishopS3ActualZeroParameterRadialRows
local notation "e" => nativeBishopS3ShrinkingMobiusRadius
local notation "K" => nativeHoferRoundClosedDisk 1
local notation "j" => (Subtype.val : S3→E₄)
local notation "U" => nativeHoferS3PlaneAmbient
local notation "a₀" => nativeHoferS3PlaneHeight

def nativeBishopS3MarkedRadialOriginalGradient (n : ℕ) : P→ℝ :=
  nativeBubbleGradientSize (nativeBishopAffineObservedSpeed (E:=E₃) j) ((G).projection n) ((G).height n)

theorem native_bishop_S3_radial_rows_true_scalar_map (n : ℕ) (z : P) :
    (G).filling n z=e n • z := by
  rw [native_bishop_S3_radial_rows_literal_filling]
  have h : (((e n:ℝ):ℂ)*(CE).symm z)=e n • (CE).symm z := Complex.real_smul.symm
  rw [h,map_smul,Complex.equivRealProdCLM.apply_symm_apply]

theorem native_bishop_S3_marked_radial_actual_original_gradient_shrinking_cap :
    ∃ C>0,∀ n z,z∈K→nativeBishopS3MarkedRadialOriginalGradient n z≤C*e n := by
  let O₀ := fun z : P=>(a₀ z,U z)
  have hO : ContDiff ℝ ∞ O₀ := native_hofer_S3_plane_height_smooth.prodMk native_hofer_S3_plane_ambient_smooth
  have hK : IsCompact K := native_hofer_round_closed_disk_isCompact zero_le_one
  obtain ⟨B,hB⟩ := (hK.image (hO.continuous_fderiv (by simp)).norm).bddAbove
  let C := max 1 B
  have hC : 0<C := zero_lt_one.trans_le (le_max_left _ _)
  refine ⟨2*C,by positivity,?_⟩
  intro n z hz
  let f := (G).filling n
  let w := f z
  let u := (G).projection n
  let a := (G).height n
  let O := fun y : P=>(a y,j (u y))
  let L := e n • ContinuousLinearMap.id ℝ P
  have hF : HasFDerivAt f L z := by
    have hEq : f=(fun y : P=> e n • y) := funext (native_bishop_S3_radial_rows_true_scalar_map n)
    rw [hEq]
    exact (hasFDerivAt_id z).const_smul (e n)
  have hFn : O=(fun y=>(O₀∘f) y-(nativeBishopS3UnitBoundaryTranslation (e n),(0:E₄))) := by
    funext y
    change (a₀ (f y)-nativeBishopS3UnitBoundaryTranslation (e n),U (f y))=
      (a₀ (f y)-nativeBishopS3UnitBoundaryTranslation (e n),U (f y)-0)
    rw [sub_zero]
  have hDer : fderiv ℝ O z=(fderiv ℝ O₀ w).comp L := by
    rw [hFn]
    exact (((hO.differentiable (by simp) w).hasFDerivAt.comp z hF).sub_const _).fderiv
  have hN := (G).roundClosed_subset n hz
  have hDu : MDifferentiableAt IP IS u z := (((G).projection_smooth n z hN).contMDiffAt
    (((G).isOpen_neighborhood n).mem_nhds hN)).mdifferentiableAt (by simp)
  have hDa : DifferentiableAt ℝ a z := (((G).height_smooth n z hN).contDiffAt
    (((G).isOpen_neighborhood n).mem_nhds hN)).differentiableAt (by simp)
  have hj := native_bishop_standard_S3_ambient_observation_is_smooth_embedding.1
  have hEst :=
    (native_bishop_observed_opNorm_cap_and_normalized_lower j u a z (hj.mdifferentiableAt (by simp)) hDu hDa).2
  change nativeBishopS3MarkedRadialOriginalGradient n z≤2*‖fderiv ℝ O z‖ at hEst
  have hU : ‖fderiv ℝ O₀ w‖≤C :=
    (hB ⟨w,(G).filling_image n hz,rfl⟩).trans (le_max_right _ _)
  have hL : ‖L‖≤e n := by
    have he := native_bishop_S3_shrinking_mobius_radius_pos n
    apply ContinuousLinearMap.opNorm_le_bound _ he.le
    intro v
    change ‖e n • v‖≤e n*‖v‖
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos he]
  calc
    _≤2*‖fderiv ℝ O z‖ := hEst
    _≤2*(‖fderiv ℝ O₀ w‖*‖L‖) := by
      rw [hDer]
      exact mul_le_mul_of_nonneg_left (ContinuousLinearMap.opNorm_comp_le _ _) (by norm_num)
    _≤2*(C*e n) := mul_le_mul_of_nonneg_left (mul_le_mul hU hL (norm_nonneg _) hC.le) (by norm_num)
    _=(2*C)*e n := by ring

theorem native_bishop_S3_marked_radial_actual_no_diverging_unweighted_selector :
    IsEmpty (NativeHoferUnweightedDiskSelection 1 nativeBishopS3MarkedRadialOriginalGradient) := by
  obtain ⟨C,hC,hBound⟩ := native_bishop_S3_marked_radial_actual_original_gradient_shrinking_cap
  refine ⟨fun S=>?_⟩
  have hS : Tendsto (fun n=>S.scale n*C) atTop (𝓝 0) := by
    simpa only [zero_mul] using S.scale_zero.mul_const C
  have hSmall : ∀ᶠ n in atTop,S.scale n*C<1 :=
    hS.eventually (Iio_mem_nhds (show (0:ℝ)<1 by norm_num))
  obtain ⟨N,hN⟩ := eventually_atTop.mp hSmall
  have hAt : S.scale N*C<1 := hN N le_rfl
  have hh := hBound (N+S.tail) (S.center N) (native_hofer_round_disk_subset_closed 1 (S.center_inside N))
  have hu : nativeBishopS3MarkedRadialOriginalGradient (N+S.tail) (S.center N)≤C :=
    hh.trans ((mul_le_mul_of_nonneg_left (native_bishop_S3_shrinking_mobius_radius_lt_one (N+S.tail)).le
      hC.le).trans_eq (mul_one C))
  have hk := mul_le_mul_of_nonneg_left hu (S.scale_pos N).le
  rw [S.center_normalized N] at hk
  exact (not_le_of_gt hAt) hk

theorem native_bishop_S3_actual_unweighted_selection_contrast_under_radial_normalization :
    Nonempty (NativeHoferUnweightedDiskSelection 1 nativeBishopS3MobiusOriginalGradient) ∧
    IsEmpty (NativeHoferUnweightedDiskSelection 1 nativeBishopS3MarkedRadialOriginalGradient) :=
  ⟨actual_native_bishop_S3_mobius_true_unweighted_nearmax_selection_exists,
    native_bishop_S3_marked_radial_actual_no_diverging_unweighted_selector⟩

#print axioms native_bishop_S3_radial_rows_true_scalar_map
#print axioms native_bishop_S3_marked_radial_actual_original_gradient_shrinking_cap
#print axioms native_bishop_S3_marked_radial_actual_no_diverging_unweighted_selector
#print axioms native_bishop_S3_actual_unweighted_selection_contrast_under_radial_normalization
end CannasHarness.Smooth.Ch11HoferNativeBubble
