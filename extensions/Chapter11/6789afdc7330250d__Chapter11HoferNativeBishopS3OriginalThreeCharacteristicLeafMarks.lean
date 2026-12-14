import CannasHarness.Chapter11HoferNativeBishopS3AffineActualCharacteristicLeaves
import CannasHarness.Chapter11HoferNativeBishopS3MarkedUndoGeometricImages

/-! Equation (76) in the concrete affine sphere model: assignments
to three actual regular characteristic leaves, not assignments to
three arbitrarily fixed target points. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 23000000
set_option synthInstance.maxHeartbeats 1400000
noncomputable section
open Set Function Complex Manifold
open scoped ContDiff Manifold
namespace CannasHarness.Smooth.Ch11HoferNativeBubble
open Ch11ActualStandardS3Radial Ch11HoferNativeStandardS3 Ch11HoferEnergy Ch11HoferNativeDisk
local notation "P" => CylinderModel
local notation "S" => NativeWeinsteinS3
local notation "CE" => Complex.equivRealProdCLM
local notation "IP" => 𝓘(ℝ,P)
local notation "IS" => 𝓘(ℝ,E₃)
local notation "IR" => 𝓘(ℝ,ℝ)
local notation "ι" => nativeHoferS3PlaneProjection
local notation "α" => actualWeinsteinStandardAlphaS3
local notation "B" => nativeBishopUnitMobius

def nativeBishopS3ActualFillingRayParam (w : ℂ) (t : ℝ) : S :=
  ι (CE ((t:ℂ)*w))

def nativeBishopS3ActualCharacteristicRay (w : ℂ) : Set S :=
  (nativeBishopS3ActualFillingRayParam w) '' Ioo (0:ℝ) 1

local notation "ray" => nativeBishopS3ActualCharacteristicRay

theorem native_bishop_S3_actual_characteristic_ray_param_regular_and_tangent
    {w : ℂ} (hw : ‖w‖=1) (t : ℝ) :
    let u := nativeBishopS3ActualFillingRayParam w
    let v := mfderiv IR IS u t (1:ℝ)
    v≠0 ∧ Form.eval₁ α (u t) v=0 := by
  let z := CE w
  let h := fun s : ℝ=>s • z
  have hz : z≠0 := by
    intro he
    have hh : w=0 := (CE).injective (by change CE w=0 at he; rwa [map_zero])
    rw [hh,norm_zero] at hw
    exact zero_ne_one hw
  have hFun : nativeBishopS3ActualFillingRayParam w=ι∘h := by
    funext s
    change ι (CE ((s:ℂ)*w))=ι (s • CE w)
    rw [←Complex.real_smul,map_smul]
  have hRad := native_bishop_S3_affine_radial_characteristic_explicit_path z t
  have hI : MDifferentiableAt IP IS ι (h t) :=
    native_hofer_S3_plane_projection_smooth.mdifferentiableAt (by simp)
  have hMF := (hI.hasMFDerivAt.comp t hRad.1.hasFDerivAt.hasMFDerivAt).mfderiv
  have hv : (show E₃ from mfderiv IR IS (ι∘h) t (1:ℝ))=mfderiv IP IS ι (t • z) z := by
    have hh := congrArg (fun L : ℝ→L[ℝ]E₃=>L 1) hMF
    change _=mfderiv IP IS ι (t • z) (ContinuousLinearMap.toSpanSingleton ℝ z (1:ℝ)) at hh
    rw [ContinuousLinearMap.toSpanSingleton_apply_one] at hh
    exact hh
  rw [hFun]
  dsimp only
  constructor
  · intro he
    have hZero : mfderiv IP IS ι (t • z) z=0 := hv.symm.trans he
    exact hz (native_bishop_standard_S3_affine_filling_immersive (t • z)
      (hZero.trans ((mfderiv IP IS ι (t • z)).map_zero).symm))
  · exact (congrArg (fun x : E₃=>Form.eval₁ α (ι (t • z)) x) hv).trans hRad.2

theorem native_bishop_S3_actual_distinct_unit_characteristic_rays_disjoint
    {w v : ℂ} (hw : ‖w‖=1) (hv : ‖v‖=1) (h : w≠v) : Disjoint (ray w) (ray v) := by
  apply Set.disjoint_left.mpr
  rintro q ⟨s,hs,hq⟩ ⟨t,ht,hq'⟩
  have hh : (s:ℂ)*w=(t:ℂ)*v := (CE).injective
    (native_bishop_standard_S3_affine_filling_injective (hq.trans hq'.symm))
  have hn := congrArg norm hh
  simp only [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hs.1,abs_of_pos ht.1,hw,hv,mul_one] at hn
  rw [hn] at hh
  exact h (mul_left_cancel₀ (Complex.ofReal_ne_zero.mpr ht.1.ne') hh)

theorem native_bishop_S3_actual_radius_circle_mark_hits_its_leaf_iff
    {p a : ℝ} (hp : |p|<1) (ha : 0<a) (ha₁ : a<1) {w : ℂ} (hw : ‖w‖=1) :
    ι (nativeBishopScaledDiskMobius p a (CE w))∈ray w ↔ B p w=w := by
  have ht : ‖B p w‖=1 := (native_bishop_mobius_closed_and_open_norm hp w hw.le).2.2 hw
  constructor
  · rintro ⟨s,hs,he⟩
    change ι (CE ((s:ℂ)*w))=ι (CE ((a:ℂ)*B p ((CE).symm (CE w)))) at he
    rw [Complex.equivRealProdCLM.symm_apply_apply] at he
    have hC := (CE).injective (native_bishop_standard_S3_affine_filling_injective he)
    have hn := congrArg norm hC
    simp only [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hs.1,abs_of_pos ha,hw,ht,mul_one] at hn
    rw [hn] at hC
    exact (mul_left_cancel₀ (Complex.ofReal_ne_zero.mpr ha.ne') hC).symm
  · intro h
    refine ⟨a,⟨ha,ha₁⟩,?_⟩
    change ι (CE ((a:ℂ)*w))=ι (CE ((a:ℂ)*B p ((CE).symm (CE w))))
    rw [Complex.equivRealProdCLM.symm_apply_apply,h]

def nativeBishopS3Hofer76ActualThreeCharacteristicMarks (u : P→S) : Prop :=
  u (CE (1:ℂ))∈ray (1:ℂ) ∧ u (CE I)∈ray I ∧ u (CE (-1:ℂ))∈ray (-1:ℂ)

private theorem native_bishop_S3_true_1_I_neg1_marker_separation :
    (1:ℂ)≠I ∧ (1:ℂ)≠ -1 ∧ I≠(-1:ℂ) := by
  refine ⟨fun h=>?_,by norm_num,fun h=>?_⟩
  · have hh := congrArg Complex.im h
    norm_num at hh
  · have hh := congrArg Complex.im h
    norm_num at hh

theorem native_bishop_S3_actual_three_distinct_characteristic_marking_leaves_are_disjoint :
    Disjoint (ray (1:ℂ)) (ray I) ∧ Disjoint (ray (1:ℂ)) (ray (-1:ℂ)) ∧
      Disjoint (ray I) (ray (-1:ℂ)) := by
  have h := native_bishop_S3_true_1_I_neg1_marker_separation
  have hn : ‖(-1:ℂ)‖=1 := by rw [norm_neg,norm_one]
  exact ⟨native_bishop_S3_actual_distinct_unit_characteristic_rays_disjoint norm_one Complex.norm_I h.1,
    native_bishop_S3_actual_distinct_unit_characteristic_rays_disjoint norm_one hn h.2.1,
    native_bishop_S3_actual_distinct_unit_characteristic_rays_disjoint Complex.norm_I hn h.2.2⟩

theorem native_bishop_S3_Hofer76_true_characteristic_leaf_assignments_iff_parameter_zero
    {p a : ℝ} (hp : |p|<1) (ha : 0<a) (ha₁ : a<1) :
    nativeBishopS3Hofer76ActualThreeCharacteristicMarks (ι∘nativeBishopScaledDiskMobius p a)
      ↔ p=0 := by
  have h := native_bishop_S3_true_1_I_neg1_marker_separation
  have hn : ‖(-1:ℂ)‖=1 := by rw [norm_neg,norm_one]
  unfold nativeBishopS3Hofer76ActualThreeCharacteristicMarks
  simp only [Function.comp_apply]
  rw [native_bishop_S3_actual_radius_circle_mark_hits_its_leaf_iff hp ha ha₁ (norm_one : ‖(1:ℂ)‖=1),
    native_bishop_S3_actual_radius_circle_mark_hits_its_leaf_iff hp ha ha₁ Complex.norm_I,
    native_bishop_S3_actual_radius_circle_mark_hits_its_leaf_iff hp ha ha₁ hn]
  exact native_bishop_real_mobius_three_fixed_markers_force_identity hp norm_one Complex.norm_I hn h.1 h.2.1 h.2.2

theorem native_bishop_S3_actual_normalizing_undo_restores_Hofer76_characteristic_marks
    (n : ℕ) :
    let F := nativeBishopStandardS3ConcreteShrinkingMobiusFamily
    ¬ nativeBishopS3Hofer76ActualThreeCharacteristicMarks (F.projection n) ∧
    nativeBishopS3Hofer76ActualThreeCharacteristicMarks
      ((F.projection n)∘nativeBishopS3ActualMobiusSourceUndo n) := by
  let F := nativeBishopStandardS3ConcreteShrinkingMobiusFamily
  let e := nativeBishopS3ShrinkingMobiusRadius n
  let p := nativeBishopS3EscapingMobiusParameter n
  have he := native_bishop_S3_shrinking_mobius_radius_pos n
  have he₁ := native_bishop_S3_shrinking_mobius_radius_lt_one n
  have hp := native_bishop_S3_escaping_mobius_parameter_unit_open n
  refine ⟨fun h=>hp.1.ne' ((native_bishop_S3_Hofer76_true_characteristic_leaf_assignments_iff_parameter_zero
    hp.2.2 he he₁).1 (show nativeBishopS3Hofer76ActualThreeCharacteristicMarks
        (ι∘nativeBishopScaledDiskMobius p e) from h)),?_⟩
  have hM (w : ℂ) (hw : ‖w‖=1) :
      F.projection n (nativeBishopS3ActualMobiusSourceUndo n (CE w))∈ray w :=
    ⟨e,⟨he,he₁⟩,(native_bishop_S3_actual_undo_preserves_true_radial_boundary_assignments n hw).2.symm⟩
  exact ⟨hM 1 norm_one,hM I Complex.norm_I,hM (-1) (by rw [norm_neg,norm_one])⟩

#print axioms native_bishop_S3_actual_characteristic_ray_param_regular_and_tangent
#print axioms native_bishop_S3_actual_distinct_unit_characteristic_rays_disjoint
#print axioms native_bishop_S3_actual_radius_circle_mark_hits_its_leaf_iff
#print axioms native_bishop_S3_Hofer76_true_characteristic_leaf_assignments_iff_parameter_zero
#print axioms native_bishop_S3_actual_normalizing_undo_restores_Hofer76_characteristic_marks
end CannasHarness.Smooth.Ch11HoferNativeBubble
