import CannasHarness.Chapter11HoferNativeStandardS3AffineCR
import CannasHarness.Chapter11HoferNativeBishopUnitDiskMobius

/-! The actual standard S3 affine projection is a common smooth
immersed and injective filling disk. Its origin is genuinely
characteristic-singular for the exact native standard form. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 18500000
set_option synthInstance.maxHeartbeats 1250000
noncomputable section
open Set Function Metric Topology Manifold Bundle
open scoped ContDiff Manifold RealInnerProductSpace
namespace CannasHarness.Smooth.Ch11HoferNativeBubble
open Ch11ActualStandardS3Radial Ch11HoferNativeStandardS3 Ch11HoferNativeSphereTangentLift
open Ch11HoferEnergy Ch11HoferNativeDisk
local notation "P" => CylinderModel
local notation "S" => NativeWeinsteinS3
local notation "IP" => 𝓘(ℝ,P)
local notation "IS" => 𝓘(ℝ,E₃)
local notation "IA" => 𝓘(ℝ,E₄)
local notation "iota" => nativeHoferS3PlaneProjection
local notation "B" => nativeHoferS3PlaneB
local notation "U" => nativeHoferS3PlaneAmbient
local notation "l" => nativeHoferS3PlaneScale
local notation "alpha" => actualWeinsteinStandardAlphaS3

theorem native_bishop_standard_S3_ambient_observation_is_smooth_embedding :
    let j := (Subtype.val : S→E₄)
    ContMDiff IS IA ∞ j ∧ IsEmbedding j ∧ ∀ p,Injective (mfderiv IS IA j p) :=
  ⟨contMDiff_coe_sphere (n:=3),IsEmbedding.subtypeVal,mfderiv_coe_sphere_injective (n:=3)⟩

theorem native_bishop_standard_S3_affine_filling_injective : Injective iota := by
  intro x y h
  have hh : U x=U y := congrArg (Subtype.val : S→E₄) h
  have h0 := congrArg (fun v : E₄=>v 0) hh
  have h1 := congrArg (fun v : E₄=>v 1) hh
  have h2 := congrArg (fun v : E₄=>v 2) hh
  obtain ⟨hX0,hX1,hX2,_⟩ := native_hofer_S3_plane_ambient_coordinates x
  obtain ⟨hY0,hY1,hY2,_⟩ := native_hofer_S3_plane_ambient_coordinates y
  change U x 0=U y 0 at h0
  change U x 1=U y 1 at h1
  change U x 2=U y 2 at h2
  rw [hX2,hY2] at h2
  rw [hX0,hY0,←h2] at h0
  rw [hX1,hY1,←h2] at h1
  exact Prod.ext (mul_left_cancel₀ (native_hofer_S3_plane_scale_pos x).ne' h0)
    (mul_left_cancel₀ (native_hofer_S3_plane_scale_pos x).ne' h1)

private theorem native_bishop_standard_S3_linear_three_coordinates (v : P) :
    nativeHoferS3PlaneLinear v 0=v.1 ∧ nativeHoferS3PlaneLinear v 1=v.2 ∧
    nativeHoferS3PlaneLinear v 2=0 := by
  have h (i : Fin 4) :
      nativeHoferS3PlaneLinear v i=v.1*nativeHoferS3Basis 0 i+v.2*nativeHoferS3Basis 1 i := rfl
  refine ⟨?_,?_,?_⟩ <;> rw [h] <;> norm_num [nativeHoferS3Basis,PiLp.single_apply,Fin.ext_iff]

theorem native_bishop_standard_S3_affine_filling_immersive (z : P) :
    Injective (mfderiv IP IS iota z) := by
  let D := mfderiv IP IS iota z
  have hNull : ∀ v : P,D v=0→v=0 := by
    intro v hv
    let q := (z.1*v.1+z.2*v.2)/B z
    have hh := native_hofer_S3_plane_push_derivative z v
    change (nativeHoferSpherePush (n:=3) (iota z)) (D v)=l z • nativeHoferS3PlaneLinear v-q • U z at hh
    rw [hv,map_zero] at hh
    obtain ⟨hL0,hL1,hL2⟩ := native_bishop_standard_S3_linear_three_coordinates v
    obtain ⟨_,_,hU2,_⟩ := native_hofer_S3_plane_ambient_coordinates z
    have h2 := congrArg (fun y : E₄=>y 2) hh
    change (0:ℝ)=l z*(nativeHoferS3PlaneLinear v 2)-q*(U z 2) at h2
    rw [hL2,hU2,mul_zero,zero_sub] at h2
    have hz := (native_hofer_S3_plane_scale_pos z).ne'
    have hq : q=0 := (mul_eq_zero.mp (by linarith only [h2] : q*l z=0)).resolve_right hz
    rw [hq,zero_smul,sub_zero] at hh
    have h0 := congrArg (fun y : E₄=>y 0) hh
    have h1 := congrArg (fun y : E₄=>y 1) hh
    change (0:ℝ)=l z*(nativeHoferS3PlaneLinear v 0) at h0
    change (0:ℝ)=l z*(nativeHoferS3PlaneLinear v 1) at h1
    rw [hL0] at h0
    rw [hL1] at h1
    exact Prod.ext ((mul_eq_zero.mp h0.symm).resolve_left hz)
      ((mul_eq_zero.mp h1.symm).resolve_left hz)
  intro v w he
  exact sub_eq_zero.mp (hNull (v-w) (by rw [map_sub,he,sub_self]))

theorem native_bishop_standard_S3_affine_filling_origin_actual_characteristic :
    ∀ v : P,Form.eval₁ alpha (iota 0) (mfderiv IP IS iota 0 v)=0 := by
  let D := mfderiv IP IS iota 0
  let C : E₃→L[ℝ]ℝ := (ContinuousAlternatingMap.ofSubsingleton ℝ E₃ ℝ (0:Fin 1)).symm (alpha (iota 0))
  have hC (v : E₃) : C v=Form.eval₁ alpha (iota 0) v := by
    change (alpha (iota 0)) (fun _=>v)=(alpha (iota 0)) (![v] : Fin 1→E₃)
    congr 1
    funext i
    fin_cases i
    rfl
  obtain ⟨hS,hT⟩ := native_hofer_S3_affine_alpha_columns (0:P)
  have hDS : C (D domainS)=0 := by rw [hC,hS]; simp
  have hDT : C (D domainT)=0 := by rw [hC,hT]; simp
  intro v
  have hV : v=v.1 • domainS+v.2 • domainT := by ext <;> simp [domainS,domainT]
  rw [←hC]
  change C (D v)=0
  conv_lhs => rw [hV]
  simp only [map_add,map_smul,smul_eq_mul,hDS,hDT,mul_zero,add_zero]

theorem native_bishop_standard_S3_common_compact_filling_embedded :
    IsEmbedding (fun z : nativeHoferRoundClosedDisk 1=>iota z.val) := by
  letI : CompactSpace (nativeHoferRoundClosedDisk 1) :=
    isCompact_iff_compactSpace.mp (native_hofer_round_closed_disk_isCompact zero_le_one)
  exact (Continuous.isClosedEmbedding
    (native_hofer_S3_plane_projection_smooth.continuous.comp continuous_subtype_val)
    (native_bishop_standard_S3_affine_filling_injective.comp Subtype.val_injective)).isEmbedding

#print axioms native_bishop_standard_S3_ambient_observation_is_smooth_embedding
#print axioms native_bishop_standard_S3_affine_filling_immersive
#print axioms native_bishop_standard_S3_affine_filling_origin_actual_characteristic
#print axioms native_bishop_standard_S3_common_compact_filling_embedded
end CannasHarness.Smooth.Ch11HoferNativeBubble
