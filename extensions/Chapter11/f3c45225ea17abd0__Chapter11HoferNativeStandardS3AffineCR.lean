import CannasHarness.Chapter11HoferNativeStandardS3AffinePlane
import CannasHarness.Chapter11HoferNativeStandardS3Structures

/-! The actual exact Cartesian cylindrical CR equations for the
native standard contact form, not for aP rescaled substitute. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 9500000
set_option synthInstance.maxHeartbeats 480000
noncomputable section
open Set Metric Filter Function Manifold
open scoped ContDiff Manifold RealInnerProductSpace
namespace CannasHarness.Smooth.Ch11HoferNativeStandardS3
open Ch11ActualStandardS3Radial Ch11ViterboActualR4ComplexStructure
open Ch11HoferNativeSphereTangentLift Ch11HoferEnergy
local notation "P" => CylinderModel
local notation "S" => NativeWeinsteinS3
local notation "IS" => 𝓘(ℝ,E₃)
local notation "IP" => 𝓘(ℝ,P)
local notation "D" => nativeHoferSpherePush (n:=3)
local notation "α₀" => actualWeinsteinStandardAlphaS3
local notation "R₀" => nativeHoferStandardS3Reeb
local notation "J" => nativeHoferStandardS3J
local notation "J₀" => actualViterboStandardJ
local notation "e" => nativeHoferS3Basis
local notation "U" => nativeHoferS3PlaneAmbient
local notation "uP" => nativeHoferS3PlaneProjection
local notation "aP" => nativeHoferS3PlaneHeight
local notation "B" => nativeHoferS3PlaneB
local notation "l" => nativeHoferS3PlaneScale

private theorem standard_J_first_basis : J₀ (e 0)=e 1 := by
  obtain ⟨h0,h1,h2,h3⟩ := actual_viterbo_standard_J_coordinates (e 0)
  apply PiLp.ext
  intro i
  fin_cases i
  · change J₀ (e 0) 0=e 1 0
    rw [h0]
    norm_num [nativeHoferS3Basis,PiLp.single_apply,Fin.ext_iff]
  · change J₀ (e 0) 1=e 1 1
    rw [h1]
    norm_num [nativeHoferS3Basis,PiLp.single_apply,Fin.ext_iff]
  · change J₀ (e 0) 2=e 1 2
    rw [h2]
    norm_num [nativeHoferS3Basis,PiLp.single_apply,Fin.ext_iff]
  · change J₀ (e 0) 3=e 1 3
    rw [h3]
    norm_num [nativeHoferS3Basis,PiLp.single_apply,Fin.ext_iff]

private theorem inner_S3_basis_right (x : E₄) (i : Fin 4) : inner ℝ x (e i)=x i := by
  rw [nativeHoferS3Basis,EuclideanSpace.inner_single_right]
  simp

theorem native_hofer_S3_affine_alpha_columns (z : P) :
    Form.eval₁ α₀ (uP z) (mfderiv IP IS uP z domainS)= -z.2/(2*B z) ∧
    Form.eval₁ α₀ (uP z) (mfderiv IP IS uP z domainT)= z.1/(2*B z) := by
  obtain ⟨hS,hT⟩ := native_hofer_S3_plane_coordinate_columns z
  obtain ⟨hu0,hu1,_,_⟩ := native_hofer_S3_plane_ambient_coordinates z
  obtain ⟨hJ0,hJ1,_,_⟩ := actual_viterbo_standard_J_coordinates (U z)
  have hZ : inner ℝ (J₀ (U z)) (U z)=0 := by
    rw [real_inner_comm (U z) (J₀ (U z))]
    exact native_hofer_S3_standard_J_orthogonal _
  constructor
  · rw [native_hofer_S3_standard_alpha_eval,hS]
    change (1/2:ℝ)*inner ℝ (J₀ (U z)) (l z • e 0-(z.1/B z) • U z)=_
    rw [inner_sub_right,real_inner_smul_right,real_inner_smul_right,inner_S3_basis_right,hJ0,hu1,
      hZ,mul_zero,sub_zero]
    calc
      _ = -(l z ^ 2)*z.2/2 := by ring
      _ = _ := by rw [native_hofer_S3_plane_scale_sq]; ring
  · rw [native_hofer_S3_standard_alpha_eval,hT]
    change (1/2:ℝ)*inner ℝ (J₀ (U z)) (l z • e 1-(z.2/B z) • U z)=_
    rw [inner_sub_right,real_inner_smul_right,real_inner_smul_right,inner_S3_basis_right,hJ1,hu0,
      hZ,mul_zero,sub_zero]
    calc
      _ = l z ^ 2*z.1/2 := by ring
      _ = _ := by rw [native_hofer_S3_plane_scale_sq]; ring

theorem native_hofer_S3_affine_horizontal_columns (z : P) :
    D (uP z) (reebProjection α₀ R₀ (uP z) (mfderiv IP IS uP z domainS)) =
      l z • e 0 - (z.1/B z) • U z + (z.2/B z) • J₀ (U z) ∧
    D (uP z) (reebProjection α₀ R₀ (uP z) (mfderiv IP IS uP z domainT)) =
      l z • e 1 - (z.2/B z) • U z - (z.1/B z) • J₀ (U z) := by
  obtain ⟨hS,hT⟩ := native_hofer_S3_plane_coordinate_columns z
  obtain ⟨hαS,hαT⟩ := native_hofer_S3_affine_alpha_columns z
  have hsc (x : ℝ) : (x/(2*B z))*2=x/B z := by ring
  have hneg (x : ℝ) : (-x/(2*B z))*2= -(x/B z) := by ring
  constructor
  · rw [reebProjection_apply,map_sub,map_smul,hS,hαS,native_hofer_S3_reeb_push]
    change _-(-z.2/(2*B z)) • ((2:ℝ) • J₀ (U z))=_
    rw [smul_smul,hneg,neg_smul,sub_neg_eq_add]
  · rw [reebProjection_apply,map_sub,map_smul,hT,hαT,native_hofer_S3_reeb_push]
    change _-(z.1/(2*B z)) • ((2:ℝ) • J₀ (U z))=_
    rw [smul_smul,hsc]

theorem native_hofer_S3_affine_actual_CR (z : P) :
    CylindricalCRAt α₀ R₀ (J (uP z)) uP aP z := by
  obtain ⟨hαS,hαT⟩ := native_hofer_S3_affine_alpha_columns z
  constructor
  · rw [hαT,native_hofer_S3_plane_height_derivative]
    simp [domainS]
  · rw [hαS,native_hofer_S3_plane_height_derivative]
    simp [domainT,neg_div]
  · let H := fun v : P=>reebProjection α₀ R₀ (uP z) (mfderiv IP IS uP z v)
    change H domainT=J (uP z) (H domainS)
    apply mfderiv_coe_sphere_injective (n:=3) (uP z)
    change D (uP z) (H domainT)=D (uP z) (J (uP z) (H domainS))
    obtain ⟨hS,hT⟩ := native_hofer_S3_affine_horizontal_columns z
    have h0 : Form.eval₁ α₀ (uP z) (H domainS)=0 :=
      reebProjection_in_contact_plane α₀ R₀ native_hofer_S3_standard_is_normalized_Reeb (uP z)
        (mfderiv IP IS uP z domainS)
    change D (uP z) (H domainS)=_ at hS
    change D (uP z) (H domainT)=_ at hT
    rw [native_hofer_S3_J_push_of_horizontal (uP z) _ h0,hS,hT,map_add,map_sub,map_smul,
      map_smul,map_smul,standard_J_first_basis,actual_viterbo_standard_J_square,smul_neg]
    abel

def nativeHoferStandardS3AffineCRPlane : NativeWholePlaneCRMap α₀ R₀ (fun p v=>J p v) where
  u := uP
  a := aP
  smooth_u := native_hofer_S3_plane_projection_smooth
  smooth_a := native_hofer_S3_plane_height_smooth
  equations := native_hofer_S3_affine_actual_CR

theorem native_hofer_S3_affine_plane_nonconstant :
    ∃ x y : P,(nativeHoferStandardS3AffineCRPlane.a x,nativeHoferStandardS3AffineCRPlane.u x)≠
      (nativeHoferStandardS3AffineCRPlane.a y,nativeHoferStandardS3AffineCRPlane.u y) := by
  refine ⟨(0,0),(1,0),?_⟩
  intro h
  have h01 := congrArg Prod.fst h
  change (1/4:ℝ)*Real.log (B (0,0))=(1/4:ℝ)*Real.log (B (1,0)) at h01
  norm_num [nativeHoferS3PlaneB] at h01

#print axioms native_hofer_S3_affine_alpha_columns
#print axioms native_hofer_S3_affine_actual_CR
#print axioms nativeHoferStandardS3AffineCRPlane
#print axioms native_hofer_S3_affine_plane_nonconstant
end CannasHarness.Smooth.Ch11HoferNativeStandardS3
