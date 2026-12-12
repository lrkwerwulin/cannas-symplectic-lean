import CannasHarness.Chapter11HoferNativeSphereTangentLift
import CannasHarness.Chapter11ActualStandardS3Radial
import CannasHarness.Chapter11HoferNativeWholePlaneLogPolarMap
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-! The exact smooth affine complex line after radial normalization
onto the actual sphere, and its native first derivative. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 9000000
set_option synthInstance.maxHeartbeats 480000
noncomputable section
open Set Metric Filter Function Manifold Bundle
open scoped ContDiff Manifold RealInnerProductSpace ENNReal
namespace CannasHarness.Smooth.Ch11HoferNativeStandardS3
open Ch11ActualStandardS3Radial Ch11HoferNativeSphereTangentLift Ch11HoferEnergy
local notation "P" => CylinderModel
local notation "S" => NativeWeinsteinS3
local notation "IP" => 𝓘(ℝ,P)
local notation "IS" => 𝓘(ℝ,E₃)
local notation "IA" => 𝓘(ℝ,E₄)
local notation "D" => nativeHoferSpherePush (n:=3)

def nativeHoferS3Basis (i : Fin 4) : E₄ := EuclideanSpace.single i 1
local notation "e" => nativeHoferS3Basis
local notation "fx" => ContinuousLinearMap.fst ℝ ℝ ℝ
local notation "fy" => ContinuousLinearMap.snd ℝ ℝ ℝ

def nativeHoferS3PlaneLinear : P→L[ℝ]E₄ :=
  ContinuousLinearMap.smulRight fx (e 0)+ContinuousLinearMap.smulRight fy (e 1)

def nativeHoferS3PlaneAffine (z : P) : E₄ := nativeHoferS3PlaneLinear z+e 2
def nativeHoferS3PlaneB (z : P) : ℝ := z.1^2+z.2^2+1
def nativeHoferS3PlaneScale (z : P) : ℝ := (Real.sqrt (nativeHoferS3PlaneB z))⁻¹
def nativeHoferS3PlaneHeight (z : P) : ℝ := (1/4:ℝ)*Real.log (nativeHoferS3PlaneB z)
def nativeHoferS3PlaneAmbient (z : P) : E₄ := nativeHoferS3PlaneScale z • nativeHoferS3PlaneAffine z
local notation "B" => nativeHoferS3PlaneB
local notation "l" => nativeHoferS3PlaneScale
local notation "X" => nativeHoferS3PlaneAffine
local notation "U" => nativeHoferS3PlaneAmbient

theorem native_hofer_S3_plane_B_pos (z : P) : 0 < B z := by
  unfold nativeHoferS3PlaneB
  positivity

theorem native_hofer_S3_plane_scale_pos (z : P) : 0 < l z :=
  inv_pos.mpr (Real.sqrt_pos.2 (native_hofer_S3_plane_B_pos z))

theorem native_hofer_S3_plane_scale_sq (z : P) : l z ^ 2 = (B z)⁻¹ := by
  rw [nativeHoferS3PlaneScale,inv_pow,Real.sq_sqrt (native_hofer_S3_plane_B_pos z).le]

theorem native_hofer_S3_plane_affine_coordinates (z : P) :
    X z 0=z.1 ∧ X z 1=z.2 ∧ X z 2=1 ∧ X z 3=0 := by
  have h (i : Fin 4) : X z i=z.1*(e 0) i+z.2*(e 1) i+(e 2) i := rfl
  refine ⟨?_,?_,?_,?_⟩ <;> rw [h] <;> norm_num [nativeHoferS3Basis,PiLp.single_apply,Fin.ext_iff]

theorem native_hofer_S3_plane_ambient_coordinates (z : P) :
    U z 0=l z*z.1 ∧ U z 1=l z*z.2 ∧ U z 2=l z ∧ U z 3=0 := by
  obtain ⟨h0,h1,h2,h3⟩ := native_hofer_S3_plane_affine_coordinates z
  change l z*X z 0=l z*z.1 ∧ l z*X z 1=l z*z.2 ∧ l z*X z 2=l z ∧ l z*X z 3=0
  rw [h0,h1,h2,h3,mul_one,mul_zero]
  exact ⟨rfl,rfl,rfl,rfl⟩

theorem native_hofer_S3_plane_affine_norm (z : P) : ‖X z‖=Real.sqrt (B z) := by
  have hsq : ‖X z‖^2=B z := by
    simp only [←real_inner_self_eq_norm_sq,PiLp.inner_apply,Fin.sum_univ_four,Real.inner_apply]
    obtain ⟨h0,h1,h2,h3⟩ := native_hofer_S3_plane_affine_coordinates z
    rw [h0,h1,h2,h3]
    unfold nativeHoferS3PlaneB
    ring
  rw [←hsq,Real.sqrt_sq (norm_nonneg _)]

theorem native_hofer_S3_plane_ambient_mem (z : P) : U z ∈ Metric.sphere (0:E₄) 1 := by
  rw [mem_sphere_zero_iff_norm,nativeHoferS3PlaneAmbient,norm_smul,Real.norm_eq_abs,
    abs_of_pos (native_hofer_S3_plane_scale_pos z),native_hofer_S3_plane_affine_norm,nativeHoferS3PlaneScale]
  exact inv_mul_cancel₀ (Real.sqrt_pos.2 (native_hofer_S3_plane_B_pos z)).ne'

def nativeHoferS3PlaneProjection : P→S := Set.codRestrict U _ native_hofer_S3_plane_ambient_mem

private theorem native_hofer_S3_plane_B_smooth : ContDiff ℝ ∞ B :=
  (((contDiff_fst : ContDiff ℝ ∞ (Prod.fst : P→ℝ)).pow 2).add
    ((contDiff_snd : ContDiff ℝ ∞ (Prod.snd : P→ℝ)).pow 2)).add contDiff_const

theorem native_hofer_S3_plane_height_smooth : ContDiff ℝ ∞ nativeHoferS3PlaneHeight :=
  contDiff_const.mul (native_hofer_S3_plane_B_smooth.log (fun q=>(native_hofer_S3_plane_B_pos q).ne'))

theorem native_hofer_S3_plane_scale_smooth : ContDiff ℝ ∞ l :=
  (native_hofer_S3_plane_B_smooth.sqrt (fun q=>(native_hofer_S3_plane_B_pos q).ne')).inv
    (fun q=>(Real.sqrt_pos.2 (native_hofer_S3_plane_B_pos q)).ne')

theorem native_hofer_S3_plane_ambient_smooth : ContDiff ℝ ∞ U :=
  native_hofer_S3_plane_scale_smooth.smul (nativeHoferS3PlaneLinear.contDiff.add contDiff_const)

theorem native_hofer_S3_plane_projection_smooth : ContMDiff IP IS ∞ nativeHoferS3PlaneProjection :=
  native_hofer_S3_plane_ambient_smooth.contMDiff.codRestrict_sphere _

def nativeHoferS3PlaneQ (z : P) : P→L[ℝ]ℝ := z.1 • fx+z.2 • fy
local notation "Q" => nativeHoferS3PlaneQ

theorem native_hofer_S3_plane_Q_eval (z v : P) : Q z v=z.1*v.1+z.2*v.2 := rfl

private theorem native_hofer_S3_plane_B_hasFDerivAt (z : P) :
    HasFDerivAt B ((2:ℝ) • Q z) z := by
  have hx : HasFDerivAt (Prod.fst : P→ℝ) fx z := hasFDerivAt_fst
  have hy : HasFDerivAt (Prod.snd : P→ℝ) fy z := hasFDerivAt_snd
  have h := (((hx.mul hx).add (hy.mul hy)).add_const (1:ℝ))
  have h0 : B=(fun q : P=>q.1*q.1+q.2*q.2+1) := by
    funext q
    simp [nativeHoferS3PlaneB,pow_two]
  have h1 : ((2:ℝ) • Q z : P→L[ℝ]ℝ) =
      z.1 • fx+z.1 • fx+(z.2 • fy+z.2 • fy) := by
    apply ContinuousLinearMap.ext
    intro v
    simp only [smul_apply,smul_eq_mul,add_apply,native_hofer_S3_plane_Q_eval]
    change 2*(z.1*v.1+z.2*v.2)=z.1*v.1+z.1*v.1+(z.2*v.2+z.2*v.2)
    ring
  rw [h0,h1]
  exact h

theorem native_hofer_S3_plane_height_derivative (z v : P) :
    fderiv ℝ nativeHoferS3PlaneHeight z v=(z.1*v.1+z.2*v.2)/(2*B z) := by
  have h := ((native_hofer_S3_plane_B_hasFDerivAt z).log (native_hofer_S3_plane_B_pos z).ne').const_smul (1/4:ℝ)
  change HasFDerivAt nativeHoferS3PlaneHeight _ z at h
  rw [h.fderiv]
  simp only [smul_apply,smul_eq_mul,native_hofer_S3_plane_Q_eval]
  ring

private theorem native_hofer_S3_plane_scale_hasFDerivAt (z : P) :
    HasFDerivAt l ((-(l z/B z)) • Q z) z := by
  have hB := native_hofer_S3_plane_B_pos z
  have hs : 0<Real.sqrt (B z) := Real.sqrt_pos.2 hB
  have h := (hasDerivAt_inv hs.ne').comp_hasFDerivAt z ((native_hofer_S3_plane_B_hasFDerivAt z).sqrt hB.ne')
  change HasFDerivAt l _ z at h
  have hD : ((-(l z/B z)) • Q z : P→L[ℝ]ℝ)=
      (-(Real.sqrt (B z)^2)⁻¹) • ((1/(2*Real.sqrt (B z))) • ((2:ℝ) • Q z)) := by
    apply ContinuousLinearMap.ext
    intro v
    simp only [smul_apply,smul_eq_mul,nativeHoferS3PlaneScale,Real.sq_sqrt hB.le]
    field_simp
  rw [hD]
  exact h

private theorem native_hofer_S3_plane_ambient_hasFDerivAt (z : P) :
    HasFDerivAt U
      (l z • nativeHoferS3PlaneLinear+ (-(l z/B z) • Q z).smulRight (X z)) z :=
  (native_hofer_S3_plane_scale_hasFDerivAt z).smul
    (nativeHoferS3PlaneLinear.hasFDerivAt.add_const _)

theorem native_hofer_S3_plane_push_derivative (z v : P) :
    D (nativeHoferS3PlaneProjection z) (mfderiv IP IS nativeHoferS3PlaneProjection z v)=
      l z • nativeHoferS3PlaneLinear v -
        ((z.1*v.1+z.2*v.2)/B z) • U z := by
  let i : S→E₄ := Subtype.val
  let u := nativeHoferS3PlaneProjection
  have hi : ContMDiff IS IA ∞ i := contMDiff_coe_sphere (n:=3)
  have h := mfderiv_comp z (hi.mdifferentiableAt (by simp))
    (native_hofer_S3_plane_projection_smooth.mdifferentiableAt (by simp))
  change mfderiv IP IA U z=(D (u z)).comp (mfderiv IP IS u z) at h
  rw [mfderiv_eq_fderiv,(native_hofer_S3_plane_ambient_hasFDerivAt z).fderiv] at h
  have hv := congrArg (fun f : P→L[ℝ]E₄=>f v) h
  change _=D (u z) (mfderiv IP IS u z v) at hv
  rw [←hv]
  simp only [add_apply,smul_apply,
    ContinuousLinearMap.smulRight_apply,native_hofer_S3_plane_Q_eval]
  rw [nativeHoferS3PlaneAmbient,smul_smul,sub_eq_add_neg,<-neg_smul]
  congr 2
  ring

theorem native_hofer_S3_plane_coordinate_columns (z : P) :
    D (nativeHoferS3PlaneProjection z) (mfderiv IP IS nativeHoferS3PlaneProjection z domainS)=
      l z • e 0 - (z.1/B z) • U z ∧
    D (nativeHoferS3PlaneProjection z) (mfderiv IP IS nativeHoferS3PlaneProjection z domainT)=
      l z • e 1 - (z.2/B z) • U z := by
  have h0 : nativeHoferS3PlaneLinear domainS=e 0 := by
    change (1:ℝ) • e 0 + (0:ℝ) • e 1=e 0
    simp
  have h1 : nativeHoferS3PlaneLinear domainT=e 1 := by
    change (0:ℝ) • e 0 + (1:ℝ) • e 1=e 1
    simp
  rw [native_hofer_S3_plane_push_derivative,native_hofer_S3_plane_push_derivative,h0,h1]
  simp [domainS,domainT]

#print axioms native_hofer_S3_plane_projection_smooth
#print axioms native_hofer_S3_plane_height_derivative
#print axioms native_hofer_S3_plane_push_derivative
end CannasHarness.Smooth.Ch11HoferNativeStandardS3
