import CannasHarness.Chapter11HoferNativeStandardS3AffineCR
import CannasHarness.Chapter11HoferNativeLogPolarCutoffNaturality

/-! Exact action of every weighted genuine circular row, with the
original contact scale and the positive full-turn orientation. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 8400000
set_option synthInstance.maxHeartbeats 500000
noncomputable section
open Set Metric Filter Function Manifold MeasureTheory
open scoped ContDiff Manifold Topology
namespace CannasHarness.Smooth.Ch11HoferNativeStandardS3
open Ch11ActualStandardS3Radial Ch11HoferEnergy
local notation "P" => CylinderModel
local notation "S" => NativeWeinsteinS3
local notation "IS" => 𝓘(ℝ,E₃)
local notation "IP" => 𝓘(ℝ,P)
local notation "α₀" => actualWeinsteinStandardAlphaS3
local notation "R₀" => nativeHoferStandardS3Reeb
local notation "J" => nativeHoferStandardS3J
local notation "F" => nativeHoferStandardS3AffineCRPlane
local notation "a" => nativeHoferS3PlaneHeight
local notation "B" => nativeHoferS3PlaneB
local notation "χ" => nativeHoferLogPolar
local notation "k" => nativeHoferTurn

def nativeHoferS3LogProjection : P→S := nativeHoferS3PlaneProjection∘χ
def nativeHoferS3LogHeight : P→ℝ := a∘χ
local notation "uχ" => nativeHoferS3LogProjection
local notation "aχ" => nativeHoferS3LogHeight

def nativeHoferS3LogRadius (s : ℝ) : ℝ := Real.exp (k*s)
local notation "r" => nativeHoferS3LogRadius

def nativeHoferS3LogRowWeight (s : ℝ) : ℝ := Real.pi*(r s^2/(r s^2+1))
local notation "w" => nativeHoferS3LogRowWeight

theorem native_hofer_S3_log_projection_smooth : ContMDiff IP IS ∞ uχ :=
  native_hofer_S3_plane_projection_smooth.comp native_hofer_log_polar_smooth.contMDiff

theorem native_hofer_S3_log_height_smooth : ContDiff ℝ ∞ aχ :=
  native_hofer_S3_plane_height_smooth.comp native_hofer_log_polar_smooth

theorem native_hofer_S3_log_CR (z : P) : CylindricalCRAt α₀ R₀ (J (uχ z)) uχ aχ z :=
  actual_native_whole_plane_log_polar_equations α₀ R₀ native_hofer_S3_standard_is_normalized_Reeb
    J native_hofer_S3_J_square F z

theorem native_hofer_S3_log_radial_sq (s t : ℝ) :
    (χ (s,t)).1^2+(χ (s,t)).2^2=r s^2 := by
  let θ := k*t-Real.pi
  change (r s*Real.cos θ)^2+(r s*Real.sin θ)^2=r s^2
  calc
    _=r s^2*(Real.cos θ^2+Real.sin θ^2) := by ring
    _=_ := by rw [Real.cos_sq_add_sin_sq,mul_one]

theorem native_hofer_S3_log_B (s t : ℝ) : B (χ (s,t))=r s^2+1 := by
  unfold nativeHoferS3PlaneB
  rw [native_hofer_S3_log_radial_sq]

theorem native_hofer_S3_log_height_eval (s t : ℝ) : aχ (s,t)=(1/4:ℝ)*Real.log (r s^2+1) := by
  change (1/4:ℝ)*Real.log (B (χ (s,t)))=_
  rw [native_hofer_S3_log_B]

theorem native_hofer_S3_log_height_radial_derivative (s t : ℝ) :
    fderiv ℝ aχ (s,t) domainS=w s := by
  have hDA := (actual_native_whole_plane_log_polar_derivatives α₀ R₀ (fun p v=>J p v) F (s,t)).2
  change fderiv ℝ aχ (s,t)=(fderiv ℝ a (χ (s,t))).comp (nativeHoferLogPolarDerivative (s,t)) at hDA
  rw [hDA,ContinuousLinearMap.comp_apply,(native_hofer_log_polar_columns (s,t)).1,
    native_hofer_S3_plane_height_derivative,native_hofer_S3_log_B]
  change (((χ (s,t)).1*(k*(χ (s,t)).1))+((χ (s,t)).2*(k*(χ (s,t)).2))) /
    (2*(r s^2+1))=w s
  have hfactor :
      (χ (s,t)).1*(k*(χ (s,t)).1)+(χ (s,t)).2*(k*(χ (s,t)).2)=
        k*((χ (s,t)).1^2+(χ (s,t)).2^2) := by ring
  rw [hfactor,native_hofer_S3_log_radial_sq,nativeHoferS3LogRowWeight,nativeHoferTurn]
  rw [mul_assoc,mul_div_mul_left _ _ (by norm_num : (2:ℝ)≠0),mul_div_assoc]

theorem native_hofer_S3_log_weighted_flux (φ : ℝ→ℝ) (s : ℝ) :
    nativeCutoffEndFlux α₀ uχ aχ φ s = φ (aχ (s,0))*w s := by
  unfold nativeCutoffEndFlux
  calc
    _ = ∫ t in (0:ℝ)..1, φ (aχ (s,0))*w s := by
      apply intervalIntegral.integral_congr
      intro t _
      change nativePlaneCoefficient (actualCutoffPullback α₀ uχ aχ φ) domainT (s,t)=_
      rw [actual_cutoff_plane_coefficient_eval α₀ uχ aχ φ (s,t) domainT,←(native_hofer_S3_log_CR (s,t)).real_s,
        native_hofer_S3_log_height_radial_derivative,
        native_hofer_S3_log_height_eval s t,native_hofer_S3_log_height_eval s 0]
    _ = _ := by simp

theorem native_hofer_S3_log_row_weight_nonnegative (s : ℝ) : 0≤w s := by
  unfold nativeHoferS3LogRowWeight
  positivity

theorem native_hofer_S3_log_row_weight_upper (s : ℝ) : w s≤Real.pi := by
  unfold nativeHoferS3LogRowWeight
  have h : r s^2/(r s^2+1) ≤ 1 :=
    (div_le_iff₀ (by positivity)).2 (by nlinarith)
  exact (mul_le_mul_of_nonneg_left h Real.pi_pos.le).trans_eq (mul_one _)

theorem native_hofer_S3_log_cutoff_flux_bounds (c : AdmissibleHoferCutoff) (s : ℝ) :
    0≤nativeCutoffEndFlux α₀ uχ aχ c.toFun s ∧
      nativeCutoffEndFlux α₀ uχ aχ c.toFun s≤Real.pi := by
  rw [native_hofer_S3_log_weighted_flux]
  refine ⟨mul_nonneg (c.lower _) (native_hofer_S3_log_row_weight_nonnegative _),?_⟩
  exact (mul_le_mul_of_nonneg_right (c.upper _) (native_hofer_S3_log_row_weight_nonnegative _)).trans
    ((one_mul _).le.trans (native_hofer_S3_log_row_weight_upper _))

#print axioms native_hofer_S3_log_height_radial_derivative
#print axioms native_hofer_S3_log_weighted_flux
#print axioms native_hofer_S3_log_cutoff_flux_bounds
end CannasHarness.Smooth.Ch11HoferNativeStandardS3
