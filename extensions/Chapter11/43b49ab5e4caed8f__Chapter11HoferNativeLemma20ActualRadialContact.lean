import CannasHarness.Chapter11HoferNativeLemma20ActualWindingOne
import CannasHarness.Chapter11HoferNativeCayleyRoundCoordinates

/-! The actual signed contact derivative of the fixed affine
S³ filling is exactly a positive multiple of the angular velocity
of the true punctured complex filling loop. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 24000000
set_option synthInstance.maxHeartbeats 1400000
noncomputable section
open Set Filter Function Manifold MeasureTheory
open scoped ContDiff Manifold Topology
namespace CannasHarness.Smooth.Ch11HoferNativeBubble
open Ch11ActualStandardS3Radial Ch11HoferNativeStandardS3 Ch11HoferEnergy
  Ch11HoferNativeDisk
local notation "P" => CylinderModel
local notation "S" => NativeWeinsteinS3
local notation "IP" => 𝓘(ℝ,P)
local notation "IR" => 𝓘(ℝ,ℝ)
local notation "IS" => 𝓘(ℝ,E₃)
local notation "ι" => nativeHoferS3PlaneProjection
local notation "α" => actualWeinsteinStandardAlphaS3
local notation "e" => Complex.equivRealProdCLM.symm
local notation "B" => nativeHoferS3PlaneB
local notation "k" => nativeHoferTurn

def nativeHoferRadialActualFillingPath (g : P→P) (r t : ℝ) : ℂ :=
  e (g (nativeHoferCircle r t))

def nativeHoferRadialActualFillingPathVelocity (g : P→P) (r t : ℝ) : ℂ :=
  e (fderiv ℝ g (nativeHoferCircle r t) (nativeHoferCircleVelocity r t))

theorem native_hofer_actual_round_boundary_filling_real_velocity
    {g : P→P} {V : Set P} (hV : IsOpen V) (hg : ContDiffOn ℝ ∞ g V)
    {r t : ℝ} (ht : nativeHoferCircle r t∈V) :
    HasDerivAt (g∘nativeHoferCircle r) (fderiv ℝ g (nativeHoferCircle r t) (nativeHoferCircleVelocity r t)) t :=
  (((hg _ ht).contDiffAt (hV.mem_nhds ht)).differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt t
    (native_hofer_circle_velocity_hasDerivAt r t)

theorem native_hofer_radial_actual_complex_filling_velocity
    {g : P→P} {V : Set P} (hV : IsOpen V) (hg : ContDiffOn ℝ ∞ g V)
    {r t : ℝ} (ht : nativeHoferCircle r t∈V) :
    HasDerivAt (nativeHoferRadialActualFillingPath g r)
      (nativeHoferRadialActualFillingPathVelocity g r t) t :=
  (e).toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt t
    (native_hofer_actual_round_boundary_filling_real_velocity hV hg ht)

theorem native_hofer_radial_actual_complex_filling_velocity_continuous
    {g : P→P} {V : Set P} (hV : IsOpen V) (hg : ContDiffOn ℝ ∞ g V)
    {r : ℝ} (hC : ∀ t,nativeHoferCircle r t∈V) :
    Continuous (nativeHoferRadialActualFillingPathVelocity g r) := by
  have hDiff : ContinuousOn (fderiv ℝ g) V :=
    hg.continuousOn_fderiv_of_isOpen hV (WithTop.coe_le_coe.mpr (le_top : (1:ℕ∞)≤⊤))
  have hC' : Continuous (nativeHoferCircle r) := native_hofer_circle_smooth.continuous.comp (continuous_const.prodMk continuous_id)
  have hD : Continuous (fun t=>fderiv ℝ g (nativeHoferCircle r t)) :=
    continuousOn_univ.mp (hDiff.comp hC'.continuousOn (fun t _=>hC t))
  have hv : Continuous (nativeHoferCircleVelocity r) :=
    native_hofer_circle_velocity_continuous.comp (continuous_const.prodMk continuous_id)
  exact (e).continuous.comp (hD.clm_apply hv)

theorem native_hofer_S3_actual_radial_log_derivative_exact (z v : P) :
    (e v/e z).im=(z.1*v.2-z.2*v.1)/nativeHoferRadiusSq z := by
  rw [Complex.div_im,Complex.normSq_apply]
  change v.2*z.1/(z.1*z.1+z.2*z.2)-v.1*z.2/(z.1*z.1+z.2*z.2)=
    (z.1*v.2-z.2*v.1)/(z.1^2+z.2^2)
  rw [pow_two,pow_two,sub_div,mul_comm v.2 z.1,mul_comm v.1 z.2]

theorem native_hofer_S3_actual_positive_contact_gives_nonzero_positive_log_angle (z v : P)
    (hp : 0<Form.eval₁ α (ι z) (mfderiv IP IS ι z v)) :
    e z≠0 ∧ 0<(e v/e z).im := by
  rw [native_bishop_S3_affine_true_contact_covector_all_vectors] at hp
  have hDen : 0<2*B z := mul_pos (by norm_num) (native_hofer_S3_plane_B_pos z)
  have hDet : 0<z.1*v.2-z.2*v.1 := (div_pos_iff_of_pos_right hDen).mp hp
  have hz : z≠0 := by
    rintro rfl
    simp at hDet
  have hr : 0<nativeHoferRadiusSq z := by
    rw [native_round_radius_sq_of_prod]
    exact sq_pos_of_pos (norm_pos_iff.mpr (fun h=>hz ((e).injective (h.trans (map_zero _).symm))))
  exact ⟨fun h=>hz ((e).injective (h.trans (map_zero _).symm)),
    by rw [native_hofer_S3_actual_radial_log_derivative_exact]; exact div_pos hDet hr⟩

theorem native_hofer_S3_actual_radial_filling_loop_positive_angle
    {g : P→P} {V : Set P} (hV : IsOpen V) (hg : ContDiffOn ℝ ∞ g V)
    {r : ℝ} (hC : ∀ t,nativeHoferCircle r t∈V)
    (hp : ∀ t,0<Form.eval₁ α (ι (g (nativeHoferCircle r t)))
      (mfderiv IR IS (ι∘(g∘nativeHoferCircle r)) t (1:ℝ))) :
    (∀ t,nativeHoferRadialActualFillingPath g r t≠0) ∧
    ∀ t,0<(nativeHoferLoopLogDerivative (nativeHoferRadialActualFillingPath g r)
      (nativeHoferRadialActualFillingPathVelocity g r) t).im := by
  let c := nativeHoferCircle r
  have hPoint (t : ℝ) :
      e (g (c t))≠0 ∧ 0<(e (fderiv ℝ g (c t) (nativeHoferCircleVelocity r t))/e (g (c t))).im := by
    let v := fderiv ℝ g (c t) (nativeHoferCircleVelocity r t)
    have hG : HasDerivAt (g∘c) v t := native_hofer_actual_round_boundary_filling_real_velocity hV hg (hC t)
    have hGM : MDifferentiableAt IR IP (g∘c) t := hG.differentiableAt.mdifferentiableAt
    have hI : MDifferentiableAt IP IS ι ((g∘c) t) :=
      native_hofer_S3_plane_projection_smooth.contMDiffAt.mdifferentiableAt (by simp)
    have hS : (show P from mfderiv IR IP (g∘c) t (1:ℝ))=v := by
      rw [mfderiv_eq_fderiv]
      exact hG.deriv
    have hD : (show E₃ from mfderiv IR IS (ι∘(g∘c)) t (1:ℝ))=mfderiv IP IS ι (g (c t)) v := by
      exact (mfderiv_comp_apply t hI hGM (1:ℝ)).trans (congrArg (mfderiv IP IS ι (g (c t))) hS)
    apply native_hofer_S3_actual_positive_contact_gives_nonzero_positive_log_angle
    have h0 := hp t
    change 0<Form.eval₁ α (ι (g (c t))) (show E₃ from mfderiv IR IS (ι∘(g∘c)) t (1:ℝ)) at h0
    rw [hD] at h0
    exact h0
  exact ⟨fun t=>(hPoint t).1,fun t=>(hPoint t).2⟩

#print axioms native_hofer_actual_round_boundary_filling_real_velocity
#print axioms native_hofer_radial_actual_complex_filling_velocity
#print axioms native_hofer_radial_actual_complex_filling_velocity_continuous
#print axioms native_hofer_S3_actual_radial_log_derivative_exact
#print axioms native_hofer_S3_actual_positive_contact_gives_nonzero_positive_log_angle
#print axioms native_hofer_S3_actual_radial_filling_loop_positive_angle
end CannasHarness.Smooth.Ch11HoferNativeBubble
