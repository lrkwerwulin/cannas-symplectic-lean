import CannasHarness.Chapter11HoferNativeCayleyOriginalCenterInverse

/-! The normalized real Cayley derivative at the actual inverse
point has an explicit inverse of norm at most eight. Hence original
normalization gives a nonzero operator on the genuine pulled-back map,
also for the actual reflected map at that interior preimage. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 13500000
noncomputable section
open Set Metric Filter Function Complex
open scoped Topology ContDiff
namespace CannasHarness.Smooth.Ch11HoferNativeBoundary
open Ch11HoferEnergy Ch11HoferNativeDisk Ch11HoferNativeBubble
local notation "P" => CylinderModel
local notation "W" => P×P
local notation "CE" => Complex.equivRealProdCLM

theorem native_Cayley_multiplier_comp_inverse (η : ℂ) (hη : η≠0) :
    (nativeCayleyProdMultiplier η).comp (nativeCayleyProdMultiplier η⁻¹)=ContinuousLinearMap.id ℝ P := by
  apply ContinuousLinearMap.ext
  intro z
  change nativeCayleyProdMultiplier η (nativeCayleyProdMultiplier η⁻¹ z)=z
  rw [native_cayley_prod_multiplier_apply,native_cayley_prod_multiplier_apply,
    Complex.equivRealProdCLM.symm_apply_apply,mul_assoc,inv_mul_cancel₀ hη,mul_one,
    Complex.equivRealProdCLM.apply_symm_apply]

theorem native_Cayley_multiplier_real_scalar (c : ℝ) (η : ℂ) :
    nativeCayleyProdMultiplier ((c:ℂ)*η)=c •nativeCayleyProdMultiplier η := by
  apply ContinuousLinearMap.ext
  intro z
  rw [smul_apply,native_cayley_prod_multiplier_apply,native_cayley_prod_multiplier_apply,
    ←Complex.equivRealProdCLM.map_smul,Complex.real_smul]
  congr 1
  ring

theorem actual_native_Cayley_inverse_center_normalized_operator
    {r ρ : ℝ} (hr : 0<r) (hρ : 0<ρ) (b : P) (hb : b∈nativeHoferRoundDisk r) :
    let z := nativeCayleyOriginalCenterPoint r ρ b
    let q := nativeCayleyRadialDir b
    let k := nativeCayleyCenterEndFactor r ρ b
    let η := q*(k:ℂ)^2
    let L := nativeCayleyProdMultiplier η
    let Li := nativeCayleyProdMultiplier η⁻¹
    fderiv ℝ (nativeCayleyDiskChart r ρ q) z=ρ • L ∧
      L.comp Li=ContinuousLinearMap.id ℝ P ∧ ‖Li‖≤8 := by
  let z := nativeCayleyOriginalCenterPoint r ρ b
  let q := nativeCayleyRadialDir b
  let k := nativeCayleyCenterEndFactor r ρ b
  let η := q*(k:ℂ)^2
  let L := nativeCayleyProdMultiplier η
  let Li := nativeCayleyProdMultiplier η⁻¹
  obtain ⟨hz,_,_,_,hCoeff⟩ := actual_native_Cayley_original_center_inverse hr hρ b hb
  obtain ⟨_,_,hK,_⟩ := native_Cayley_original_center_factors hr hρ b hb
  have hk : 0<k := (show 0<(1/2:ℝ) by norm_num).trans_le hK
  have hK₂ : (1/4:ℝ)≤k^2 := by
    nlinarith [mul_nonneg (sub_nonneg.mpr hK) (add_nonneg hk.le (show 0≤(1/2:ℝ) by norm_num))]
  have hNorm : ‖η‖=k^2 := by
    dsimp only [η,q]
    rw [norm_mul,native_cayley_radial_dir_unit,norm_pow,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hk,one_mul]
  have hη : η≠0 := norm_pos_iff.mp (hNorm.symm ▸ pow_pos hk 2)
  have hD : fderiv ℝ (nativeCayleyDiskChart r ρ q) z=ρ • L := by
    rw [(native_cayley_left_hasFDerivAt hr hρ q z hz.le).fderiv]
    rw [show nativeCayleyWorldDeriv r ρ q (Complex.equivRealProdCLM.symm z)=(ρ:ℂ)*η from hCoeff]
    exact native_Cayley_multiplier_real_scalar ρ η
  refine ⟨hD,native_Cayley_multiplier_comp_inverse η hη,?_⟩
  calc
    ‖Li‖≤2*‖η⁻¹‖ := native_hofer_Cayley_multiplier_norm_le _
    _=2/(k^2) := by rw [norm_inv,hNorm,div_eq_mul_inv]
    _≤8 := (div_le_iff₀ (pow_pos hk 2)).mpr (by linarith)

theorem actual_native_Cayley_reflected_gradient_lower_at_original_center
    {r ρ : ℝ} (hr : 0<r) (hρ : 0<ρ) (b : P) (hb : b∈nativeHoferRoundDisk r)
    (w : P→W) (hw : DifferentiableAt ℝ w b) (hNormalized : ρ*‖fderiv ℝ w b‖=1) :
    let z := nativeCayleyOriginalCenterPoint r ρ b
    let T := nativeCayleyDiskChart r ρ (nativeCayleyRadialDir b)
    (1/8:ℝ)≤‖fderiv ℝ (nativeHoferEvenOddExtension (w∘T)) z‖ := by
  let z := nativeCayleyOriginalCenterPoint r ρ b
  let q := nativeCayleyRadialDir b
  let k := nativeCayleyCenterEndFactor r ρ b
  let η := q*(k:ℂ)^2
  let L := nativeCayleyProdMultiplier η
  let Li := nativeCayleyProdMultiplier η⁻¹
  let T := nativeCayleyDiskChart r ρ q
  let A := ρ • fderiv ℝ w b
  let v := w∘T
  let f := nativeHoferEvenOddExtension v
  obtain ⟨hz,_,hT,_,_⟩ := actual_native_Cayley_original_center_inverse hr hρ b hb
  have hT' : T z=b := hT
  obtain ⟨hDT,hInv,hBound⟩ := actual_native_Cayley_inverse_center_normalized_operator hr hρ b hb
  have hw' : DifferentiableAt ℝ w (T z) := hT'.symm ▸ hw
  have hDT' : fderiv ℝ T z=ρ • L := hDT
  have hDiffT : DifferentiableAt ℝ T z := (native_cayley_left_hasFDerivAt hr hρ q z hz.le).differentiableAt
  have hChain : HasFDerivAt v (A.comp L) z := by
    have hF := hw'.hasFDerivAt.comp z hDiffT.hasFDerivAt
    have he : (fderiv ℝ w (T z)).comp (fderiv ℝ T z)=A.comp L := by
      rw [hT',hDT']
      apply ContinuousLinearMap.ext
      intro y
      simp [A]
    exact he ▸ hF
  have hLeft : ∀ᶠ x in 𝓝 z,x∈nativeHoferCROpenLeft := native_hofer_CR_open_left_isOpen.mem_nhds hz
  have hEv : f =ᶠ[𝓝 z] v := hLeft.mono (fun x hx=>native_hofer_even_odd_left _ (show x∈nativeHoferCRClosedLeft from (show x.1<0 from hx).le))
  have hf : fderiv ℝ f z=A.comp L := (hChain.congr_of_eventuallyEq hEv).fderiv
  have hI : L.comp Li=ContinuousLinearMap.id ℝ P := hInv
  have hFc : (fderiv ℝ f z).comp Li=A := by
    rw [hf,ContinuousLinearMap.comp_assoc,hI,ContinuousLinearMap.comp_id]
  have hA : ‖A‖=1 := by rw [show A=ρ • fderiv ℝ w b from rfl,norm_smul,Real.norm_eq_abs,abs_of_pos hρ,hNormalized]
  have hLe : 1≤‖fderiv ℝ f z‖*8 := by
    calc
      1=‖(fderiv ℝ f z).comp Li‖ := by rw [hFc,hA]
      _≤‖fderiv ℝ f z‖*‖Li‖ := ContinuousLinearMap.opNorm_comp_le _ _
      _≤‖fderiv ℝ f z‖*8 := mul_le_mul_of_nonneg_left hBound (norm_nonneg _)
  change (1/8:ℝ)≤‖fderiv ℝ f z‖
  linarith

#print axioms native_Cayley_multiplier_comp_inverse
#print axioms native_Cayley_multiplier_real_scalar
#print axioms actual_native_Cayley_inverse_center_normalized_operator
#print axioms actual_native_Cayley_reflected_gradient_lower_at_original_center
end CannasHarness.Smooth.Ch11HoferNativeBoundary
