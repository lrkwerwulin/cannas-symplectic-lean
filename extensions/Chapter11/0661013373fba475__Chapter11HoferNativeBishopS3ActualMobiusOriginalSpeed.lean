import CannasHarness.Chapter11HoferNativeBishopS3ConcreteMobiusRows
import CannasHarness.Chapter11HoferNativeBishopCompactActualObservedFillingInverse
import CannasHarness.Chapter11HoferNativeBishopFarAffineObservedBound

/-! Comparison of the literal original two-column gradient for the
already validated standard sphere rows with the true complex Möbius
multiplier. All metric comparisons occur on the actual fixed
compact filling and actual native observation. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 25000000
set_option synthInstance.maxHeartbeats 1450000
noncomputable section
open Set Filter Function Metric Topology Manifold Bundle Complex
open scoped ContDiff Manifold
namespace CannasHarness.Smooth.Ch11HoferNativeBubble
open Ch11ActualStandardS3Radial Ch11HoferNativeStandardS3 Ch11HoferNativeSphereTangentLift
open Ch11HoferEnergy Ch11HoferNativeDisk
local notation "P" => CylinderModel
local notation "S3" => NativeWeinsteinS3
local notation "IP" => 𝓘(ℝ,P)
local notation "IS" => 𝓘(ℝ,E₃)
local notation "IA" => 𝓘(ℝ,E₄)
local notation "F" => nativeBishopStandardS3ConcreteShrinkingMobiusFamily
local notation "e" => nativeBishopS3ShrinkingMobiusRadius
local notation "p" => nativeBishopS3EscapingMobiusParameter
local notation "K" => nativeHoferRoundClosedDisk 1
local notation "ι" => nativeHoferS3PlaneProjection
local notation "j" => (Subtype.val : S3→E₄)
local notation "U" => nativeHoferS3PlaneAmbient
local notation "a₀" => nativeHoferS3PlaneHeight

def nativeBishopS3MobiusOriginalGradient (n : ℕ) : P→ℝ :=
  nativeBubbleGradientSize (nativeBishopAffineObservedSpeed (E:=E₃) j)
    (nativeBishopStandardS3ConcreteShrinkingMobiusFamily.projection n)
    (nativeBishopStandardS3ConcreteShrinkingMobiusFamily.height n)

def nativeBishopS3MobiusOriginalMultiplier (n : ℕ) (z : P) : ℂ :=
  nativeBishopScaledDiskMobiusComplexDerivative (p n) (e n) (Complex.equivRealProdCLM.symm z)

theorem native_bishop_S3_mobius_literal_multiplier_norm (n : ℕ) (z : P) :
    ‖nativeBishopS3MobiusOriginalMultiplier n z‖=(e n*(1-(p n)^2)) /
      ‖1-(p n:ℂ)*Complex.equivRealProdCLM.symm z‖^2 := by
  have hPos := native_bishop_S3_shrinking_mobius_radius_pos n
  obtain ⟨hP,hQ,_⟩ := native_bishop_S3_escaping_mobius_parameter_unit_open n
  have hQ₂ : 0<1-(p n)^2 := sub_pos.mpr (pow_lt_one₀ hP.le hQ (by decide))
  unfold nativeBishopS3MobiusOriginalMultiplier nativeBishopScaledDiskMobiusComplexDerivative nativeCayleyDenom
  rw [norm_mul,norm_div,norm_pow,
    show (1:ℂ)-(p n:ℂ)^2=(((1-(p n)^2):ℝ):ℂ) by push_cast; rfl,
    Complex.norm_real,Complex.norm_real,Real.norm_eq_abs,Real.norm_eq_abs,
    abs_of_pos hPos,abs_of_pos hQ₂,mul_div_assoc]

private theorem native_bishop_mobius_actual_cartesian_multiplier_bounds (d : ℂ) :
    ‖nativeCayleyProdMultiplier d‖≤2*‖d‖ ∧
    ‖d‖≤2*‖nativeCayleyProdMultiplier d domainS‖ := by
  have hCE (w : ℂ) : ‖Complex.equivRealProdCLM w‖≤‖w‖ := by
    change max |w.re| |w.im|≤‖w‖
    exact max_le (Complex.abs_re_le_norm w) (Complex.abs_im_le_norm w)
  constructor
  · apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
    intro v
    rw [native_cayley_prod_multiplier_apply]
    calc
      _≤‖Complex.equivRealProdCLM.symm v*d‖ := hCE _
      _≤(2*‖v‖)*‖d‖ := by
        rw [norm_mul]
        apply mul_le_mul_of_nonneg_right _ (norm_nonneg d)
        apply (Complex.norm_le_abs_re_add_abs_im _).trans
        change |v.1|+|v.2|≤2*max |v.1| |v.2|
        linarith only [le_max_left |v.1| |v.2|,le_max_right |v.1| |v.2|]
      _=(2*‖d‖)*‖v‖ := by ring
  · rw [(native_cayley_prod_multiplier_columns d).1]
    exact (Complex.norm_le_abs_re_add_abs_im d).trans (by
      change |d.re|+|d.im|≤2*max |d.re| |d.im|
      linarith only [le_max_left |d.re| |d.im|,le_max_right |d.re| |d.im|])

theorem actual_native_bishop_S3_mobius_original_gradient_comparable_to_actual_multiplier :
    ∃ c>0,∃ C>0,∀ n z,z∈K→
      c*‖nativeBishopS3MobiusOriginalMultiplier n z‖≤nativeBishopS3MobiusOriginalGradient n z ∧
      nativeBishopS3MobiusOriginalGradient n z≤C*‖nativeBishopS3MobiusOriginalMultiplier n z‖ := by
  let G := nativeBishopS3MobiusOriginalGradient
  let family := nativeBishopStandardS3ConcreteShrinkingMobiusFamily
  let O₀ := fun z : P=>(a₀ z,U z)
  have hO : ContDiff ℝ ∞ O₀ := native_hofer_S3_plane_height_smooth.prodMk native_hofer_S3_plane_ambient_smooth
  have hK : IsCompact K := native_hofer_round_closed_disk_isCompact zero_le_one
  obtain ⟨B,hB⟩ := (hK.image (hO.continuous_fderiv (by simp)).norm).bddAbove
  let C := max 1 B
  have hC₁ : 1≤C := le_max_left _ _
  have hC : 0<C := zero_lt_one.trans_le hC₁
  obtain ⟨hj,_,hObs⟩ := native_bishop_standard_S3_ambient_observation_is_smooth_embedding
  obtain ⟨A,hA,hInv⟩ := native_bishop_compact_actual_observed_filling_derivative_inverse_bound ι j hj
    hK isOpen_univ (subset_univ _) native_hofer_S3_plane_projection_smooth.contMDiffOn
    (fun w _=>native_bishop_standard_S3_affine_filling_immersive w) (fun w _=>hObs (ι w))
  refine ⟨(4*A)⁻¹,inv_pos.mpr (by positivity),4*C,by positivity,?_⟩
  intro n z hz
  let f := family.filling n
  let w := f z
  let d := nativeBishopS3MobiusOriginalMultiplier n z
  let L := nativeCayleyProdMultiplier d
  let u := family.projection n
  let a := family.height n
  let O := fun y : P=>(a y,j (u y))
  let Q := fderiv ℝ O z
  have hN := family.roundClosed_subset n hz
  have hW : w∈K := family.filling_image n hz
  have hF : HasFDerivAt f L z := native_bishop_scaled_mobius_hasFDerivAt _ _ z hN
  have hD := ((hO.differentiable (by simp) w).hasFDerivAt.comp z hF).sub_const
    (nativeBishopS3UnitBoundaryTranslation (e n), (0:E₄))
  have hFn : O=(fun y=>(O₀∘f) y-(nativeBishopS3UnitBoundaryTranslation (e n),(0:E₄))) := by
    funext y
    change (a₀ (f y)-nativeBishopS3UnitBoundaryTranslation (e n),U (f y))=
      (a₀ (f y)-nativeBishopS3UnitBoundaryTranslation (e n),U (f y)-0)
    rw [sub_zero]
  have hD' : HasFDerivAt O ((fderiv ℝ O₀ w).comp L) z := by
    rw [hFn]
    exact hD
  have hQ : Q=(fderiv ℝ O₀ w).comp L := hD'.fderiv
  have hS : ‖domainS‖≤1 := by norm_num [domainS,Prod.norm_def]
  have hDu : MDifferentiableAt IP IS u z := ((family.projection_smooth n z hN).contMDiffAt
    ((family.isOpen_neighborhood n).mem_nhds hN)).mdifferentiableAt (by simp)
  have hDa : DifferentiableAt ℝ a z := ((family.height_smooth n z hN).contDiffAt
    ((family.isOpen_neighborhood n).mem_nhds hN)).differentiableAt (by simp)
  have hG :=
    native_bishop_observed_opNorm_cap_and_normalized_lower j u a z (hj.mdifferentiableAt (by simp)) hDu hDa
  change ‖Q‖≤2*G n z ∧ G n z≤2*‖Q‖ at hG
  obtain ⟨hL,hL₀⟩ := native_bishop_mobius_actual_cartesian_multiplier_bounds d
  have hU : ‖fderiv ℝ O₀ w‖≤C := (hB ⟨w,hW,rfl⟩).trans (le_max_right _ _)
  have hP : fderiv ℝ O₀ w=(fderiv ℝ a₀ w).prod (fderiv ℝ U w) :=
    (((native_hofer_S3_plane_height_smooth.differentiable (by simp) w).hasFDerivAt).prodMk
      (native_hofer_S3_plane_ambient_smooth.differentiable (by simp) w).hasFDerivAt).fderiv
  have hSecond : ‖fderiv ℝ U w (L domainS)‖≤‖Q domainS‖ := by
    rw [hQ,hP]
    exact norm_snd_le (((fderiv ℝ a₀ w).prod (fderiv ℝ U w)) (L domainS))
  have hInv' : ‖L domainS‖≤A*‖fderiv ℝ U w (L domainS)‖ := (hInv w hW).2.2 _
  have hLower : ‖d‖≤(4*A)*G n z := by
    calc
      _≤2*‖L domainS‖ := hL₀
      _≤2*(A*‖fderiv ℝ U w (L domainS)‖) := mul_le_mul_of_nonneg_left hInv' (by norm_num)
      _≤2*(A*‖Q‖) := mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left (hSecond.trans (Q.unit_le_opNorm domainS hS)) hA.le) (by norm_num)
      _≤2*(A*(2*G n z)) := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hG.1 hA.le) (by norm_num)
      _=_ := by ring
  constructor
  · change (4*A)⁻¹*‖d‖≤G n z
    rw [←div_eq_inv_mul]
    exact (div_le_iff₀ (by positivity)).mpr (by simpa only [mul_comm] using hLower)
  · calc
      G n z≤2*‖Q‖ := hG.2
      _≤2*(‖fderiv ℝ O₀ w‖*‖L‖) := mul_le_mul_of_nonneg_left
        (hQ.symm ▸ ContinuousLinearMap.opNorm_comp_le _ _) (by norm_num)
      _≤2*(C*(2*‖d‖)) := mul_le_mul_of_nonneg_left
        (mul_le_mul hU hL (norm_nonneg _) hC.le) (by norm_num)
      _=(4*C)*‖d‖ := by ring

#print axioms native_bishop_S3_mobius_literal_multiplier_norm
#print axioms actual_native_bishop_S3_mobius_original_gradient_comparable_to_actual_multiplier
end CannasHarness.Smooth.Ch11HoferNativeBubble
