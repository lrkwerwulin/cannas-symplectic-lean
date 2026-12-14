import CannasHarness.Chapter11HoferNativeBishopS3ActualFixedFilling

/-! The actual characteristic line field on the fixed affine model
sphere filling. On the regular part every characteristic curve has
constant true radial direction; positive rays are actual leaves. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 21000000
set_option synthInstance.maxHeartbeats 1400000
noncomputable section
open Set Filter Function Manifold
open scoped ContDiff Manifold Topology
namespace CannasHarness.Smooth.Ch11HoferNativeBubble
open Ch11ActualStandardS3Radial Ch11HoferNativeStandardS3 Ch11HoferEnergy Ch11HoferNativeDisk
local notation "P" => CylinderModel
local notation "IP" => 𝓘(ℝ,P)
local notation "IS" => 𝓘(ℝ,E₃)
local notation "ι" => nativeHoferS3PlaneProjection
local notation "α" => actualWeinsteinStandardAlphaS3
local notation "B" => nativeHoferS3PlaneB

theorem native_bishop_S3_affine_true_contact_covector_all_vectors (z v : P) :
    Form.eval₁ α (ι z) (mfderiv IP IS ι z v)=(z.1*v.2-z.2*v.1)/(2*B z) := by
  let D := mfderiv IP IS ι z
  let C : E₃→L[ℝ]ℝ := (ContinuousAlternatingMap.ofSubsingleton ℝ E₃ ℝ (0:Fin 1)).symm (α (ι z))
  have hC (w : E₃) : C w=Form.eval₁ α (ι z) w := by
    change (α (ι z)) (fun _=>w)=(α (ι z)) (![w] : Fin 1→E₃)
    congr 1
    funext i
    fin_cases i
    rfl
  obtain ⟨hs,ht⟩ := native_hofer_S3_affine_alpha_columns z
  have hV : v=v.1 • domainS+v.2 • domainT := by ext <;> simp [domainS,domainT]
  rw [←hC]
  change C (D v)=_
  conv_lhs => rw [hV]
  have hS : C (D domainS)= -z.2/(2*B z) := (hC _).trans hs
  have hT : C (D domainT)=z.1/(2*B z) := (hC _).trans ht
  simp only [map_add,map_smul,smul_eq_mul,hS,hT]
  ring

theorem native_bishop_S3_affine_true_characteristic_line {z : P} (hz : z≠0) (v : P) :
    Form.eval₁ α (ι z) (mfderiv IP IS ι z v)=0 ↔ ∃ s : ℝ,v=s • z := by
  rw [native_bishop_S3_affine_true_contact_covector_all_vectors,
    div_eq_iff (mul_ne_zero (by norm_num) (native_hofer_S3_plane_B_pos z).ne'),zero_mul]
  constructor
  · intro hv
    by_cases hx : z.1=0
    · have hy : z.2≠0 := fun he=>hz (Prod.ext hx he)
      have hv0 : v.1=0 := (mul_eq_zero.mp (by rw [hx,zero_mul,zero_sub,neg_eq_zero] at hv; exact hv)).resolve_left hy
      refine ⟨v.2/z.2,Prod.ext ?_ ?_⟩
      · change v.1=(v.2/z.2)*z.1
        rw [hx,mul_zero,hv0]
      · change v.2=(v.2/z.2)*z.2
        exact (div_mul_cancel₀ _ hy).symm
    · refine ⟨v.1/z.1,Prod.ext ?_ ?_⟩
      · change v.1=(v.1/z.1)*z.1
        exact (div_mul_cancel₀ _ hx).symm
      · change v.2=(v.1/z.1)*z.2
        have h : v.2*z.1=v.1*z.2 := by linarith only [hv]
        rw [div_mul_eq_mul_div]
        exact (eq_div_iff hx).mpr h
  · rintro ⟨s,rfl⟩
    change z.1*(s*z.2)-z.2*(s*z.1)=0
    ring

theorem native_bishop_S3_affine_radial_characteristic_explicit_path (z : P) (t : ℝ) :
    HasDerivAt (fun s : ℝ=>s • z) z t ∧
    Form.eval₁ α (ι (t • z)) (mfderiv IP IS ι (t • z) z)=0 := by
  refine ⟨(hasDerivAt_id t).smul_const z |>.congr_deriv (one_smul ℝ z),?_⟩
  rw [native_bishop_S3_affine_true_contact_covector_all_vectors]
  change ((t*z.1)*z.2-(t*z.2)*z.1)/(2*B (t • z))=0
  rw [show (t*z.1)*z.2-(t*z.2)*z.1=0 by ring,zero_div]

def nativeBishopS3FillingEuclideanRadius (z : P) : ℝ :=
  Real.sqrt (z.1^2+z.2^2)

def nativeBishopS3FillingRadialDirection (z : P) : P :=
  (nativeBishopS3FillingEuclideanRadius z)⁻¹ • z

local notation "rad" => nativeBishopS3FillingEuclideanRadius
local notation "dir" => nativeBishopS3FillingRadialDirection

theorem native_bishop_S3_filling_euclidean_radius_pos {z : P} (hz : z≠0) : 0<rad z := by
  have hs : 0<z.1^2+z.2^2 := by
    by_contra! h
    have hx : z.1=0 := by nlinarith only [h,sq_nonneg z.2]
    have hy : z.2=0 := by nlinarith only [h,sq_nonneg z.1]
    exact hz (Prod.ext hx hy)
  exact Real.sqrt_pos.mpr hs

theorem native_bishop_S3_filling_euclidean_radius_smul (s : ℝ) (hs : 0<s) (z : P) :
    rad (s • z)=s*rad z := by
  change Real.sqrt ((s*z.1)^2+(s*z.2)^2)=s*Real.sqrt (z.1^2+z.2^2)
  rw [show (s*z.1)^2+(s*z.2)^2=s^2*(z.1^2+z.2^2) by ring,
    Real.sqrt_mul (sq_nonneg s),Real.sqrt_sq hs.le]

theorem native_bishop_S3_filling_direction_pos_smul (s : ℝ) (hs : 0<s) (z : P) :
    dir (s • z)=dir z := by
  unfold nativeBishopS3FillingRadialDirection
  rw [native_bishop_S3_filling_euclidean_radius_smul s hs,smul_smul,mul_inv_rev,
    mul_assoc,inv_mul_cancel₀ hs.ne',mul_one]

theorem native_bishop_S3_filling_direction_iff_same_positive_ray {z w : P}
    (hz : z≠0) (hw : w≠0) :
    dir z=dir w ↔ ∃ s : ℝ,0<s ∧ w=s • z := by
  constructor
  · intro h
    have hz' := native_bishop_S3_filling_euclidean_radius_pos hz
    have hw' := native_bishop_S3_filling_euclidean_radius_pos hw
    refine ⟨rad w*(rad z)⁻¹,mul_pos hw' (inv_pos.mpr hz'),?_⟩
    rw [←smul_smul,←show dir z=(rad z)⁻¹ • z from rfl,h]
    unfold nativeBishopS3FillingRadialDirection
    rw [smul_smul,mul_inv_cancel₀ hw'.ne',one_smul]
  · rintro ⟨s,hs,rfl⟩
    exact (native_bishop_S3_filling_direction_pos_smul s hs z).symm

private theorem native_bishop_S3_filling_direction_differentiableAt {z : P} (hz : z≠0) :
    DifferentiableAt ℝ dir z := by
  let q := fun y : P=>y.1^2+y.2^2
  have hq : ContDiff ℝ ∞ q :=
    ((contDiff_fst : ContDiff ℝ ∞ (Prod.fst : P→ℝ)).pow 2).add
      ((contDiff_snd : ContDiff ℝ ∞ (Prod.snd : P→ℝ)).pow 2)
  have hr := native_bishop_S3_filling_euclidean_radius_pos hz
  have hq' : q z≠0 := by
    intro h
    have hzero : rad z=0 := by change Real.sqrt (q z)=0; rw [h,Real.sqrt_zero]
    exact hr.ne' hzero
  have hRad : ContDiffAt ℝ ∞ rad z := (Real.contDiffAt_sqrt hq').comp z hq.contDiffAt
  exact ((hRad.differentiableAt (by simp)).inv hr.ne').smul differentiableAt_id

theorem native_bishop_S3_filling_direction_derivative_annihilates_actual_radial_vector
    {z : P} (hz : z≠0) : fderiv ℝ dir z z=0 := by
  let f := fun t : ℝ=>t • z
  have hf : HasDerivAt f z (1:ℝ) :=
    (native_bishop_S3_affine_radial_characteristic_explicit_path z 1).1
  have hD : HasFDerivAt dir (fderiv ℝ dir z) (f 1) := by
    rw [show f 1=z from one_smul ℝ z]
    exact (native_bishop_S3_filling_direction_differentiableAt hz).hasFDerivAt
  have hPos : ∀ᶠ t : ℝ in 𝓝 (1:ℝ),0<t := Ioi_mem_nhds zero_lt_one
  have hE : (dir∘f)=ᶠ[𝓝 (1:ℝ)] (fun _=>dir z) :=
    hPos.mono fun t ht=>native_bishop_S3_filling_direction_pos_smul t ht z
  exact (hD.comp_hasDerivAt 1 hf).unique ((hasDerivAt_const 1 (dir z)).congr_of_eventuallyEq hE)

theorem native_bishop_S3_actual_regular_characteristic_path_stays_on_single_positive_ray
    (γ : ℝ→P) {a b : ℝ} (hD : ∀ t∈Ioo a b,DifferentiableAt ℝ γ t)
    (hReg : ∀ t∈Ioo a b,γ t≠0)
    (hChar : ∀ t∈Ioo a b,Form.eval₁ α (ι (γ t)) (mfderiv IP IS ι (γ t) (deriv γ t))=0)
    {x y : ℝ} (hx : x∈Ioo a b) (hy : y∈Ioo a b) :
    dir (γ x)=dir (γ y) ∧ ∃ s : ℝ,0<s ∧ γ y=s • γ x := by
  have hAll (t : ℝ) (ht : t∈Ioo a b) : HasDerivAt (dir∘γ) 0 t := by
    let D := fderiv ℝ dir (γ t)
    have h := ((native_bishop_S3_filling_direction_differentiableAt (hReg t ht)).hasFDerivAt.comp_hasDerivAt
      t (hD t ht).hasDerivAt)
    obtain ⟨s,hs⟩ := (native_bishop_S3_affine_true_characteristic_line (hReg t ht) (deriv γ t)).1 (hChar t ht)
    have h0 : D (deriv γ t)=0 := by
      rw [hs,map_smul,show D (γ t)=0 from
        native_bishop_S3_filling_direction_derivative_annihilates_actual_radial_vector (hReg t ht),smul_zero]
    exact h.congr_deriv h0
  have h := isOpen_Ioo.is_const_of_deriv_eq_zero isPreconnected_Ioo
    (fun t ht=>(hAll t ht).differentiableAt.differentiableWithinAt)
    (fun t ht=>(hAll t ht).deriv) hx hy
  exact ⟨h,(native_bishop_S3_filling_direction_iff_same_positive_ray (hReg x hx) (hReg y hy)).1 h⟩

#print axioms native_bishop_S3_affine_true_contact_covector_all_vectors
#print axioms native_bishop_S3_affine_true_characteristic_line
#print axioms native_bishop_S3_affine_radial_characteristic_explicit_path
#print axioms native_bishop_S3_filling_direction_iff_same_positive_ray
#print axioms native_bishop_S3_actual_regular_characteristic_path_stays_on_single_positive_ray
end CannasHarness.Smooth.Ch11HoferNativeBubble
