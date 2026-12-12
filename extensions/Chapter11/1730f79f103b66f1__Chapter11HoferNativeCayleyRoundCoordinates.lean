import CannasHarness.Chapter11HoferNativeUnitCayley

/-! Literal Cartesian round-disk coordinates and the exact identity
between the chart on the original disk and its centered, positively
rescaled version. The complex coordinate is the actual real-linear
equivalence to the native Cartesian plane. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 7900000
noncomputable section
open Set Complex Function
namespace CannasHarness.Smooth.Ch11HoferNativeBubble
open Ch11HoferEnergy Ch11HoferNativeDisk
local notation "P" => CylinderModel
local notation "CE" => Complex.equivRealProdCLM

def nativeCayleyScale (r ρ : ℝ) : ℝ := ρ/(2*r)
def nativeCayleyWorld (r ρ : ℝ) (q z : ℂ) : ℂ :=
  (q*(r:ℂ))*nativeUnitCayley (nativeCayleyScale r ρ) z
def nativeCayleyRescaled (q : ℂ) (h c : ℝ) (z : ℂ) : ℂ :=
  q*((h:ℂ)+z/nativeCayleyDenom c z)
def nativeCayleyDiskChart (r ρ : ℝ) (q : ℂ) (z : P) : P :=
  CE (nativeCayleyWorld r ρ q (Complex.equivRealProdCLM.symm z))
def nativeCayleyDiskRescaled (q : ℂ) (h c : ℝ) (z : P) : P :=
  CE (nativeCayleyRescaled q h c (Complex.equivRealProdCLM.symm z))
def nativeCayleyRadialDir (b : P) : ℂ :=
  if Complex.equivRealProdCLM.symm b=0 then 1 else Complex.equivRealProdCLM.symm b/(‖Complex.equivRealProdCLM.symm b‖:ℂ)

theorem native_cayley_scale_pos {r ρ : ℝ} (hr : 0<r) (hρ : 0<ρ) :
    0<nativeCayleyScale r ρ := div_pos hρ (mul_pos (by norm_num) hr)

theorem native_round_radius_sq_complex (w : ℂ) : nativeHoferRadiusSq (CE w)=‖w‖^2 := by
  rw [←normSq_eq_norm_sq,normSq_apply]
  change w.re^2+w.im^2=w.re*w.re+w.im*w.im
  ring

theorem native_round_radius_sq_of_prod (b : P) : nativeHoferRadiusSq b=‖Complex.equivRealProdCLM.symm b‖^2 := by
  simpa only [Complex.equivRealProdCLM.apply_symm_apply] using native_round_radius_sq_complex (Complex.equivRealProdCLM.symm b)

theorem native_cayley_radial_dir_unit (b : P) : ‖nativeCayleyRadialDir b‖=1 := by
  unfold nativeCayleyRadialDir
  split_ifs with h
  · exact norm_one
  · rw [norm_div,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (norm_nonneg _),
      div_self (norm_ne_zero_iff.mpr h)]

theorem native_cayley_radial_dir_reconstruct (b : P) :
    nativeCayleyRadialDir b*(‖Complex.equivRealProdCLM.symm b‖:ℂ)=Complex.equivRealProdCLM.symm b := by
  unfold nativeCayleyRadialDir
  split_ifs with h
  · simp [h]
  · exact div_mul_cancel₀ _ (ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr h))

theorem native_round_circle_complex_norm {r : ℝ} (hr : 0<r) {p : P}
    (hp : p∈nativeRoundBoundary r) : ‖Complex.equivRealProdCLM.symm p‖=r := by
  apply (sq_eq_sq₀ (norm_nonneg _) hr.le).mp
  rw [←native_round_radius_sq_of_prod]
  exact hp

private theorem native_cayley_scaled_bijOn {V W : Set ℂ} {c : ℝ} {k : ℂ}
    (hk : k≠0) (h : BijOn (nativeUnitCayley c) V W) :
    BijOn (fun z : P=>CE (k*nativeUnitCayley c (Complex.equivRealProdCLM.symm z))) (Complex.equivRealProdCLM.symm ⁻¹' V)
      ((fun y : P=>Complex.equivRealProdCLM.symm y/k) ⁻¹' W) := by
  refine ⟨?_,?_,?_⟩
  · intro z hz
    change Complex.equivRealProdCLM.symm (CE (k*nativeUnitCayley c (Complex.equivRealProdCLM.symm z)))/k∈W
    rw [Complex.equivRealProdCLM.symm_apply_apply,mul_div_cancel_left₀ _ hk]
    exact h.1 hz
  · intro z hz w hw heq
    apply Complex.equivRealProdCLM.symm.injective
    exact h.2.1 hz hw (mul_left_cancel₀ hk (Complex.equivRealProdCLM.injective heq))
  · intro y hy
    obtain ⟨z,hz,hA⟩ := h.2.2 hy
    refine ⟨CE z,?_,?_⟩
    · change Complex.equivRealProdCLM.symm (CE z)∈V
      rwa [Complex.equivRealProdCLM.symm_apply_apply]
    · change nativeUnitCayley c z=Complex.equivRealProdCLM.symm y/k at hA
      change CE (k*nativeUnitCayley c (Complex.equivRealProdCLM.symm (CE z)))=y
      rw [Complex.equivRealProdCLM.symm_apply_apply,hA,mul_div_cancel₀ _ hk,Complex.equivRealProdCLM.apply_symm_apply]

private theorem native_cayley_scaled_norm_div {r : ℝ} (hr : 0<r) {q : ℂ} (hq : ‖q‖=1) (y : P) :
    ‖Complex.equivRealProdCLM.symm y/(q*(r:ℂ))‖=‖Complex.equivRealProdCLM.symm y‖/r := by
  rw [norm_div,norm_mul,hq,one_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hr]

theorem native_cayley_cartesian_bijective_open {r ρ : ℝ} (hr : 0<r) (hρ : 0<ρ)
    (q : ℂ) (hq : ‖q‖=1) :
    BijOn (nativeCayleyDiskChart r ρ q) {z|z.1<0} (nativeHoferRoundDisk r) := by
  have hq0 : q≠0 := by intro h; rw [h,norm_zero] at hq; norm_num at hq
  have hk : q*(r:ℂ)≠0 := mul_ne_zero hq0 (ofReal_ne_zero.mpr hr.ne')
  have h := native_cayley_scaled_bijOn hk (native_unit_cayley_bijective_open (native_cayley_scale_pos hr hρ))
  have hE : ((fun y : P=>Complex.equivRealProdCLM.symm y/(q*(r:ℂ))) ⁻¹' {v|‖v‖<1})=nativeHoferRoundDisk r := by
    ext y
    change ‖Complex.equivRealProdCLM.symm y/(q*(r:ℂ))‖<1 ↔ nativeHoferRadiusSq y<r^2
    rw [native_cayley_scaled_norm_div hr hq,div_lt_iff₀ hr,one_mul,
      native_round_radius_sq_of_prod,sq_lt_sq₀ (norm_nonneg _) hr.le]
  rw [hE] at h
  exact h

theorem native_cayley_cartesian_bijective_boundary {r ρ : ℝ} (hr : 0<r) (hρ : 0<ρ)
    (q : ℂ) (hq : ‖q‖=1) :
    BijOn (nativeCayleyDiskChart r ρ q) {z|z.1=0}
      {z|z∈nativeRoundBoundary r ∧ z≠CE (-(q*(r:ℂ)))} := by
  have hq0 : q≠0 := by intro h; rw [h,norm_zero] at hq; norm_num at hq
  have hk : q*(r:ℂ)≠0 := mul_ne_zero hq0 (ofReal_ne_zero.mpr hr.ne')
  have h := native_cayley_scaled_bijOn hk (native_unit_cayley_bijective_axis (native_cayley_scale_pos hr hρ))
  have hE : ((fun y : P=>Complex.equivRealProdCLM.symm y/(q*(r:ℂ))) ⁻¹' {v|‖v‖=1 ∧ v+1≠0})=
      {z|z∈nativeRoundBoundary r ∧ z≠CE (-(q*(r:ℂ)))} := by
    ext y
    change (‖Complex.equivRealProdCLM.symm y/(q*(r:ℂ))‖=1 ∧ Complex.equivRealProdCLM.symm y/(q*(r:ℂ))+1≠0) ↔
      (nativeHoferRadiusSq y=r^2 ∧ y≠CE (-(q*(r:ℂ))))
    rw [native_cayley_scaled_norm_div hr hq,div_eq_iff hr.ne',one_mul,
      native_round_radius_sq_of_prod,sq_eq_sq₀ (norm_nonneg _) hr.le]
    refine and_congr Iff.rfl (not_congr ?_)
    rw [add_eq_zero_iff_eq_neg,div_eq_iff hk,neg_one_mul]
    exact Complex.equivRealProdCLM.symm_apply_eq
  rw [hE] at h
  exact h

theorem native_cayley_world_rescaled_identity {r ρ : ℝ} (hr : 0<r) (hρ : 0<ρ)
    (q : ℂ) (s : ℝ) (z : ℂ) (hz : z.re≤0) :
    nativeCayleyWorld r ρ q z=q*(s:ℂ)+(ρ:ℂ)*
      nativeCayleyRescaled q ((r-s)/ρ) (nativeCayleyScale r ρ) z := by
  let c := nativeCayleyScale r ρ
  let D := nativeCayleyDenom c z
  have hD : D≠0 := native_cayley_denominator_ne_zero (native_cayley_scale_pos hr hρ).le hz
  have hu : nativeUnitCayley c z=1+(2*(c:ℂ))*(z/D) := by
    change (1+(c:ℂ)*z)/D=_
    field_simp [hD]
    change _ = (1-(c:ℂ)*z)+_
    ring
  have hC : (r:ℂ)*(2*(c:ℂ))=(ρ:ℂ) := by
    have h : r*(2*c)=ρ := by
      dsimp only [c,nativeCayleyScale]
      field_simp [hr.ne']
    exact_mod_cast h
  have hS : (s:ℂ)+(ρ:ℂ)*(((r-s)/ρ:ℝ):ℂ)=(r:ℂ) := by
    have h : s+ρ*((r-s)/ρ)=r := by rw [mul_div_cancel₀ _ hρ.ne']; ring
    exact_mod_cast h
  change (q*(r:ℂ))*nativeUnitCayley c z=q*(s:ℂ)+(ρ:ℂ)*(q*((((r-s)/ρ:ℝ):ℂ)+z/D))
  rw [hu]
  linear_combination (q*(z/D))*hC - q*hS

theorem native_cayley_cartesian_exact_affine {r ρ : ℝ} (hr : 0<r) (hρ : 0<ρ)
    (b z : P) (hz : z.1≤0) :
    nativeCayleyDiskChart r ρ (nativeCayleyRadialDir b) z=
      nativeBubbleAffine b ρ (nativeCayleyDiskRescaled (nativeCayleyRadialDir b)
        ((r-‖Complex.equivRealProdCLM.symm b‖)/ρ) (nativeCayleyScale r ρ) z) := by
  unfold nativeCayleyDiskChart nativeCayleyDiskRescaled nativeBubbleAffine
  rw [native_cayley_world_rescaled_identity hr hρ _ _ _ hz,
    native_cayley_radial_dir_reconstruct,map_add,Complex.equivRealProdCLM.apply_symm_apply]
  exact congrArg (fun t : P=>b+t) (Complex.equivRealProdCLM.map_smul ρ _)

#print axioms native_cayley_radial_dir_unit
#print axioms native_cayley_cartesian_bijective_open
#print axioms native_cayley_cartesian_bijective_boundary
#print axioms native_cayley_world_rescaled_identity
#print axioms native_cayley_cartesian_exact_affine
end CannasHarness.Smooth.Ch11HoferNativeBubble
