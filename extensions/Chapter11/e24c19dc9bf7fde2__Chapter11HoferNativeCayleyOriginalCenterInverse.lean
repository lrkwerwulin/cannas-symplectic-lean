import CannasHarness.Chapter11HoferNativeBishopFullChartUnweightedSpeed

/-! The true Cayley inverse of the chosen original disk center is on
the real normal axis. Its real formula also covers an original center
at zero, and the exact denominator is bounded away from degeneration
after discarding no terms. The limit can lie on the seam. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 11500000
noncomputable section
open Set Metric Filter Function Complex
open scoped Topology
namespace CannasHarness.Smooth.Ch11HoferNativeBubble
open Ch11HoferEnergy Ch11HoferNativeDisk
local notation "P" => CylinderModel
local notation "CE" => Complex.equivRealProdCLM

def nativeCayleyCenterDepth (r ρ : ℝ) (b : P) : ℝ :=
  (r-‖Complex.equivRealProdCLM.symm b‖)/ρ

def nativeCayleyCenterEndFactor (r ρ : ℝ) (b : P) : ℝ :=
  1-nativeCayleyScale r ρ*nativeCayleyCenterDepth r ρ b

def nativeCayleyOriginalCenterPoint (r ρ : ℝ) (b : P) : P :=
  (-(nativeCayleyCenterDepth r ρ b)/nativeCayleyCenterEndFactor r ρ b,0)

theorem native_Cayley_original_center_factors
    {r ρ : ℝ} (hr : 0<r) (hρ : 0<ρ) (b : P) (hb : b∈nativeHoferRoundDisk r) :
    let c := nativeCayleyScale r ρ
    let h := nativeCayleyCenterDepth r ρ b
    let k := nativeCayleyCenterEndFactor r ρ b
    0<h ∧ c*h=(r-‖Complex.equivRealProdCLM.symm b‖)/(2*r) ∧ (1/2:ℝ)≤k ∧ k≤1 := by
  let c := nativeCayleyScale r ρ
  let h := nativeCayleyCenterDepth r ρ b
  let k := nativeCayleyCenterEndFactor r ρ b
  let s := ‖Complex.equivRealProdCLM.symm b‖
  have hs₀ : 0≤s := norm_nonneg _
  have hs₂ : s^2<r^2 := (native_round_radius_sq_of_prod b) ▸ hb
  have hs : s<r := by
    by_contra! h'
    nlinarith [mul_nonneg (sub_nonneg.mpr h') (add_nonneg hs₀ hr.le)]
  have hh : 0<h := div_pos (sub_pos.mpr hs) hρ
  have hScale : c*h=(r-s)/(2*r) := by
    dsimp only [c,h,s,nativeCayleyScale,nativeCayleyCenterDepth]
    field_simp [hr.ne',hρ.ne']
  have hLo : 0≤(r-s)/(2*r) := div_nonneg (sub_nonneg.mpr hs.le) (by positivity)
  have hHi : (r-s)/(2*r)≤1/2 := (div_le_iff₀ (by positivity : 0<2*r)).mpr (by linarith)
  have hk : k=1-c*h := rfl
  refine ⟨hh,hScale,?_,?_⟩
  · change (1/2:ℝ)≤k
    rw [hk,hScale]
    linarith
  · change k≤1
    rw [hk,hScale]
    linarith

theorem actual_native_Cayley_original_center_inverse
    {r ρ : ℝ} (hr : 0<r) (hρ : 0<ρ) (b : P) (hb : b∈nativeHoferRoundDisk r) :
    let q := nativeCayleyRadialDir b
    let k := nativeCayleyCenterEndFactor r ρ b
    let z := nativeCayleyOriginalCenterPoint r ρ b
    z.1<0 ∧ z.2=0 ∧ nativeCayleyDiskChart r ρ q z=b ∧
      nativeCayleyDenom (nativeCayleyScale r ρ) (Complex.equivRealProdCLM.symm z)=(k:ℂ)⁻¹ ∧
      nativeCayleyWorldDeriv r ρ q (Complex.equivRealProdCLM.symm z)=(ρ:ℂ)*(q*(k:ℂ)^2) := by
  let c := nativeCayleyScale r ρ
  let q := nativeCayleyRadialDir b
  let h := nativeCayleyCenterDepth r ρ b
  let k := nativeCayleyCenterEndFactor r ρ b
  let z := nativeCayleyOriginalCenterPoint r ρ b
  obtain ⟨hh,_,hK,_⟩ := native_Cayley_original_center_factors hr hρ b hb
  have hk₀ : 0<k := (show 0<(1/2:ℝ) by norm_num).trans_le hK
  have he : k=1-c*h := rfl
  have hz₀ : z.1<0 := div_neg_of_neg_of_pos (neg_neg_of_pos hh) hk₀
  have hzC : Complex.equivRealProdCLM.symm z=(((-h)/k:ℝ):ℂ) := by
    apply Complex.ext <;> simp [z,nativeCayleyOriginalCenterPoint,h,k,Complex.equivRealProdCLM_symm_apply]
  have hdenomR : 1-c*((-h)/k)=k⁻¹ := by
    field_simp [hk₀.ne']
    rw [he]
    ring
  have hD : nativeCayleyDenom c (Complex.equivRealProdCLM.symm z)=(k:ℂ)⁻¹ := by
    change 1-(c:ℂ)*(Complex.equivRealProdCLM.symm z)=(k:ℂ)⁻¹
    rw [hzC]
    exact_mod_cast hdenomR
  have hK₀ : (k:ℂ)≠0 := Complex.ofReal_ne_zero.mpr hk₀.ne'
  have hRat : Complex.equivRealProdCLM.symm z/nativeCayleyDenom c (Complex.equivRealProdCLM.symm z)= -(h:ℂ) := by
    rw [hD,div_inv_eq_mul,hzC,Complex.ofReal_div,Complex.ofReal_neg,div_mul_cancel₀ _ hK₀]
  have hRescaled : nativeCayleyDiskRescaled q h c z=0 := by
    change CE (q*((h:ℂ)+(Complex.equivRealProdCLM.symm z)/nativeCayleyDenom c (Complex.equivRealProdCLM.symm z)))=0
    rw [hRat,add_neg_cancel,mul_zero,map_zero]
  have hT : nativeCayleyDiskChart r ρ q z=b := by
    rw [native_cayley_cartesian_exact_affine hr hρ b z hz₀.le]
    change nativeBubbleAffine b ρ (nativeCayleyDiskRescaled q h c z)=b
    simp [hRescaled,nativeBubbleAffine]
  refine ⟨hz₀,rfl,hT,hD,?_⟩
  change (ρ:ℂ)*(q/(nativeCayleyDenom c (Complex.equivRealProdCLM.symm z))^2)=(ρ:ℂ)*(q*(k:ℂ)^2)
  rw [hD,inv_pow,div_inv_eq_mul]

theorem actual_native_Cayley_inverse_center_limit
    {r : ℝ} (hr : 0<r) {b : ℕ→P} {ρ : ℕ→ℝ} {p : P} {d : ℝ}
    (hρ₀ : ∀ n,0<ρ n) (hρ : Tendsto ρ atTop (𝓝 0))
    (hb : Tendsto b atTop (𝓝 p)) (hp : p∈nativeRoundBoundary r)
    (hD : Tendsto (fun n=>nativeRoundBoundaryOffset r (ρ n) (b n)) atTop (𝓝 d)) :
    Tendsto (fun n=>nativeCayleyOriginalCenterPoint r (ρ n) (b n)) atTop (𝓝 (-(d/r),0)) := by
  obtain ⟨_,hh,hc⟩ := native_cayley_radial_parameters_tendsto hr hρ₀ hρ hb hp hD
  have hh' : Tendsto (fun n=>nativeCayleyCenterDepth r (ρ n) (b n)) atTop (𝓝 (d/r)) := hh
  have hK : Tendsto (fun n=>nativeCayleyCenterEndFactor r (ρ n) (b n)) atTop (𝓝 1) := by
    simpa only [nativeCayleyCenterEndFactor,zero_mul,sub_zero] using
      (tendsto_const_nhds (x:=(1:ℝ))).sub (hc.mul hh')
  have hDiv := hh'.neg.div hK (show (1:ℝ)≠0 from one_ne_zero)
  rw [div_one] at hDiv
  change Tendsto (fun n=>-(nativeCayleyCenterDepth r (ρ n) (b n))/nativeCayleyCenterEndFactor r (ρ n) (b n))
    atTop (𝓝 (-(d/r))) at hDiv
  exact hDiv.prodMk_nhds (tendsto_const_nhds (x:=(0:ℝ)))


theorem native_Cayley_inverse_center_limit_mem_fixed_seam_window
    (r d ε : ℝ) (p : P) (hp : p.1=0) :
    (-(d/r),0)∈ball p ε ↔ max |d/r| |p.2|<ε := by
  rw [mem_ball,dist_eq_norm]
  change ‖(-(d/r)-p.1,0-p.2)‖<ε ↔ _
  simp only [hp,sub_zero,zero_sub,Prod.norm_mk,Real.norm_eq_abs,abs_neg]

#print axioms native_Cayley_original_center_factors
#print axioms actual_native_Cayley_original_center_inverse
#print axioms actual_native_Cayley_inverse_center_limit
#print axioms native_Cayley_inverse_center_limit_mem_fixed_seam_window
end CannasHarness.Smooth.Ch11HoferNativeBubble
