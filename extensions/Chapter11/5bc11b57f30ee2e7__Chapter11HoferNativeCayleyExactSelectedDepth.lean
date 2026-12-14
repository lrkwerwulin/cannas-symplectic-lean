import CannasHarness.Chapter11HoferNativeBishopNonzeroInsideJetSomeSeamGap

/-! The exact old original inverse point in physical coordinates:
the actual radial deficit, true product metric boundary distance,
and normalized Cayley normal coordinate are distinct. Both the
actual first axis and derivative normalization use the same factor. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 16800000
set_option synthInstance.maxHeartbeats 1080000
noncomputable section
open Set Metric Filter Function Complex
open scoped Topology ContDiff
namespace CannasHarness.Smooth.Ch11HoferNativeBubble
open Ch11HoferEnergy Ch11HoferNativeDisk Ch11HoferNativeBoundary
local notation "P" => CylinderModel
local notation "CE" => Complex.equivRealProdCLM

private theorem native_cayley_complex_to_product_norm_le (w : ℂ) : ‖CE w‖≤‖w‖ := by
  change max |w.re| |w.im|≤‖w‖
  exact max_le (Complex.abs_re_le_norm w) (Complex.abs_im_le_norm w)

private theorem native_cayley_product_to_complex_norm_le_twice (p : P) :
    ‖Complex.equivRealProdCLM.symm p‖≤2*‖p‖ := by
  apply (Complex.norm_le_abs_re_add_abs_im _).trans
  change |p.1|+|p.2|≤2*max |p.1| |p.2|
  linarith [le_max_left |p.1| |p.2|,le_max_right |p.1| |p.2|]

theorem native_hofer_actual_radial_deficit_and_true_round_boundary_dist
    {r : ℝ} (hr : 0<r) (b : P) (hb : b∈nativeHoferRoundDisk r) :
    let s := ‖Complex.equivRealProdCLM.symm b‖
    nativeRoundBoundaryDist r b≤r-s ∧ r-s≤2*nativeRoundBoundaryDist r b := by
  let s := ‖Complex.equivRealProdCLM.symm b‖
  let q := nativeCayleyRadialDir b
  let p := CE (q*(r:ℂ))
  have hs₂ : s^2<r^2 := (native_round_radius_sq_of_prod b) ▸ hb
  have hs : s<r := (sq_lt_sq₀ (norm_nonneg _) hr.le).mp hs₂
  have hp : p∈nativeRoundBoundary r := by
    change nativeHoferRadiusSq (CE (q*(r:ℂ)))=r^2
    rw [native_round_radius_sq_complex,norm_mul,native_cayley_radial_dir_unit,one_mul,
      Complex.norm_real,Real.norm_eq_abs,abs_of_pos hr]
  have he : p-b=CE (q*((r-s:ℝ):ℂ)) := by
    have hb' : CE (q*(s:ℂ))=b := by
      rw [native_cayley_radial_dir_reconstruct,Complex.equivRealProdCLM.apply_symm_apply]
    change CE (q*(r:ℂ))-b=_
    rw [←hb',←map_sub,Complex.ofReal_sub,mul_sub]
  have hd : dist b p≤r-s := by
    rw [dist_comm,dist_eq_norm,he]
    refine (native_cayley_complex_to_product_norm_le _).trans_eq ?_
    rw [norm_mul,native_cayley_radial_dir_unit,one_mul,Complex.norm_real,Real.norm_eq_abs,
      abs_of_pos (sub_pos.mpr hs)]
  refine ⟨(infDist_le_dist_of_mem hp).trans hd,?_⟩
  have hAll (y : P) (hy : y∈nativeRoundBoundary r) : (r-s)/2≤dist b y := by
    have heN := norm_sub_norm_le (Complex.equivRealProdCLM.symm y) (Complex.equivRealProdCLM.symm b)
    rw [native_round_circle_complex_norm hr hy,←map_sub] at heN
    have hbnd := heN.trans (native_cayley_product_to_complex_norm_le_twice (y-b))
    rw [←dist_eq_norm,dist_comm y b] at hbnd
    change (r-s)/2≤dist b y
    linarith
  have h := (le_infDist (native_round_boundary_nonempty r)).mpr hAll
  change (r-s)/2≤nativeRoundBoundaryDist r b at h
  linarith

theorem actual_native_Cayley_selected_center_factor_and_depth_exact
    {r ρ : ℝ} (hr : 0<r) (hρ : 0<ρ) (b : P) (hb : b∈nativeHoferRoundDisk r) :
    let s := ‖Complex.equivRealProdCLM.symm b‖
    let h := nativeCayleyCenterDepth r ρ b
    let k := nativeCayleyCenterEndFactor r ρ b
    let z := nativeCayleyOriginalCenterPoint r ρ b
    let d := nativeRoundBoundaryDist r b/ρ
    k=(r+s)/(2*r) ∧
    nativeRoundBoundaryOffset r ρ b=r*h*k ∧
    z=(-nativeRoundBoundaryOffset r ρ b/(r*k^2),0) ∧
    0< -z.1 ∧ ‖z‖= -z.1 ∧
    d≤h ∧ h≤2*d ∧ h≤‖z‖ ∧ ‖z‖≤2*h := by
  let s := ‖Complex.equivRealProdCLM.symm b‖
  let h := nativeCayleyCenterDepth r ρ b
  let k := nativeCayleyCenterEndFactor r ρ b
  let z := nativeCayleyOriginalCenterPoint r ρ b
  let d := nativeRoundBoundaryDist r b/ρ
  obtain ⟨hp,hc,hLo,hHi⟩ := native_Cayley_original_center_factors hr hρ b hb
  have hk₀ : 0<k := (show 0<(1/2:ℝ) by norm_num).trans_le hLo
  have hk : k=(r+s)/(2*r) := by
    change 1-nativeCayleyScale r ρ*h=_
    rw [hc]
    field_simp [hr.ne']
    ring
  have hOff : nativeRoundBoundaryOffset r ρ b=r*h*k := by
    unfold nativeRoundBoundaryOffset
    rw [native_round_radius_sq_of_prod,hk]
    change (r^2-s^2)/(2*ρ)=r*((r-s)/ρ)*((r+s)/(2*r))
    field_simp [hr.ne',hρ.ne']
    ring
  have hZ : z=(-nativeRoundBoundaryOffset r ρ b/(r*k^2),0) := by
    rw [hOff]
    apply Prod.ext
    · change (-h)/k= -(r*h*k)/(r*k^2)
      field_simp [hr.ne',hk₀.ne']
    · rfl
  have hz : 0< -z.1 := neg_pos.mpr ((actual_native_Cayley_original_center_inverse hr hρ b hb).1)
  have hNorm : ‖z‖= -z.1 := by
    change max |z.1| |(0:ℝ)|=_
    rw [abs_zero,max_eq_left (abs_nonneg _),abs_of_neg (neg_pos.mp hz)]
  obtain ⟨hl,hu⟩ := native_hofer_actual_radial_deficit_and_true_round_boundary_dist hr b hb
  have hLo' : h≤‖z‖ := by
    rw [hNorm]
    change h≤ -((-h)/k)
    rw [←neg_div,neg_neg]
    exact (le_div_iff₀ hk₀).mpr (mul_le_of_le_one_right hp.le hHi)
  have hHi' : ‖z‖≤2*h := by
    rw [hNorm]
    change -((-h)/k)≤2*h
    rw [←neg_div,neg_neg]
    apply (div_le_iff₀ hk₀).mpr
    nlinarith [mul_nonneg hp.le (sub_nonneg.mpr hLo)]
  refine ⟨hk,hOff,hZ,hz,hNorm,div_le_div_of_nonneg_right hl hρ.le,?_,hLo',hHi'⟩
  rw [show 2*d=2*(nativeRoundBoundaryDist r b)/ρ by exact (mul_div_assoc _ _ _).symm]
  exact div_le_div_of_nonneg_right hu hρ.le

theorem actual_native_Cayley_selected_point_in_fixed_seam_ball_exact
    {r ρ : ℝ} (hr : 0<r) (hρ : 0<ρ) (b : P) (hb : b∈nativeHoferRoundDisk r)
    (p : P) (hp : p.1=0) (ε : ℝ) :
    let h := nativeCayleyCenterDepth r ρ b
    let k := nativeCayleyCenterEndFactor r ρ b
    let z := nativeCayleyOriginalCenterPoint r ρ b
    z∈ball p ε∩nativeHoferCROpenLeft ↔ h<ε*k ∧ |p.2|<ε := by
  let h := nativeCayleyCenterDepth r ρ b
  let k := nativeCayleyCenterEndFactor r ρ b
  let z := nativeCayleyOriginalCenterPoint r ρ b
  obtain ⟨hh,_,hLo,_⟩ := native_Cayley_original_center_factors hr hρ b hb
  have hk : 0<k := (show 0<(1/2:ℝ) by norm_num).trans_le hLo
  have hz : z∈nativeHoferCROpenLeft := (actual_native_Cayley_original_center_inverse hr hρ b hb).1
  change z∈ball p ε∩nativeHoferCROpenLeft ↔ _
  rw [mem_inter_iff,and_iff_left hz,mem_ball,dist_eq_norm]
  change max |(-h)/k-p.1| |(0:ℝ)-p.2|<ε ↔ _
  rw [hp,sub_zero,zero_sub,abs_neg,abs_of_neg (div_neg_of_neg_of_pos (neg_neg_of_pos hh) hk),
    ←neg_div,neg_neg,max_lt_iff,div_lt_iff₀ hk]

#print axioms native_hofer_actual_radial_deficit_and_true_round_boundary_dist
#print axioms actual_native_Cayley_selected_center_factor_and_depth_exact
#print axioms actual_native_Cayley_selected_point_in_fixed_seam_ball_exact
end CannasHarness.Smooth.Ch11HoferNativeBubble
