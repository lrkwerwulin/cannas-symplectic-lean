import CannasHarness.Chapter11HoferNativeBishopNormalPoissonFatou

/-! Exact Euclidean near/deep geometry of the same original Cayley
chart. The closed left distance identity and true open-disk depth
estimate are proved without a limiting approximation. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 19000000
noncomputable section
open Set Filter
open scoped Topology
namespace CannasHarness.Smooth.Ch11HoferNativeBoundary
open Ch11HoferEnergy Ch11HoferNativeDisk Ch11HoferNativeBubble Ch11HoferCharacteristicDisk
local notation "P" => CylinderModel
local notation "cx" => Complex.equivRealProdCLM.symm
local notation "rad" => nativeHoferEuclideanRadius

theorem native_hofer_Cayley_denominator_norm_ge_one {c : ℝ} (hc : 0≤c)
    {z : ℂ} (hz : z.re≤0) : 1≤‖nativeCayleyDenom c z‖ :=
  (native_cayley_denominator_re hc hz).trans (Complex.re_le_norm _)

theorem native_hofer_Cayley_denominator_norm_upper (c : ℝ) (hc : 0≤c) (z : ℂ) :
    ‖nativeCayleyDenom c z‖≤1+c*‖z‖ := by
  unfold nativeCayleyDenom
  exact (norm_sub_le (1:ℂ) ((c:ℂ)*z)).trans_eq (by
    rw [norm_one,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hc])

private theorem native_hofer_unit_Cayley_fractional_difference {c : ℝ} (hc : 0≤c)
    {z w : ℂ} (hz : z.re≤0) (hw : w.re≤0) :
    nativeUnitCayley c z-nativeUnitCayley c w=
      (2*(c:ℂ))*(z-w)/(nativeCayleyDenom c z*nativeCayleyDenom c w) := by
  have hZ := native_cayley_denominator_ne_zero hc hz
  have hW := native_cayley_denominator_ne_zero hc hw
  unfold nativeUnitCayley
  field_simp [hZ,hW]
  unfold nativeCayleyDenom
  ring

theorem native_hofer_Cayley_original_distance_exact
    {r ρ : ℝ} (hr : 0<r) (hρ : 0<ρ) (q : ℂ) (hq : ‖q‖=1)
    {z w : P} (hz : z.1≤0) (hw : w.1≤0) :
    let T := nativeCayleyDiskChart r ρ q
    let c := nativeCayleyScale r ρ
    rad (T z-T w) =
      (ρ*rad (z-w))/(‖nativeCayleyDenom c (cx z)‖*‖nativeCayleyDenom c (cx w)‖) := by
  let c := nativeCayleyScale r ρ
  let C := nativeUnitCayley c
  let U := fun y : P=>nativeCayleyWorld r ρ q (cx y)
  have hc : 0<c := native_cayley_scale_pos hr hρ
  have hScale : r*(2*c)=ρ := by
    dsimp only [c,nativeCayleyScale]
    field_simp [hr.ne']
  have hrC : (r:ℂ)*(2*(c:ℂ))=(ρ:ℂ) := by exact_mod_cast hScale
  have hD : U z-U w=(q*(ρ:ℂ))*(cx z-cx w)/
      (nativeCayleyDenom c (cx z)*nativeCayleyDenom c (cx w)) := by
    change (q*(r:ℂ))*C (cx z)-(q*(r:ℂ))*C (cx w)=_
    rw [←mul_sub,native_hofer_unit_Cayley_fractional_difference hc.le hz hw,←mul_div_assoc]
    rw [←mul_assoc,mul_assoc q (r:ℂ),hrC]
  unfold nativeHoferEuclideanRadius
  rw [map_sub]
  change ‖cx (nativeCayleyDiskChart r ρ q z)-cx (nativeCayleyDiskChart r ρ q w)‖=_
  rw [show cx (nativeCayleyDiskChart r ρ q z)=U z from Complex.equivRealProdCLM.symm_apply_apply _,
    show cx (nativeCayleyDiskChart r ρ q w)=U w from Complex.equivRealProdCLM.symm_apply_apply _,
    hD,norm_div,norm_mul,norm_mul,norm_mul,hq,one_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hρ]

theorem native_hofer_Cayley_original_distance_le_rescaled
    {r ρ : ℝ} (hr : 0<r) (hρ : 0<ρ) (q : ℂ) (hq : ‖q‖=1)
    {z w : P} (hz : z.1≤0) (hw : w.1≤0) :
    rad (nativeCayleyDiskChart r ρ q z-nativeCayleyDiskChart r ρ q w)≤ρ*rad (z-w) := by
  let c := nativeCayleyScale r ρ
  have hc := (native_cayley_scale_pos hr hρ).le
  have hZ := native_hofer_Cayley_denominator_norm_ge_one (z:=cx z) hc (show (cx z).re≤0 from hz)
  have hW := native_hofer_Cayley_denominator_norm_ge_one (z:=cx w) hc (show (cx w).re≤0 from hw)
  have hProd : 1≤‖nativeCayleyDenom c (cx z)‖*‖nativeCayleyDenom c (cx w)‖ :=
    one_le_mul_of_one_le_of_one_le hZ hW
  rw [native_hofer_Cayley_original_distance_exact hr hρ q hq hz hw]
  exact div_le_self (mul_nonneg hρ.le (norm_nonneg _)) hProd

theorem native_hofer_Cayley_original_radius_square_deficit_exact
    {r ρ : ℝ} (hr : 0<r) (hρ : 0<ρ) (q : ℂ) (hq : ‖q‖=1)
    {z : P} (hz : z.1≤0) :
    r^2-(rad (nativeCayleyDiskChart r ρ q z))^2=
      (-2*r*ρ*z.1)/‖nativeCayleyDenom (nativeCayleyScale r ρ) (cx z)‖^2 := by
  let c := nativeCayleyScale r ρ
  let w := cx z
  let D := nativeCayleyDenom c w
  let U := nativeCayleyWorld r ρ q w
  have hc := native_cayley_scale_pos hr hρ
  have hD : D≠0 := native_cayley_denominator_ne_zero hc.le hz
  have hNorm : rad (nativeCayleyDiskChart r ρ q z)=
      r*(‖1+(c:ℂ)*w‖/‖D‖) := by
    change ‖cx (Complex.equivRealProdCLM U)‖=_
    rw [Complex.equivRealProdCLM.symm_apply_apply]
    unfold U nativeCayleyWorld nativeUnitCayley
    change ‖(q*(r:ℂ))*((1+(c:ℂ)*w)/D)‖=_
    rw [norm_mul,norm_mul,hq,one_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hr,norm_div]
  have hSq : ‖1+(c:ℂ)*w‖^2-‖D‖^2=4*c*z.1 := by
    rw [←Complex.normSq_eq_norm_sq,←Complex.normSq_eq_norm_sq,native_cayley_sq_difference]
    rfl
  have hScale : 2*r*c=ρ := by dsimp only [c,nativeCayleyScale]; field_simp [hr.ne']
  have hC : r^2*(-(4*c*z.1))= -2*r*ρ*z.1 := by
    rw [←hScale]
    ring
  rw [hNorm,mul_pow,div_pow]
  change r^2-r^2*(‖1+(c:ℂ)*w‖^2/‖D‖^2)=(-2*r*ρ*z.1)/‖D‖^2
  calc
    _=r^2*(‖D‖^2-‖1+(c:ℂ)*w‖^2)/‖D‖^2 := by
      field_simp [norm_ne_zero_iff.mpr hD]
    _=_ := by rw [←neg_sub,hSq,hC]

theorem native_hofer_Cayley_original_depth_ge_one_quarter_scale
    {r ρ δ R₀ : ℝ} (hr : 0<r) (hρ : 0<ρ) (hδ : 0<δ)
    (hsmall : ρ*R₀≤2*r) (q : ℂ) (hq : ‖q‖=1)
    (z : P) (hDeep : δ≤ -z.1) (hBound : rad z≤R₀) :
    (δ/4)*ρ≤r-rad (nativeCayleyDiskChart r ρ q z) := by
  let s := rad (nativeCayleyDiskChart r ρ q z)
  let c := nativeCayleyScale r ρ
  let D := ‖nativeCayleyDenom c (cx z)‖
  have hLeft : z.1<0 := by linarith only [hDeep,hδ]
  have hS0 : 0≤s := norm_nonneg _
  have hMem := (native_cayley_cartesian_bijective_open hr hρ q hq).mapsTo hLeft
  have hS : s<r := (sq_lt_sq₀ hS0 hr.le).mp (by
    change nativeHoferRadiusSq (nativeCayleyDiskChart r ρ q z)<r^2 at hMem
    rwa [native_hofer_native_radius_sq_eq_euclidean] at hMem)
  have hc := native_cayley_scale_pos hr hρ
  have hR : c*R₀≤1 := by
    change (ρ/(2*r))*R₀≤1
    rw [div_mul_eq_mul_div₀,div_le_one (by positivity)]
    exact hsmall
  have hCap : D≤2 := calc
    _≤1+c*rad z := native_hofer_Cayley_denominator_norm_upper c hc.le (cx z)
    _≤1+c*R₀ := by linarith only [mul_le_mul_of_nonneg_left hBound hc.le]
    _≤2 := by linarith only [hR]
  have hD0 : 0<D := zero_lt_one.trans_le (native_hofer_Cayley_denominator_norm_ge_one hc.le hLeft.le)
  have hSq : D^2≤4 := by
    have h := (sq_le_sq₀ hD0.le (by norm_num : (0:ℝ)≤2)).mpr hCap
    norm_num at h ⊢
    exact h
  have hDef : (r-s)*(r+s)=((-2*r*ρ*z.1))/D^2 := by
    have h := native_hofer_Cayley_original_radius_square_deficit_exact hr hρ q hq hLeft.le
    change r^2-s^2=(-2*r*ρ*z.1)/D^2 at h
    rw [←h]
    ring
  have hRhs : (2*r)*(ρ*δ)/4≤((-2*r*ρ*z.1))/D^2 := by
    apply (le_div_iff₀ (sq_pos_of_pos hD0)).mpr
    have hp : 0≤(2*r)*(ρ*δ)/4 := by positivity
    calc
      _≤((2*r)*(ρ*δ)/4)*4 := mul_le_mul_of_nonneg_left hSq hp
      _=(2*r*ρ)*δ := by ring
      _≤(2*r*ρ)*(-z.1) := mul_le_mul_of_nonneg_left hDeep (by positivity)
      _=_ := by ring
  have hL := calc
    (2*r)*(ρ*δ)/4≤(r-s)*(r+s) := by rw [hDef]; exact hRhs
    _≤(r-s)*(2*r) :=
      mul_le_mul_of_nonneg_left (by linarith only [hS]) (sub_nonneg.mpr hS.le)
  have ht : (2*r)*((δ/4)*ρ)≤(2*r)*(r-s) := calc
    _=(2*r)*(ρ*δ)/4 := by ring
    _≤_ := hL.trans_eq (mul_comm (r-s) (2*r))
  exact (mul_le_mul_iff_right₀ (by positivity : 0<2*r)).mp ht

theorem native_hofer_Cayley_patch_maps_into_exact_original_near_depth_block
    {r ρ δ R₀ cap : ℝ} (hr : 0<r) (hρ : 0<ρ) (hδ : 0<δ)
    (hsmall : ρ*R₀≤2*r) (q : ℂ) (hq : ‖q‖=1)
    {z₀ : P} (hz₀ : z₀.1=0) {S : Set P}
    (hDeep : ∀ z∈S,δ≤ -z.1) (hR : ∀ z∈S,rad z≤R₀) (hNear : ∀ z∈S,rad (z-z₀)≤cap) :
    let T := nativeCayleyDiskChart r ρ q
    T '' S⊆nativeHoferRoundSeamConcentrationBlock r ρ (δ/4) cap (T z₀) := by
  dsimp only
  rintro _ ⟨z,hz,rfl⟩
  have hL : z.1<0 := by linarith only [hδ,hDeep z hz]
  refine ⟨(native_cayley_cartesian_bijective_open hr hρ q hq).mapsTo hL,?_,?_⟩
  · exact (native_hofer_Cayley_original_distance_le_rescaled hr hρ q hq hL.le hz₀.le).trans
      (mul_comm ρ cap ▸ mul_le_mul_of_nonneg_left (hNear z hz) hρ.le)
  · exact native_hofer_Cayley_original_depth_ge_one_quarter_scale hr hρ hδ hsmall
      q hq z (hDeep z hz) (hR z hz)

#print axioms native_hofer_Cayley_original_distance_exact
#print axioms native_hofer_Cayley_original_distance_le_rescaled
#print axioms native_hofer_Cayley_original_radius_square_deficit_exact
#print axioms native_hofer_Cayley_original_depth_ge_one_quarter_scale
#print axioms native_hofer_Cayley_patch_maps_into_exact_original_near_depth_block
end CannasHarness.Smooth.Ch11HoferNativeBoundary
