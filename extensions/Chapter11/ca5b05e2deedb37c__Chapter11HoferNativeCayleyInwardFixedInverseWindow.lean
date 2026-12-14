import CannasHarness.Chapter11HoferNativeCayleyTrueNearDepth
import CannasHarness.Chapter11HoferNativeCayleyJacobian
import CannasHarness.Chapter11HoferNativeOriginalShallowStripVolume

/-! Reverse original-source control. An original near-deep window for a
moving row is contained in the true Cayley image of one fixed compact
strict-left window. The corresponding Jacobian is uniformly bounded
above by the actual row scale squared. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 22000000
noncomputable section
open Set Metric Function Filter
open scoped Topology
namespace CannasHarness.Smooth.Ch11HoferNativeBoundary
open Ch11HoferEnergy Ch11HoferNativeDisk Ch11HoferNativeBubble
local notation "P" => CylinderModel
local notation "cx" => Complex.equivRealProdCLM.symm
local notation "rad" => nativeHoferEuclideanRadius

def nativeHoferCayleyInwardFixedWindow (w δ : ℝ) : Set P :=
  closedBall (0:P) (4*w)∩{z : P | z.1≤ -δ/2}

theorem native_hofer_cayley_inward_fixed_window_compact_left {w δ : ℝ} (hδ : 0<δ) :
    IsCompact (nativeHoferCayleyInwardFixedWindow w δ) ∧
      nativeHoferCayleyInwardFixedWindow w δ⊆nativeHoferCROpenLeft := by
  refine ⟨(isCompact_closedBall (0:P) (4*w)).inter_right
    (isClosed_le continuous_fst continuous_const),?_⟩
  intro z hz
  have h : z.1≤ -δ/2 := hz.2
  exact show z.1<0 by linarith only [h,hδ]

theorem native_hofer_cayley_inward_original_window_subset_fixed_image
    {r ρ w δ : ℝ} (hr : 0<r) (hρ : 0<ρ) (hw : 0≤w)
    (hSmall : w*ρ≤r/4) (q : ℂ) (hq : ‖q‖=1) :
    let T := nativeCayleyDiskChart r ρ q
    (ball (T 0) (w*ρ)∩nativeHoferRoundDisk r)∩{y | δ*ρ≤nativeHoferOriginalInwardDepth r y}
      ⊆T '' nativeHoferCayleyInwardFixedWindow w δ := by
  let T := nativeCayleyDiskChart r ρ q
  let c := nativeCayleyScale r ρ
  have hc : 0<c := native_cayley_scale_pos hr hρ
  change _⊆T '' nativeHoferCayleyInwardFixedWindow w δ
  intro y hy
  obtain ⟨⟨hNear,hDisk⟩,hDepth⟩ := hy
  obtain ⟨z,hLeft,rfl⟩ := (native_cayley_cartesian_bijective_open hr hρ q hq).surjOn hDisk
  have hz : z.1<0 := hLeft
  let D := ‖nativeCayleyDenom c (cx z)‖
  have hD : 1≤D := native_hofer_Cayley_denominator_norm_ge_one hc.le (show (cx z).re≤0 from hz.le)
  have hD₀ : 0<D := zero_lt_one.trans_le hD
  have hDen0 : ‖nativeCayleyDenom c (cx (0:P))‖=1 := by simp [nativeCayleyDenom]
  have hExact : rad (T z-T 0)=ρ*rad z/D := by
    have h := native_hofer_Cayley_original_distance_exact hr hρ q hq (w:=(0:P)) hz.le (show (0:ℝ)≤0 from le_rfl)
    change rad (T z-T 0)=ρ*rad (z-0)/(D*‖nativeCayleyDenom c (cx (0:P))‖) at h
    simpa only [hDen0,mul_one,sub_zero] using h
  have hUpper : rad (T z-T 0)≤2*(w*ρ) := by
    change ‖cx (T z-T 0)‖≤2*(w*ρ)
    rw [map_sub]
    exact (native_hofer_original_product_and_complex_chord_bounds (T z) (T 0)).2.trans
      (mul_le_mul_of_nonneg_left (mem_ball.mp hNear).le (by norm_num))
  have hBound : rad z≤2*w*D := by
    rw [hExact,div_le_iff₀ hD₀] at hUpper
    apply le_of_mul_le_mul_left _ hρ
    calc
      _≤(2*(w*ρ))*D := hUpper
      _=ρ*(2*w*D) := by ring
  have hDenCap : D≤1+c*rad z := native_hofer_Cayley_denominator_norm_upper c hc.le (cx z)
  have hSmall' : 2*w*c≤1/2 := by
    change 2*w*(ρ/(2*r))≤1/2
    rw [←mul_div_assoc]
    apply (div_le_iff₀ (by positivity : 0<2*r)).mpr
    nlinarith only [hSmall,hr]
  have hRad : rad z≤4*w := by
    have h := hBound.trans (mul_le_mul_of_nonneg_left hDenCap (by positivity : 0≤2*w))
    have hp := mul_le_mul_of_nonneg_right hSmall' (norm_nonneg (cx z))
    change (2*w*c)*rad z≤(1/2)*rad z at hp
    nlinarith only [h,hp]
  have hProduct : ‖z‖≤rad z := by
    have h := (native_hofer_original_product_and_complex_chord_bounds z (0:P)).1
    simpa only [dist_zero_right,map_zero,sub_zero,nativeHoferEuclideanRadius] using h
  let s := rad (T z)
  have hs : 0≤s := norm_nonneg _
  have hsR : s≤r := (sq_le_sq₀ hs hr.le).mp (by
    have hd : nativeHoferRadiusSq (T z)<r^2 := hDisk
    rw [native_hofer_native_radius_sq_eq_euclidean] at hd
    exact hd.le)
  have hGap : δ*ρ≤r-s := hDepth
  have hDef : r^2-s^2=(-2*r*ρ*z.1)/D^2 :=
    native_hofer_Cayley_original_radius_square_deficit_exact hr hρ q hq hz.le
  have hDsq : 1≤D^2 := by
    have h := (sq_le_sq₀ (by norm_num : (0:ℝ)≤1) hD₀.le).mpr hD
    norm_num at h ⊢
    exact h
  have hArea : (r-s)*r≤(-2*r*ρ*z.1) := calc
    _≤(r-s)*(r+s) := mul_le_mul_of_nonneg_left (by linarith only [hs]) (sub_nonneg.mpr hsR)
    _=(-2*r*ρ*z.1)/D^2 := by rw [←hDef]; ring
    _≤_ := div_le_self (by nlinarith only [mul_nonneg (mul_pos hr hρ).le (neg_nonneg.mpr hz.le)]) hDsq
  have hStrict : z.1≤ -δ/2 := by
    have h := (mul_le_mul_of_nonneg_right hGap hr.le).trans hArea
    have hv : (r*ρ)*δ≤(r*ρ)*(-2*z.1) := by
      calc
        _=(δ*ρ)*r := by ring
        _≤-2*r*ρ*z.1 := h
        _=_ := by ring
    linarith only [le_of_mul_le_mul_left hv (mul_pos hr hρ)]
  exact ⟨z,⟨mem_closedBall_zero_iff.mpr (hProduct.trans hRad),hStrict⟩,rfl⟩

theorem native_hofer_cayley_actual_jacobian_le_original_scale_squared
    {r ρ : ℝ} (hr : 0<r) (hρ : 0<ρ) {q : ℂ} (hq : ‖q‖=1)
    (z : P) (hz : z.1≤0) :
    0<nativeCayleyChartJacobian r ρ q z ∧ nativeCayleyChartJacobian r ρ q z≤ρ^2 := by
  refine ⟨(native_cayley_chart_actual_jacobian hr hρ hq z hz).2,?_⟩
  let c := nativeCayleyScale r ρ
  let D := ‖nativeCayleyDenom c (cx z)‖
  have hD := native_hofer_Cayley_denominator_norm_ge_one (native_cayley_scale_pos hr hρ).le
    (show (cx z).re≤0 from hz)
  change 1≤D at hD
  have hDs : 1≤D^2 := by
    calc
      (1:ℝ)=1^2 := by norm_num
      _≤D^2 := (sq_le_sq₀ (by norm_num : (0:ℝ)≤1) (by linarith only [hD] : 0≤D)).mpr hD
  have hNorm : ‖nativeCayleyWorldDeriv r ρ q (cx z)‖≤ρ := by
    unfold nativeCayleyWorldDeriv nativeCayleyRescaledDeriv
    rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hρ,norm_div,norm_pow,hq]
    change ρ*(1/D^2)≤ρ
    simpa only [mul_one] using mul_le_mul_of_nonneg_left (div_le_self (by norm_num : (0:ℝ)≤1) hDs) hρ.le
  rw [nativeCayleyChartJacobian,Complex.normSq_eq_norm_sq]
  exact (sq_le_sq₀ (norm_nonneg _) hρ.le).mpr hNorm

#print axioms native_hofer_cayley_inward_fixed_window_compact_left
#print axioms native_hofer_cayley_inward_original_window_subset_fixed_image
#print axioms native_hofer_cayley_actual_jacobian_le_original_scale_squared
end CannasHarness.Smooth.Ch11HoferNativeBoundary

