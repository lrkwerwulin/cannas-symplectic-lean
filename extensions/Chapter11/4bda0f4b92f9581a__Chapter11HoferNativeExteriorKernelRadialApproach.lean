import CannasHarness.Chapter11HoferNativeExteriorHarmonicDiskKernel

/-! The actual exterior pole approaches the actual same original
boundary point along its outward radial ray. There is pointwise
interior convergence of the normalized kernel and uniform decay
along distant parts of the genuine circle. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 21000000
noncomputable section
open Set Filter Metric
open scoped Topology
namespace CannasHarness.Smooth.Ch11HoferNativeBoundary
open Ch11HoferEnergy Ch11HoferNativeDisk Ch11HoferNativeBubble Ch11HoferCharacteristicDisk
local notation "P" => CylinderModel
local notation "cx" => Complex.equivRealProdCLM.symm
local notation "k" => nativeHoferTurn

def nativeHoferExteriorRadialPole (p : P) (n : ℕ) : ℂ :=
  ((1+((n:ℝ)+1)⁻¹:ℝ):ℂ)*cx p

theorem native_hofer_exterior_radial_pole_is_strictly_outside
    {r : ℝ} (hr : 0<r) {p : P} (hp : p∈nativeRoundBoundary r) (n : ℕ) :
    r<‖nativeHoferExteriorRadialPole p n‖ := by
  have hi : 0<((n:ℝ)+1)⁻¹ := inv_pos.mpr (by positivity)
  have hSum : 0<1+((n:ℝ)+1)⁻¹ := add_pos zero_lt_one hi
  unfold nativeHoferExteriorRadialPole
  rw [norm_mul,native_round_circle_complex_norm hr hp,Complex.norm_real,Real.norm_eq_abs,
    abs_of_pos hSum,add_mul,one_mul]
  exact lt_add_of_pos_right r (mul_pos hi hr)

theorem native_hofer_exterior_radial_pole_tendsto_actual_boundary (p : P) :
    Tendsto (nativeHoferExteriorRadialPole p) atTop (𝓝 (cx p)) := by
  have h0 : Tendsto (fun n : ℕ=>(n:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have h1 : Tendsto (fun n : ℕ=>(n:ℝ)+1) atTop atTop := by
    apply Filter.tendsto_atTop.2
    intro x
    filter_upwards [(Filter.tendsto_atTop.1 h0) x] with n hn
    linarith only [hn]
  have hi : Tendsto (fun n : ℕ=>((n:ℝ)+1)⁻¹) atTop (𝓝 0) :=
    (tendsto_inv_atTop_zero.comp h1)
  have hA : Tendsto (fun n : ℕ=>1+((n:ℝ)+1)⁻¹) atTop (𝓝 (1:ℝ)) := by
    simpa only [add_zero] using (tendsto_const_nhds (x:=(1:ℝ))).add hi
  have hC : Tendsto (fun n : ℕ=>((1+((n:ℝ)+1)⁻¹:ℝ):ℂ)) atTop (𝓝 ((1:ℝ):ℂ)) :=
    Complex.continuous_ofReal.continuousAt.tendsto.comp hA
  change Tendsto (fun n : ℕ=>((1+((n:ℝ)+1)⁻¹:ℝ):ℂ)*cx p) atTop (𝓝 (cx p))
  simpa only [Complex.ofReal_one,one_mul] using hC.mul_const (cx p)

theorem native_hofer_exterior_disk_test_radial_pointwise_interior_limit
    {r : ℝ} (hr : 0<r) {p y : P} (hp : p∈nativeRoundBoundary r) (hy : y∈nativeHoferRoundDisk r) :
    Tendsto (fun n=>nativeHoferExteriorDiskTest (nativeHoferExteriorRadialPole p n) y/(k*r))
      atTop (𝓝 (nativeHoferRoundBoundaryPoissonWeight r p y)) := by
  let z := cx p
  let Z := nativeHoferExteriorRadialPole p
  have hz : Tendsto Z atTop (𝓝 z) := native_hofer_exterior_radial_pole_tendsto_actual_boundary p
  have hY : nativeHoferRadiusSq y<r^2 := hy
  have hP : nativeHoferRadiusSq p=r^2 := hp
  have hNe : z-cx y≠0 := sub_ne_zero.mpr (by
    intro he
    have hp' : p=y := Complex.equivRealProdCLM.symm.injective he
    exact hY.ne (hp' ▸ hP))
  have hNum : Tendsto (fun n=>‖Z n‖^2-‖cx y‖^2) atTop
      (𝓝 (‖z‖^2-‖cx y‖^2)) := (hz.norm.pow 2).sub_const _
  have hDen : Tendsto (fun n=>‖Z n-cx y‖^2) atTop (𝓝 (‖z-cx y‖^2)) :=
    (hz.sub_const (cx y)).norm.pow 2
  have hN := ((hNum.div hDen (pow_ne_zero _ (norm_ne_zero_iff.mpr hNe))).div_const (k*r))
  have hD : ‖z-cx y‖^2=nativeHoferRadiusSq (y-p) := by
    rw [native_round_radius_sq_of_prod,map_sub]
    exact congrArg (fun t : ℝ=>t^2) (norm_sub_rev _ _)
  have hn : ((‖z‖^2-‖cx y‖^2)/‖z-cx y‖^2)/(k*r)=nativeHoferRoundBoundaryPoissonWeight r p y := by
    rw [show ‖z‖=r from native_round_circle_complex_norm hr hp,hD,←native_round_radius_sq_of_prod]
    unfold nativeHoferRoundBoundaryPoissonWeight
    rw [div_div,mul_comm (nativeHoferRadiusSq (y-p))]
  rw [hn] at hN
  apply hN.congr
  intro n
  rw [native_hofer_exterior_disk_test_exact_ratio]
  rfl

theorem native_hofer_exterior_disk_test_radial_uniform_off_actual_boundary_point
    {r : ℝ} (hr : 0<r) {p : P} (hp : p∈nativeRoundBoundary r)
    {δ η : ℝ} (hδ : 0<δ) (hη : 0<η) :
    ∀ᶠ n in atTop,∀ y∈nativeRoundBoundary r,δ≤‖cx y-cx p‖→
      nativeHoferExteriorDiskTest (nativeHoferExteriorRadialPole p n) y≤η := by
  let Z := nativeHoferExteriorRadialPole p
  let z := cx p
  have hz : Tendsto Z atTop (𝓝 z) := native_hofer_exterior_radial_pole_tendsto_actual_boundary p
  have hP : ‖z‖=r := native_round_circle_complex_norm hr hp
  have hN : Tendsto (fun n=>‖Z n‖^2-r^2) atTop (𝓝 0) := by
    have h := (hz.norm.pow 2).sub_const (r^2)
    change Tendsto (fun n=>‖Z n‖^2-r^2) atTop (𝓝 (‖z‖^2-r^2)) at h
    rw [hP,sub_self] at h
    exact h
  have hClose : ∀ᶠ n in atTop,‖Z n-z‖<δ/2 := by
    simpa only [dist_eq_norm] using (Metric.tendsto_nhds.1 hz) (δ/2) (by positivity)
  have hNum : ∀ᶠ n in atTop,‖Z n‖^2-r^2<η*(δ/2)^2 :=
    (tendsto_order.1 hN).2 _ (by positivity)
  filter_upwards [hClose,hNum] with n hn hc
  intro y hy hOff
  have hY := native_round_circle_complex_norm hr hy
  have hGap : δ/2≤‖Z n-cx y‖ := by
    have hc' : ‖cx y-z‖≤‖Z n-cx y‖+‖Z n-z‖ := by
      calc
        _=‖z-cx y‖ := norm_sub_rev _ _
        _≤‖z-Z n‖+‖Z n-cx y‖ := by
          have he : z-cx y=(z-Z n)+(Z n-cx y) := by abel
          rw [he]
          exact norm_add_le _ _
        _=_ := by rw [norm_sub_rev z (Z n),add_comm]
    change δ≤‖cx y-z‖ at hOff
    linarith only [hc',hn,hOff]
  have hSq := (sq_le_sq₀ (by positivity : 0≤δ/2) (norm_nonneg (Z n-cx y))).mpr hGap
  have hPos : 0<‖Z n-cx y‖^2 := sq_pos_of_pos ((by positivity : 0<δ/2).trans_le hGap)
  change nativeHoferExteriorDiskTest (Z n) y≤η
  rw [native_hofer_exterior_disk_test_exact_ratio,hY]
  apply (div_le_iff₀ hPos).mpr
  exact hc.le.trans (mul_le_mul_of_nonneg_left hSq hη.le)

#print axioms native_hofer_exterior_radial_pole_is_strictly_outside
#print axioms native_hofer_exterior_radial_pole_tendsto_actual_boundary
#print axioms native_hofer_exterior_disk_test_radial_pointwise_interior_limit
#print axioms native_hofer_exterior_disk_test_radial_uniform_off_actual_boundary_point
end CannasHarness.Smooth.Ch11HoferNativeBoundary
