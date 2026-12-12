import CannasHarness.Chapter11HoferNativeBishopCayleyOriginalFixedHeight

/-! On the actual round closed disk, an unweighted genuine maximum
may occur on the circle. Move a distance less than its reciprocal
to an actual interior point while retaining more than half its
size. This yields a bound of two on the whole original closed disk,
not merely on a ball whose radius is the distance to its boundary. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 9000000
noncomputable section
open Set Metric Filter Function
open scoped Topology
namespace CannasHarness.Smooth.Ch11HoferNativeBubble
open Ch11HoferEnergy Ch11HoferNativeDisk
local notation "P" => CylinderModel

theorem native_hofer_unweighted_closed_disk_interior_near_max
    {r : ℝ} (hr : 0<r) (g : P→ℝ)
    (hG : ContinuousOn g (nativeHoferRoundClosedDisk r))
    (q : P) (hq : q∈nativeHoferRoundClosedDisk r) (hq₀ : 0<g q) :
    ∃ m∈nativeHoferRoundClosedDisk r,∃ b∈nativeHoferRoundDisk r,
      IsMaxOn g (nativeHoferRoundClosedDisk r) m ∧ 0<g m ∧
      g m/2<g b ∧ g b≤g m ∧ dist b m<(g m)⁻¹ := by
  let D := nativeHoferRoundDisk r
  let K := nativeHoferRoundClosedDisk r
  obtain ⟨m,hm,hMax⟩ := (native_hofer_round_closed_disk_isCompact hr.le).exists_isMaxOn ⟨q,hq⟩ hG
  have hm₀ : 0<g m := hq₀.trans_le (hMax hq)
  have hmD : m∈closure D := (native_round_disk_closure hr).symm ▸ hm
  letI : NeBot (𝓝[D] m) := mem_closure_iff_nhdsWithin_neBot.mp hmD
  have hGain : ∀ᶠ z in 𝓝[K] m,g m/2<g z :=
    (hG m hm).tendsto (Ioi_mem_nhds (half_lt_self hm₀))
  have hGain' := hGain.filter_mono (nhdsWithin_mono m (native_hofer_round_disk_subset_closed r))
  have hDist : ∀ᶠ z in 𝓝[D] m,dist z m<(g m)⁻¹ :=
    mem_nhdsWithin_of_mem_nhds (ball_mem_nhds m (inv_pos.mpr hm₀))
  have hDI : ∀ᶠ z in 𝓝[D] m,z∈D := self_mem_nhdsWithin
  obtain ⟨b,hb,hG',hd⟩ := (hDI.and (hGain'.and hDist)).exists
  exact ⟨m,hm,b,hb,hMax,hm₀,hG',hMax (native_hofer_round_disk_subset_closed r hb),hd⟩

structure NativeHoferUnweightedDiskSelection (r : ℝ) (g : ℕ→P→ℝ) where
  tail : ℕ
  maximum : ℕ→P
  center : ℕ→P
  scale : ℕ→ℝ
  maximum_mem : ∀ n,maximum n∈nativeHoferRoundClosedDisk r
  center_inside : ∀ n,center n∈nativeHoferRoundDisk r
  exact_max : ∀ n,IsMaxOn (g (n+tail)) (nativeHoferRoundClosedDisk r) (maximum n)
  max_pos : ∀ n,0<g (n+tail) (maximum n)
  retained_half : ∀ n,g (n+tail) (maximum n)/2<g (n+tail) (center n)
  close_to_max : ∀ n,dist (center n) (maximum n)<(g (n+tail) (maximum n))⁻¹
  scale_def : ∀ n,scale n=(g (n+tail) (center n))⁻¹
  scale_pos : ∀ n,0<scale n
  scale_zero : Tendsto scale atTop (𝓝 0)
  center_normalized : ∀ n,scale n*g (n+tail) (center n)=1
  full_closed_disk_cap : ∀ n z,z∈nativeHoferRoundClosedDisk r→scale n*g (n+tail) z≤2

theorem native_hofer_unweighted_closed_disk_family_selection
    {r : ℝ} (hr : 0<r) (g : ℕ→P→ℝ) (hG : ∀ n,ContinuousOn (g n) (nativeHoferRoundClosedDisk r))
    (q : ℕ→P) (hq : ∀ n,q n∈nativeHoferRoundClosedDisk r)
    (hBlow : Tendsto (fun n=>g n (q n)) atTop atTop) :
    Nonempty (NativeHoferUnweightedDiskSelection r g) := by
  obtain ⟨N,hN⟩ := eventually_atTop.mp (hBlow.eventually (eventually_gt_atTop (0:ℝ)))
  choose m hm b hb hMax hm₀ hRet hsmall hNear using fun n : ℕ =>
    native_hofer_unweighted_closed_disk_interior_near_max hr (g (n+N)) (hG (n+N)) (q (n+N)) (hq (n+N))
      (hN (n+N) (Nat.le_add_left _ _))
  let ρ := fun n=>(g (n+N) (b n))⁻¹
  have hB (n : ℕ) : 0<g (n+N) (b n) := (half_pos (hm₀ n)).trans (hRet n)
  have hShift : Tendsto (fun n : ℕ=>n+N) atTop atTop :=
    tendsto_atTop_mono (fun n=>Nat.le_add_right n _) tendsto_id
  have hBlow' : Tendsto (fun n=>g (n+N) (b n)) atTop atTop := by
    apply tendsto_atTop_mono _ ((hBlow.comp hShift).atTop_div_const (show 0<(2:ℝ) by norm_num))
    intro n
    exact (div_le_div_of_nonneg_right (hMax n (hq (n+N))) (by norm_num)).trans (hRet n).le
  refine ⟨⟨N,m,b,ρ,hm,hb,hMax,hm₀,hRet,hNear,fun _=>rfl,fun n=>inv_pos.mpr (hB n),
    tendsto_inv_atTop_zero.comp hBlow',fun n=>inv_mul_cancel₀ (hB n).ne',?_⟩⟩
  intro n z hz
  have hN' : g (n+N) (z)≤2*g (n+N) (b n) := (hMax n hz).trans (by linarith [hRet n])
  exact (mul_le_mul_of_nonneg_left hN' (inv_nonneg.mpr (hB n).le)).trans_eq
    (by rw [mul_left_comm,inv_mul_cancel₀ (hB n).ne',mul_one])

theorem NativeHoferUnweightedDiskSelection.scaled_center_distance_comparison
    {r : ℝ} {g : ℕ→P→ℝ} (S : NativeHoferUnweightedDiskSelection r g) (n : ℕ) :
    let d := nativeRoundBoundaryDist r
    let M := g (n+S.tail) (S.maximum n)
    d (S.center n)/S.scale n≤d (S.maximum n)*M+1 ∧
      d (S.maximum n)*M≤2*(d (S.center n)/S.scale n)+1 := by
  let d := nativeRoundBoundaryDist r
  let m := S.maximum n
  let b := S.center n
  let M := g (n+S.tail) m
  let B := g (n+S.tail) b
  have hm : 0<M := S.max_pos n
  have hbM : B≤M := S.exact_max n (native_hofer_round_disk_subset_closed r (S.center_inside n))
  have hmB : M≤2*B := by linarith [S.retained_half n]
  have hNear : dist b m*M≤1 :=
    ((mul_lt_mul_of_pos_right (S.close_to_max n) hm).trans_eq (inv_mul_cancel₀ hm.ne')).le
  have hL : d b≤d m+dist b m := infDist_le_infDist_add_dist
  have hR : d m≤d b+dist b m := by
    change infDist m (nativeRoundBoundary r) ≤ infDist b (nativeRoundBoundary r)+dist b m
    rw [dist_comm b m]
    exact infDist_le_infDist_add_dist
  have hBd : 0≤d b := infDist_nonneg
  dsimp only
  rw [S.scale_def n,div_inv_eq_mul]
  constructor
  · calc
      d b*B≤d b*M := mul_le_mul_of_nonneg_left hbM hBd
      _≤(d m+dist b m)*M := mul_le_mul_of_nonneg_right hL hm.le
      _≤d m*M+1 := by rw [add_mul]; exact add_le_add le_rfl hNear
  · calc
      d m*M≤(d b+dist b m)*M := mul_le_mul_of_nonneg_right hR hm.le
      _=d b*M+dist b m*M := add_mul _ _ _
      _≤d b*(2*B)+1 := add_le_add (mul_le_mul_of_nonneg_left hmB hBd) hNear
      _=2*(d b*B)+1 := by ring

#print axioms native_hofer_unweighted_closed_disk_interior_near_max
#print axioms native_hofer_unweighted_closed_disk_family_selection
#print axioms NativeHoferUnweightedDiskSelection.scaled_center_distance_comparison
end CannasHarness.Smooth.Ch11HoferNativeBubble
