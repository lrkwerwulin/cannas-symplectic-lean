import CannasHarness.Chapter11HoferNativeRoundDiskBoundaryDistance
import CannasHarness.Chapter11HoferNativeAffineBubbleRadiusExhaustion

/-! A weighted derivative-size maximum in the actual fixed closed
round disk selects a center whose half-distance neighborhood has
rescaled size at most two. Genuine weighted divergence yields
exhaustion after discarding an explicitly finite initial segment. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4300000
noncomputable section
open Set Filter Metric
open scoped Topology
namespace CannasHarness.Smooth.Ch11HoferNativeBubble
open Ch11HoferEnergy Ch11HoferNativeDisk
local notation "P" => CylinderModel

theorem native_weighted_disk_select {r : ℝ} (hr : 0<r) (g : P→ℝ)
    (hg : ContinuousOn g (nativeHoferRoundClosedDisk r))
    (hg0 : ∀ z∈nativeHoferRoundClosedDisk r,0≤g z)
    (q : P) (hq : q∈nativeHoferRoundDisk r) (hQ : 0<nativeRoundBoundaryDist r q*g q) :
    ∃ b∈nativeHoferRoundDisk r,
      IsMaxOn (fun z=>nativeRoundBoundaryDist r z*g z) (nativeHoferRoundClosedDisk r) b ∧
      0<g b ∧
      ball b (nativeRoundBoundaryDist r b/2)⊆nativeHoferRoundDisk r ∧
      (g b)⁻¹*g b=1 ∧
      ∀ z∈ball b (nativeRoundBoundaryDist r b/2), (g b)⁻¹*g z≤2 := by
  let D := nativeHoferRoundDisk r
  let K := nativeHoferRoundClosedDisk r
  let d := nativeRoundBoundaryDist r
  have hqK : q∈K := native_hofer_round_disk_subset_closed r hq
  obtain ⟨b,hbK,hb⟩ := (native_hofer_round_closed_disk_isCompact hr.le).exists_isMaxOn
    ⟨q,hqK⟩ ((native_round_boundary_dist_continuous r).continuousOn.mul hg)
  have hPos : 0<d b*g b := hQ.trans_le (hb hqK)
  have hdB : 0<d b := by
    by_contra! h
    exact hPos.not_ge (mul_nonpos_of_nonpos_of_nonneg h (hg0 b hbK))
  have hgB : 0<g b := by
    by_contra! h
    exact hPos.not_ge (mul_nonpos_of_nonneg_of_nonpos hdB.le h)
  have hbD : b∈D := by
    by_contra h
    exact hdB.ne' ((native_round_boundary_dist_eq_compl hbK).trans
      (infDist_zero_of_mem (show b∈Dᶜ from h)))
  have hBall : ball b (d b/2)⊆D := by
    rw [show d b=infDist b Dᶜ from native_round_boundary_dist_eq_compl hbK]
    exact (ball_subset_ball (half_le_self (infDist_nonneg (s:=Dᶜ)))).trans
      ball_infDist_compl_subset
  refine ⟨b,hbD,hb,hgB,hBall,inv_mul_cancel₀ hgB.ne',?_⟩
  intro z hz
  have hzK : z∈K := native_hofer_round_disk_subset_closed r (hBall hz)
  have hL : d b≤d z+dist b z := infDist_le_infDist_add_dist
  have hzD : dist b z<d b/2 := mem_ball'.mp hz
  have hDz : d b/2≤d z := by linarith
  have hgL : d z*g z≤d b*g b := hb hzK
  have hB : (d b/2)*g z≤d b*g b := (mul_le_mul_of_nonneg_right hDz (hg0 z hzK)).trans hgL
  have hgyz : g z≤2*g b := by
    have hA := (le_div_iff₀ (half_pos hdB)).mpr (by simpa only [mul_comm] using hB :
      g z*(d b/2)≤d b*g b)
    calc
      g z≤d b*g b/(d b/2) := hA
      _=2*g b := by field_simp
  calc
    (g b)⁻¹*g z≤(g b)⁻¹*(2*g b) := mul_le_mul_of_nonneg_left hgyz (inv_nonneg.mpr hgB.le)
    _=2 := by rw [mul_left_comm,inv_mul_cancel₀ hgB.ne',mul_one]

theorem native_weighted_disk_tail_rescaling {r : ℝ} (hr : 0<r)
    (g : ℕ→P→ℝ) (hg : ∀ n,ContinuousOn (g n) (nativeHoferRoundClosedDisk r))
    (hg0 : ∀ n z,z∈nativeHoferRoundClosedDisk r→0≤g n z)
    (q : ℕ→P) (hq : ∀ n,q n∈nativeHoferRoundDisk r)
    (hDiv : Tendsto (fun n=>nativeRoundBoundaryDist r (q n)*g n (q n)) atTop atTop) :
    ∃ N : ℕ, ∃ b : ℕ→P, ∃ ρ δ : ℕ→ℝ,
      (∀ n,b n∈nativeHoferRoundDisk r ∧
        IsMaxOn (fun z=>nativeRoundBoundaryDist r z*g (n+N) z) (nativeHoferRoundClosedDisk r) (b n) ∧
        0<ρ n ∧ ρ n=(g (n+N) (b n))⁻¹ ∧ δ n=nativeRoundBoundaryDist r (b n)/2 ∧
        ball (b n) (δ n)⊆nativeHoferRoundDisk r ∧
        ρ n*g (n+N) (b n)=1 ∧
        (∀ z∈ball (b n) (δ n),ρ n*g (n+N) z≤2)) ∧
      Tendsto ρ atTop (𝓝 0) ∧ Tendsto (fun n=>δ n/ρ n) atTop atTop ∧
      (∀ L : ℝ,∀ᶠ n : ℕ in atTop,closedBall (0:P) L⊆
        nativeBubbleAffine (b n) (ρ n) ⁻¹' nativeHoferRoundDisk r) := by
  let d := nativeRoundBoundaryDist r
  obtain ⟨N,hN⟩ := eventually_atTop.mp (hDiv.eventually (eventually_gt_atTop (0:ℝ)))
  have h0 (n : ℕ) : 0<d (q (n+N))*g (n+N) (q (n+N)) := hN _ (Nat.le_add_left N n)
  choose b hb hMax hG hBall hOne hLe using fun n : ℕ=>
    native_weighted_disk_select hr (g (n+N)) (hg (n+N)) (hg0 (n+N))
      (q (n+N)) (hq (n+N)) (h0 n)
  let ρ : ℕ→ℝ := fun n=>(g (n+N) (b n))⁻¹
  let δ : ℕ→ℝ := fun n=>d (b n)/2
  have hρ (n : ℕ) : 0<ρ n := inv_pos.mpr (hG n)
  have hShift : Tendsto (fun n : ℕ=>n+N) atTop atTop :=
    tendsto_atTop_mono (fun n=>Nat.le_add_right n N) tendsto_id
  have hT : Tendsto (fun n=>d (q (n+N))*g (n+N) (q (n+N))) atTop atTop :=
    hDiv.comp hShift
  have hT' : Tendsto (fun n=>(d (q (n+N))*g (n+N) (q (n+N)))/2) atTop atTop :=
    hT.atTop_div_const (by norm_num)
  have hRatio : Tendsto (fun n=>δ n/ρ n) atTop atTop := by
    apply tendsto_atTop_mono _ hT'
    intro n
    have hM : d (q (n+N))*g (n+N) (q (n+N))≤d (b n)*g (n+N) (b n) :=
      hMax n (native_hofer_round_disk_subset_closed r (hq (n+N)))
    change (d (q (n+N))*g (n+N) (q (n+N)))/2 ≤ (d (b n)/2)/(g (n+N) (b n))⁻¹
    calc
      _≤(d (b n)*g (n+N) (b n))/2 := div_le_div_of_nonneg_right hM (by norm_num)
      _=_ := by rw [div_inv_eq_mul]; ring
  obtain ⟨p,_,hP⟩ := (native_hofer_round_closed_disk_isCompact hr.le).exists_isMaxOn
    ⟨q 0,native_hofer_round_disk_subset_closed r (hq 0)⟩
    (native_round_boundary_dist_continuous r).continuousOn
  have hDp (n : ℕ) : d (b n)≤d p := hP (native_hofer_round_disk_subset_closed r (hb n))
  have hP0 : 0<d p := (native_round_boundary_dist_pos (hb 0)).trans_le (hDp 0)
  have hW : Tendsto (fun n=>d (b n)*g (n+N) (b n)) atTop atTop :=
    tendsto_atTop_mono (fun n=>hMax n (native_hofer_round_disk_subset_closed r (hq (n+N)))) hT
  have hGT : Tendsto (fun n=>g (n+N) (b n)) atTop atTop := by
    apply tendsto_atTop_mono _ (hW.atTop_div_const hP0)
    intro n
    exact (div_le_iff₀ hP0).mpr
      ((mul_le_mul_of_nonneg_right (hDp n) (hG n).le).trans_eq (mul_comm _ _))
  have hZero : Tendsto ρ atTop (𝓝 0) := tendsto_inv_atTop_zero.comp hGT
  exact ⟨N,b,ρ,δ,fun n=>⟨hb n,hMax n,hρ n,rfl,rfl,hBall n,hOne n,hLe n⟩,
    hZero,hRatio,fun L=>native_affine_bubble_contains_every_closed_ball
      (fun _=>nativeHoferRoundDisk r) b ρ δ hρ hBall hRatio L⟩

theorem native_affine_bubble_mem_center_ball {b : P} {ρ : ℝ} (hρ : 0<ρ) (δ : ℝ) (z : P) :
    nativeBubbleAffine b ρ z∈ball b δ ↔ z∈ball (0:P) (δ/ρ) := by
  change dist (nativeBubbleAffine b ρ z) b<δ ↔ dist z (0:P)<δ/ρ
  rw [dist_zero_right,dist_eq_norm,nativeBubbleAffine,add_sub_cancel_left,norm_smul,
    Real.norm_eq_abs,abs_of_pos hρ,mul_comm]
  exact (lt_div_iff₀ hρ).symm

#print axioms native_weighted_disk_select
#print axioms native_weighted_disk_tail_rescaling
#print axioms native_affine_bubble_mem_center_ball
end CannasHarness.Smooth.Ch11HoferNativeBubble
