import CannasHarness.Chapter30MarkedInvariantCurveControl

/-! First-order flatness of the *actual candidate trajectories*
near the original marked point. A single radius controls the
displacement-to-initial-distance ratio for all unit-clock times
and any supplied solution of the genuine marked field. No family
of such solutions is constructed. -/

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 770000

noncomputable section
namespace Cannas.ActualCoisotropicAffine
open Set
open scoped Topology

variable {G : Type*} [Group G] {E N : Type}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup N] [NormedSpace ℝ N]
  (ρ : G →* E ≃L[ℝ] E) (η : G →* N ≃L[ℝ] N)
local notation "X" => (E × N)
local notation "Two" => (X [⋀^Fin 2]→L[ℝ] ℝ)
local notation "Cov" => (X →L[ℝ] ℝ)
local notation "I" => (Icc (0:ℝ) 1)
local notation "K" => (Icc (-1:ℝ) 2)

/-- Uniform little-o estimate in its quantified metric form:
arbitrarily small relative displacement, not just a fixed
Lipschitz bound. Candidate curves are supplied but no staying
hypothesis is supplied. -/
theorem exists_actual_marked_unit_small_displacement
    {O : Set X} {B δ : X → Two} {α : X → Cov}
    (H : MarkedActualMoserPencilData ρ η O B δ α)
    {x : E} (hx : (x,(0:N)) ∈ O) {ε : ℝ} (hε : 0 < ε) :
    let c : X := (x,0)
    let F := markedRelativeMoserVector B δ α
    ∃ r > 0, ∀ γ : ℝ → X, markedUnitCurveSolves F γ →
      ‖γ 0-c‖ < r/2 → ∀ t ∈ I, ‖γ t-γ 0‖ ≤ ε*‖γ 0-c‖ := by
  let c : X := (x,0)
  let F := markedRelativeMoserVector B δ α
  let a : ℝ := min (1/4) (3*ε/4)
  have ha : 0 < a := lt_min (by norm_num) (by positivity)
  have hA : a ≤ (1/4:ℝ) := min_le_left _ _
  have hεA : a ≤ 3*ε/4 := min_le_right _ _
  obtain ⟨r,hr,_,_,hL,hSize⟩ :=
    exists_actual_marked_buffered_spatial_lipschitz ρ η H hx ha
  have hI : I ⊆ K := Icc_subset_Icc (by norm_num) (by norm_num)
  have hc : c ∈ Metric.closedBall c r := Metric.mem_closedBall_self hr.le
  have hConst : markedUnitCurveSolves F (fun _ => c) :=
    actual_marked_constant_unit_curve ρ η H hx
  refine ⟨r,hr,?_⟩
  intro γ hγ hStart
  have hSpeed (s : ℝ) (hs : s ∈ I) (hB : γ s ∈ Metric.closedBall c r) :
      ‖F (γ s,s)‖ ≤ r/4 := by
    have hh := hSize (γ s) hB s (hI hs)
    change ‖F (γ s,s)‖ ≤ a*‖γ s-c‖ at hh
    have hB' : ‖γ s-c‖ ≤ r := by
      simpa only [Metric.mem_closedBall,dist_eq_norm] using hB
    exact hh.trans ((mul_le_mul_of_nonneg_left hB' ha.le).trans (by
      have ht := mul_le_mul_of_nonneg_right hA hr.le
      linarith))
  have hStay (s : ℝ) (hs : s ∈ I) : γ s ∈ Metric.closedBall c r := by
    have hh := marked_first_hit_closedBall_barrier hr hγ hStart hSpeed s hs
    rw [Metric.mem_closedBall,dist_eq_norm]
    linarith
  have hV (s : ℝ) (hs : s ∈ I) :
      ‖F (γ s,s)-F (c,s)‖ ≤ (1/4:ℝ)*‖γ s-c‖ := by
    have hh := hL s (hI hs) (γ s) (hStay s hs) c hc
    exact hh.trans (mul_le_mul_of_nonneg_right hA (norm_nonneg _))
  have hClose (s : ℝ) (hs : s ∈ I) : ‖γ s-c‖ ≤ (4/3:ℝ)*‖γ 0-c‖ :=
    marked_unit_curve_two_time_comparison hγ hConst hV 0 (by norm_num) s hs
  have hSpeed' (s : ℝ) (hs : s ∈ I) : ‖F (γ s,s)‖ ≤ ε*‖γ 0-c‖ := by
    calc
      _ ≤ a*‖γ s-c‖ := hSize (γ s) (hStay s hs) s (hI hs)
      _ ≤ a*((4/3:ℝ)*‖γ 0-c‖) := mul_le_mul_of_nonneg_left (hClose s hs) ha.le
      _ = (a*(4/3:ℝ))*‖γ 0-c‖ := by ring
      _ ≤ ε*‖γ 0-c‖ := mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _)
  intro t ht
  have hh := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le hγ hSpeed'
    (convex_Icc (0:ℝ) 1) (by norm_num : (0:ℝ) ∈ I) ht
  have hNorm : ‖t-(0:ℝ)‖ ≤ 1 := by
    rw [sub_zero,Real.norm_eq_abs,abs_of_nonneg ht.1]
    exact ht.2
  exact hh.trans (by
    simpa only [mul_one] using
      mul_le_mul_of_nonneg_left hNorm (mul_nonneg hε.le (norm_nonneg (γ 0-c))))

end Cannas.ActualCoisotropicAffine
