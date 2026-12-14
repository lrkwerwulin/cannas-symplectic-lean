import CannasHarness.Chapter30MarkedPicardIterates

/-! The uniform limit of the genuine fixed-initial Picard iterates
is a fixed point of the literal signed endpoint integral operator.
Its closed-clock ODE is derived by the already checked native FTC. -/

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 350000

noncomputable section
namespace Cannas.ActualCoisotropicAffine
open Set Filter
open scoped Topology

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
local notation "I" => (Icc (0 : ℝ) 1)
local notation "q" => (1/4 : ℝ)

theorem MarkedPicardBallWindow.limit_quantitative
    {F : X × ℝ → X} {D : Set (X × ℝ)} {c : X} {r : ℝ} (W : MarkedPicardBallWindow F D c r)
    {p : X} (hp : p ∈ Metric.closedBall c (r/2)) (n : ℕ) {t : ℝ} (ht : t ∈ I) :
    ‖markedPicardLimit F p t-markedPicardSteps F p n t‖ ≤ r/3*q^n := by
  have hU : TendstoUniformlyOn (markedPicardSteps F p) (markedPicardLimit F p) atTop I :=
    W.steps_uniform_limit hp
  have hPoint : Tendsto (fun m : ℕ => markedPicardSteps F p m t)
      atTop (𝓝 (markedPicardLimit F p t)) := hU.tendsto_at ht
  let z := markedPicardSteps F p n t
  have hFix : Tendsto (fun _ : ℕ => z) atTop (𝓝 z) := tendsto_const_nhds
  apply le_of_tendsto (hPoint.sub hFix).norm
  filter_upwards [eventually_ge_atTop n] with m hm
  exact W.steps_tail_bound hp hm ht

theorem MarkedPicardBallWindow.limit_integral_fixed_point
    {F : X × ℝ → X} {D : Set (X × ℝ)} {c : X} {r : ℝ} (W : MarkedPicardBallWindow F D c r)
    {p : X} (hp : p ∈ Metric.closedBall c (r/2)) :
    EqOn (markedPicardLimit F p) (markedPicardUpdate F p (markedPicardLimit F p)) I := by
  let path := markedPicardLimit F p
  let steps := markedPicardSteps F p
  have hP : MarkedPicardBallPath c r path := W.limit_path hp
  have hU : TendstoUniformlyOn steps path atTop I := W.steps_uniform_limit hp
  intro t ht
  have hOperation : Tendsto (fun n : ℕ => markedPicardUpdate F p (steps n) t) atTop
      (𝓝 (markedPicardUpdate F p path t)) := by
    rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨N,hN⟩ := eventually_atTop.1 (Metric.tendstoUniformlyOn_iff.1 hU ε hε)
    refine ⟨N,fun n hn => ?_⟩
    have hclose (u : ℝ) (hu : u ∈ I) : ‖steps n u-path u‖ ≤ ε := by
      have hd := (hN n hn u hu).le
      rwa [dist_comm,dist_eq_norm] at hd
    have hb := W.update_quarter_bound (W.steps_path hp n) hP hε.le hclose p ht
    rw [dist_eq_norm]
    exact hb.trans_lt (by linarith only [hε])
  have htend : Tendsto (fun n : ℕ => steps n t) atTop (𝓝 (path t)) := hU.tendsto_at ht
  have hNext : Tendsto (fun n : ℕ => markedPicardUpdate F p (steps n) t) atTop
      (𝓝 (path t)) := by
    change Tendsto (fun n : ℕ => steps (n+1) t) atTop (𝓝 (path t))
    exact htend.comp (tendsto_add_atTop_nat 1)
  exact tendsto_nhds_unique hNext hOperation

/-- This is an actual initialized zero-to-one solution, not a
conditional statement about an arbitrarily supplied candidate. -/
theorem MarkedPicardBallWindow.limit_solves_unit
    {F : X × ℝ → X} {D : Set (X × ℝ)} {c : X} {r : ℝ} (W : MarkedPicardBallWindow F D c r)
    {p : X} (hp : p ∈ Metric.closedBall c (r/2)) :
    markedPicardLimit F p 0 = p ∧
      MarkedPicardBallPath c r (markedPicardLimit F p) ∧
      markedUnitCurveSolves F (markedPicardLimit F p) := by
  have hP := W.limit_path hp
  have hFix := W.limit_integral_fixed_point hp
  refine ⟨(hFix (show (0:ℝ) ∈ I by norm_num)).trans (marked_picard_update_zero F p _),hP,?_⟩
  intro t ht
  exact (marked_picard_update_hasDerivWithinAt W.continuous hP.1 (W.path_in_domain hP)
    p ht).congr hFix (hFix ht)

end Cannas.ActualCoisotropicAffine
