import CannasHarness.Chapter30MarkedPicardBallSelfMap
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Topology.MetricSpace.Cauchy

/-! Actual recursively generated Banach-ball iterates. The uniform
Cauchy estimate is proved by a finite geometric tail, and the actual
pointwise limits are uniformly attained on the whole closed clock. -/

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 390000

noncomputable section
namespace Cannas.ActualCoisotropicAffine
open Set Filter
open scoped Topology

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
local notation "I" => (Icc (0 : ℝ) 1)
local notation "q" => (1/4 : ℝ)

def markedPicardSteps (F : X × ℝ → X) (p : X) : ℕ → ℝ → X
  | 0 => fun _ => p
  | n+1 => markedPicardUpdate F p (markedPicardSteps F p n)

@[simp] theorem marked_picard_steps_zero (F : X × ℝ → X) (p : X) :
    markedPicardSteps F p 0 = fun _ => p := rfl

@[simp] theorem marked_picard_steps_succ (F : X × ℝ → X) (p : X) (n : ℕ) :
    markedPicardSteps F p (n+1) = markedPicardUpdate F p (markedPicardSteps F p n) := rfl

def markedPicardLimit (F : X × ℝ → X) (p : X) (t : ℝ) : X :=
  limUnder atTop (fun n : ℕ => markedPicardSteps F p n t)

variable [CompleteSpace X]

theorem MarkedPicardBallWindow.steps_path
    {F : X × ℝ → X} {D : Set (X × ℝ)} {c : X} {r : ℝ} (W : MarkedPicardBallWindow F D c r)
    {p : X} (hp : p ∈ Metric.closedBall c (r/2)) (n : ℕ) :
    MarkedPicardBallPath c r (markedPicardSteps F p n) := by
  induction n with
  | zero =>
    rw [marked_picard_steps_zero]
    exact ⟨continuousOn_const,fun _ _ =>
      Metric.closedBall_subset_closedBall (by linarith only [W.radiusPos]) hp⟩
  | succ n ih =>
    rw [marked_picard_steps_succ]
    exact W.update_self_map ih hp

theorem MarkedPicardBallWindow.steps_adjacent
    {F : X × ℝ → X} {D : Set (X × ℝ)} {c : X} {r : ℝ} (W : MarkedPicardBallWindow F D c r)
    {p : X} (hp : p ∈ Metric.closedBall c (r/2)) (n : ℕ) :
    ∀ t ∈ I, ‖markedPicardSteps F p (n+1) t-markedPicardSteps F p n t‖ ≤ r/4*q^n := by
  induction n with
  | zero =>
    intro t ht
    have hu := W.update_displacement (W.steps_path hp 0) p ht
    have hbound : t*(r/4) ≤ r/4 :=
      mul_le_of_le_one_left (by positivity [W.radiusPos]) ht.2
    simpa only [marked_picard_steps_zero,marked_picard_steps_succ,pow_zero,mul_one] using
      hu.trans hbound
  | succ n ih =>
    intro t ht
    have hN : 0 ≤ r/4*q^n := by positivity [W.radiusPos]
    have hbound := W.update_quarter_bound (W.steps_path hp (n+1)) (W.steps_path hp n)
      hN ih p ht
    change ‖markedPicardUpdate F p (markedPicardSteps F p (n+1)) t -
      markedPicardUpdate F p (markedPicardSteps F p n) t‖ ≤ r/4*q^(n+1)
    calc
      _ ≤ q*(r/4*q^n) := hbound
      _ = _ := by rw [pow_succ]; ring

theorem MarkedPicardBallWindow.steps_finite_geometric_tail
    {F : X × ℝ → X} {D : Set (X × ℝ)} {c : X} {r : ℝ} (W : MarkedPicardBallWindow F D c r)
    {p : X} (hp : p ∈ Metric.closedBall c (r/2)) (n k : ℕ) {t : ℝ} (ht : t ∈ I) :
    ‖markedPicardSteps F p (n+k) t-markedPicardSteps F p n t‖ ≤ r/3*q^n*(1-q^k) := by
  let z : ℕ → X := fun m => markedPicardSteps F p m t
  change ‖z (n+k)-z n‖ ≤ r/3*q^n*(1-q^k)
  induction k with
  | zero => simp
  | succ k ih =>
    change ‖z (n+k+1)-z n‖ ≤ r/3*q^n*(1-q^(k+1))
    have hh : ‖z (n+k+1)-z (n+k)‖ ≤ r/4*q^(n+k) := W.steps_adjacent hp (n+k) t ht
    calc
      _ ≤ ‖z (n+k+1)-z (n+k)‖ + ‖z (n+k)-z n‖ := by
        simpa only [dist_eq_norm] using dist_triangle (z (n+k+1)) (z (n+k)) (z n)
      _ ≤ r/4*q^(n+k) + r/3*q^n*(1-q^k) := add_le_add hh ih
      _ = _ := by rw [pow_add,pow_succ]; ring

theorem MarkedPicardBallWindow.steps_tail_bound
    {F : X × ℝ → X} {D : Set (X × ℝ)} {c : X} {r : ℝ} (W : MarkedPicardBallWindow F D c r)
    {p : X} (hp : p ∈ Metric.closedBall c (r/2)) {n m : ℕ} (hnm : n ≤ m)
    {t : ℝ} (ht : t ∈ I) :
    ‖markedPicardSteps F p m t-markedPicardSteps F p n t‖ ≤ r/3*q^n := by
  have hh := W.steps_finite_geometric_tail hp n (m-n) ht
  rw [Nat.add_sub_of_le hnm] at hh
  exact hh.trans (mul_le_of_le_one_right (by positivity [W.radiusPos]) (sub_le_self 1 (by positivity)))

theorem MarkedPicardBallWindow.steps_uniform_cauchy
    {F : X × ℝ → X} {D : Set (X × ℝ)} {c : X} {r : ℝ} (W : MarkedPicardBallWindow F D c r)
    {p : X} (hp : p ∈ Metric.closedBall c (r/2)) :
    UniformCauchySeqOn (markedPicardSteps F p) atTop I := by
  have hPow : Tendsto (fun n : ℕ => q^n) atTop (𝓝 (0:ℝ)) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  have hTail : Tendsto (fun n : ℕ => r/3*q^n) atTop (𝓝 (0:ℝ)) := by
    simpa only [mul_zero] using hPow.const_mul (r/3)
  rw [Metric.uniformCauchySeqOn_iff]
  intro ε hε
  obtain ⟨N,hN⟩ := eventually_atTop.1 ((tendsto_order.1 hTail).2 ε hε)
  refine ⟨N,fun m hm n hn t ht => ?_⟩
  rw [dist_eq_norm]
  rcases le_total m n with hh|hh
  · rw [norm_sub_rev]
    exact (W.steps_tail_bound hp hh ht).trans_lt (hN m hm)
  · exact (W.steps_tail_bound hp hh ht).trans_lt (hN n hn)

theorem MarkedPicardBallWindow.steps_uniform_limit
    {F : X × ℝ → X} {D : Set (X × ℝ)} {c : X} {r : ℝ} (W : MarkedPicardBallWindow F D c r)
    {p : X} (hp : p ∈ Metric.closedBall c (r/2)) :
    TendstoUniformlyOn (markedPicardSteps F p) (markedPicardLimit F p) atTop I := by
  have hc := W.steps_uniform_cauchy hp
  refine hc.tendstoUniformlyOn_of_tendsto (fun t ht => ?_)
  have hCt : CauchySeq (fun n : ℕ => markedPicardSteps F p n t) := by
    rw [Metric.cauchySeq_iff]
    intro ε hε
    obtain ⟨N,hN⟩ := (Metric.uniformCauchySeqOn_iff.1 hc) ε hε
    exact ⟨N,fun m hm n hn => hN m hm n hn t ht⟩
  exact tendsto_nhds_limUnder (cauchySeq_tendsto_of_complete hCt)

theorem MarkedPicardBallWindow.limit_path
    {F : X × ℝ → X} {D : Set (X × ℝ)} {c : X} {r : ℝ} (W : MarkedPicardBallWindow F D c r)
    {p : X} (hp : p ∈ Metric.closedBall c (r/2)) :
    MarkedPicardBallPath c r (markedPicardLimit F p) := by
  have hU := W.steps_uniform_limit hp
  refine ⟨hU.continuousOn (Eventually.of_forall fun n => (W.steps_path hp n).1).frequently,?_⟩
  intro t ht
  exact Metric.isClosed_closedBall.mem_of_tendsto (hU.tendsto_at ht)
    (Eventually.of_forall fun n => (W.steps_path hp n).2 ht)

end Cannas.ActualCoisotropicAffine
