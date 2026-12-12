import CannasHarness.Chapter19ActualHW14FiniteFlatten

/-! The sum of the piece lengths is literally the full interval integral;
the actual derivative can differ at the finite junctions without changing
the integral. The assembled path was not assumed to be smooth. -/

set_option autoImplicit false
set_option warningAsError true
noncomputable section
open Set Filter Topology MeasureTheory
open scoped ContDiff Manifold Interval BigOperators

namespace CannasHarness.Smooth.Ch19HW14

private theorem partition_integral_sum {f : ℝ → ℝ} {n : ℕ}
    (t : Fin (n+1) → ℝ)
    (h : ∀ i : Fin n, IntervalIntegrable f volume (t i.castSucc) (t i.succ)) :
    IntervalIntegrable f volume (t 0) (t (Fin.last n)) ∧
      (∫ x in t 0..t (Fin.last n), f x) =
      ∑ i : Fin n, ∫ x in t i.castSucc..t i.succ, f x := by
  induction n with
  | zero => simp
  | succ n ih =>
    let p : Fin (n+1) → ℝ := fun j => t j.castSucc
    have hidx (j : Fin n) : j.succ.castSucc = j.castSucc.succ := Fin.ext rfl
    have hp (j : Fin n) : IntervalIntegrable f volume (p j.castSucc) (p j.succ) := by
      simpa only [p,hidx] using h j.castSucc
    obtain ⟨hL,hIL⟩ := ih p hp
    have hR : IntervalIntegrable f volume (p (Fin.last n)) (t (Fin.last (n+1))) := by
      simpa only [p,Fin.succ_last] using h (Fin.last n)
    refine ⟨hL.trans hR,?_⟩
    change (∫ x in p 0..t (Fin.last (n+1)), f x) = _
    rw [← intervalIntegral.integral_add_adjacent_intervals hL hR,hIL,Fin.sum_univ_castSucc]
    simp only [p,hidx,Fin.succ_last]

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M] [T2Space M]
local notation "IR" => 𝓘(ℝ,ℝ)
local notation "IE" => 𝓘(ℝ,E)

omit [FiniteDimensional ℝ E] [T2Space M] in
private theorem bookSpeed_eq_on_inner {a b c d : ℝ} (hac : a ≤ c) (hdb : d ≤ b)
    (G : SmoothRiemannianMetric E M) (γ : ℝ → M) :
    EqOn (bookSpeed G γ c d) (bookSpeed G γ a b) (Ioo c d) := by
  intro x hx
  have hn : Icc c d ∈ 𝓝 x := Icc_mem_nhds hx.1 hx.2
  have hN : Icc a b ∈ 𝓝 x := Icc_mem_nhds (hac.trans_lt hx.1) (hx.2.trans_le hdb)
  simp only [bookSpeed,bookSpeedSquared,bookVelocity,mfderivWithin_of_mem_nhds hn,
    mfderivWithin_of_mem_nhds hN]

theorem bookArcLength_from_every_piecewise_smooth_partition (G : SmoothRiemannianMetric E M)
    (γ : ℝ → M) {n : ℕ} (t : Fin (n+1) → ℝ) (hm : StrictMono t)
    (hγ : ∀ i : Fin n, ContMDiffOn IR IE ∞ γ (Icc (t i.castSucc) (t i.succ))) :
    bookArcLength G γ (t 0) (t (Fin.last n)) =
      ∑ i : Fin n, bookArcLength G γ (t i.castSucc) (t i.succ) := by
  let a := t 0
  let b := t (Fin.last n)
  let s := bookSpeed G γ a b
  have hlt (i : Fin n) : t i.castSucc < t i.succ := hm (show i.castSucc < i.succ from Fin.castSucc_lt_succ)
  have heq (i : Fin n) : EqOn (bookSpeed G γ (t i.castSucc) (t i.succ)) s
      (Ioo (t i.castSucc) (t i.succ)) :=
    bookSpeed_eq_on_inner (hm.monotone (Fin.zero_le _)) (hm.monotone (Fin.le_last _)) G γ
  have hint (i : Fin n) : IntervalIntegrable s volume (t i.castSucc) (t i.succ) := by
    apply ((bookSpeed_continuousOn G γ (hlt i) (hγ i)).intervalIntegrable_of_Icc
      (μ := volume) (hlt i).le).congr_uIoo
    rw [uIoo_of_le (hlt i).le]
    exact heq i
  change (∫ x in t 0..t (Fin.last n), s x) = _
  rw [(partition_integral_sum t hint).2]
  apply Finset.sum_congr rfl
  intro i _
  unfold bookArcLength
  exact intervalIntegral.integral_congr_Ioo_of_le (hlt i).le (heq i).symm

#print axioms bookArcLength_from_every_piecewise_smooth_partition

end CannasHarness.Smooth.Ch19HW14
