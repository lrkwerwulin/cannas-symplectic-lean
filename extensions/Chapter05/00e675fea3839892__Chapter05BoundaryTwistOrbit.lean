import CannasHarness.Chapter05OppositeTwistLiftCrossing
import Mathlib.Topology.Order.Compact
import Mathlib.Topology.Sequences

/-! An actual boundary lift with strict directional twist has a uniform drift.
Compactness of the fractional parts of one genuine boundary orbit gives a close
return to a nonzero integral deck translate, with the correct sign. No orbit
of an interior point is assumed to remain in a boundary collar. -/
set_option autoImplicit false
set_option warningAsError true
noncomputable section
open Set Function Filter Topology
namespace CannasHarness.Ch05BoundaryTwistOrbit
open Ch05AnnulusGraphTopology Ch05OppositeTwistLiftCrossing

def boundaryStep {e : ClosedAnnulus → ClosedAnnulus}
    (F : ActualLift e) (b : Radius) (x : ℝ) : ℝ :=
  (F.toFun (x, b)).1

def directedDisplacement {e : ClosedAnnulus → ClosedAnnulus}
    (F : ActualLift e) (s : ℤ) (p : ClosedStrip) : ℝ :=
  (s : ℝ) * ((F.toFun p).1 - p.1)

theorem continuous_directedDisplacement {e : ClosedAnnulus → ClosedAnnulus}
    (F : ActualLift e) (s : ℤ) : Continuous (directedDisplacement F s) :=
  continuous_const.mul ((continuous_fst.comp F.continuous_toFun).sub continuous_fst)

theorem directedDisplacement_boundary_periodic {e : ClosedAnnulus → ClosedAnnulus}
    (F : ActualLift e) (s : ℤ) (b : Radius) :
    Periodic (fun x => directedDisplacement F s (x, b)) 1 := by
  intro x
  change (s : ℝ) * ((F.toFun (x + 1, b)).1 - (x + 1)) =
    (s : ℝ) * ((F.toFun (x, b)).1 - x)
  have hd := congrArg Prod.fst (F.deck (x, b))
  change (F.toFun (x + 1, b)).1 = (F.toFun (x, b)).1 + 1 at hd
  rw [hd]
  ring

/-- The strict drift of a genuine period-one lift is bounded away from zero
on the entire boundary line, not merely a chosen fundamental segment. -/
theorem exists_uniform_boundary_drift {e : ClosedAnnulus → ClosedAnnulus}
    (F : ActualLift e) (s : ℤ) (b : Radius)
    (h : ∀ x, 0 < directedDisplacement F s (x, b)) :
    ∃ δ > 0, ∀ x, δ ≤ directedDisplacement F s (x, b) := by
  let f : ℝ → ℝ := fun x => directedDisplacement F s (x, b)
  have hf : Continuous f := (continuous_directedDisplacement F s).comp
    (continuous_id.prodMk continuous_const)
  obtain ⟨a, _, ha⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := 1)).exists_isMinOn
    (nonempty_Icc.mpr (by norm_num : (0 : ℝ) ≤ 1)) hf.continuousOn
  refine ⟨f a, h a, fun x => ?_⟩
  have hfrac : Int.fract x ∈ Icc (0 : ℝ) 1 :=
    ⟨Int.fract_nonneg x, (Int.fract_lt_one x).le⟩
  have hper : f (Int.fract x + ((⌊x⌋ : ℤ) : ℝ)) = f (Int.fract x) := by
    simpa only [mul_one] using
      ((directedDisplacement_boundary_periodic F s b).int_mul ⌊x⌋) (Int.fract x)
  rw [Int.fract_add_floor] at hper
  exact (ha hfrac).trans (le_of_eq hper.symm)

/-- An orbit with uniform positive angular drift returns arbitrarily close to a
strictly positive integer translate of an earlier point. This is an actual
iterate, not a step of a freely specified chain. -/
theorem exists_close_positive_deck_return (g : ℝ → ℝ) {δ : ℝ} (hδ : 0 < δ)
    (hg : ∀ x, x + δ ≤ g x) {ε : ℝ} (hε : 0 < ε) :
    ∃ x : ℝ, ∃ n : ℕ, ∃ k : ℤ,
      0 < n ∧ 0 < k ∧ |g^[n] x - (x + (k : ℝ))| < ε := by
  let a : ℕ → ℝ := fun n => g^[n] 0
  have hlower : ∀ n : ℕ, (n : ℝ) * δ ≤ a n := by
    intro n
    induction n with
    | zero => simp [a]
    | succ n ih =>
      have hs : a (n + 1) = g (a n) := Function.iterate_succ_apply' g n 0
      rw [hs]
      push_cast
      linarith [hg (a n)]
  let f : ℕ → ℝ := fun n => Int.fract (a n)
  have hf : ∀ n, f n ∈ Icc (0 : ℝ) 1 := fun n =>
    ⟨Int.fract_nonneg (a n), (Int.fract_lt_one (a n)).le⟩
  obtain ⟨v, _, φ, hφ, hv⟩ :=
    (isCompact_Icc (a := (0 : ℝ)) (b := 1)).isSeqCompact hf
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hv (ε / 2) (by positivity)
  obtain ⟨m, hm⟩ := exists_nat_gt ((a (φ N) + 2) / δ)
  let M : ℕ := max (N + 1) m
  have hNM : N < M := lt_of_lt_of_le (Nat.lt_succ_self N) (le_max_left _ _)
  let i : ℕ := φ N
  let j : ℕ := φ M
  have hij : i < j := hφ hNM
  have hmj : m ≤ j := (le_max_right _ _).trans (hφ.id_le M)
  have hdiff : a i + 2 < a j := by
    have hmul := (div_lt_iff₀ hδ).mp hm
    have hmul' : (m : ℝ) * δ ≤ (j : ℝ) * δ :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast hmj) hδ.le
    exact hmul.trans_le (hmul'.trans (hlower j))
  have hi : dist (f i) v < ε / 2 := hN N le_rfl
  have hj : dist (f j) v < ε / 2 := hN M hNM.le
  have hclose : |f j - f i| < ε := by
    rw [← Real.dist_eq]
    have htri := dist_triangle (f j) v (f i)
    rw [dist_comm v (f i)] at htri
    linarith
  let k : ℤ := ⌊a j⌋ - ⌊a i⌋
  have hk_real : (0 : ℝ) < (k : ℝ) := by
    dsimp [k]
    push_cast
    linarith [Int.floor_le (a i), Int.lt_floor_add_one (a j)]
  have hk : 0 < k := by exact_mod_cast hk_real
  have hiter : g^[j - i] (a i) = a j := by
    dsimp [a]
    rw [← Function.iterate_add_apply, Nat.sub_add_cancel hij.le]
  refine ⟨a i, j - i, k, Nat.sub_pos_of_lt hij, hk, ?_⟩
  rw [hiter]
  have heq : a j - (a i + (k : ℝ)) = f j - f i := by
    change a j - (a i + (((⌊a j⌋ - ⌊a i⌋) : ℤ) : ℝ)) =
      Int.fract (a j) - Int.fract (a i)
    rw [Int.cast_sub, Int.fract, Int.fract]
    ring
  rw [heq]
  exact hclose

private theorem iterate_of_reflected (g : ℝ → ℝ) (n : ℕ) (x : ℝ) :
    (fun y => -g (-y))^[n] x = -(g^[n] (-x)) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih, neg_neg]

/-- Both genuine directions, with an integer deck shift of the same sign. -/
theorem exists_close_directed_deck_return (g : ℝ → ℝ) (s : ℤ)
    (hs : s = 1 ∨ s = -1) {δ : ℝ} (hδ : 0 < δ)
    (hg : ∀ x, δ ≤ (s : ℝ) * (g x - x)) {ε : ℝ} (hε : 0 < ε) :
    ∃ x : ℝ, ∃ n : ℕ, ∃ k : ℤ,
      0 < n ∧ 0 < s * k ∧ |g^[n] x - (x + (k : ℝ))| < ε := by
  rcases hs with rfl | rfl
  · obtain ⟨x, n, k, hn, hk, hr⟩ := exists_close_positive_deck_return g hδ
      (fun x => by have hx := hg x; simp at hx; linarith) hε
    exact ⟨x, n, k, hn, by simpa using hk, hr⟩
  · obtain ⟨x, n, k, hn, hk, hr⟩ := exists_close_positive_deck_return
      (fun y => -g (-y)) hδ (fun x => by have hx := hg (-x); simp at hx; linarith) hε
    refine ⟨-x, n, -k, hn, by simpa using hk, ?_⟩
    rw [iterate_of_reflected] at hr
    have hdiff : g^[n] (-x) - (-x + ((-k : ℤ) : ℝ)) =
      -(-(g^[n] (-x)) - (x + (k : ℝ))) := by push_cast; ring
    rw [hdiff, abs_neg]
    exact hr

theorem iterate_lift_at_boundary {e : ClosedAnnulus → ClosedAnnulus}
    (F : ActualLift e) (b : Radius) (hb : ∀ x : ℝ, (F.toFun (x, b)).2 = b)
    (n : ℕ) (x : ℝ) :
    F.toFun^[n] (x, b) = ((boundaryStep F b)^[n] x, b) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih]
    exact Prod.ext rfl (hb _)

/-- A real lifted return near a nonzero, correctly signed deck translate of a
genuine boundary point, for every positive tolerance. -/
theorem exists_lift_boundary_deck_return {e : ClosedAnnulus → ClosedAnnulus}
    (F : ActualLift e) (s : ℤ) (hs : s = 1 ∨ s = -1) (b : Radius)
    (hb : ∀ x : ℝ, (F.toFun (x, b)).2 = b)
    (ht : ∀ x, 0 < directedDisplacement F s (x, b))
    {ε : ℝ} (hε : 0 < ε) :
    ∃ x : ℝ, ∃ n : ℕ, ∃ k : ℤ, 0 < n ∧ 0 < s * k ∧
      |(F.toFun^[n] (x, b)).1 - (x + (k : ℝ))| < ε ∧
      (F.toFun^[n] (x, b)).2 = b := by
  obtain ⟨δ, hδ, hd⟩ := exists_uniform_boundary_drift F s b ht
  obtain ⟨x, n, k, hn, hk, hr⟩ := exists_close_directed_deck_return
    (boundaryStep F b) s hs hδ hd hε
  refine ⟨x, n, k, hn, hk, ?_, ?_⟩
  · rw [iterate_lift_at_boundary F b hb n x]
    exact hr
  · rw [iterate_lift_at_boundary F b hb n x]

#print axioms exists_uniform_boundary_drift
#print axioms exists_close_positive_deck_return
#print axioms exists_close_directed_deck_return
#print axioms exists_lift_boundary_deck_return
end CannasHarness.Ch05BoundaryTwistOrbit
