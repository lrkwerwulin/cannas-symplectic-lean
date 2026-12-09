import CannasHarness.Chapter04ArcLength
import CannasHarness.Chapter04MetricSpeed
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-! # Actual arc-length additivity over a finite piecewise-smooth partition

At a point strictly inside one piece the full and restricted
within-interval manifold derivatives coincide. No equality of those
derivatives at the corner is assumed. The interval integral and its
integrability may ignore the finitely many endpoints. -/

set_option autoImplicit false
noncomputable section
open scoped ContDiff Manifold Topology BigOperators
open Set MeasureTheory
open CannasHarness.Smooth.Ch04ArcLength
open CannasHarness.Smooth.Ch04MetricSpeed

namespace CannasHarness.Smooth.Ch04LengthPartition

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace M] [ChartedSpace E M]

local notation "IBase" => 𝓘(ℝ, E)
local notation "IReal" => 𝓘(ℝ, ℝ)

/-- The number stored at the `k`-th knot, held at the final knot
outside its original finite domain. This is only an index extension. -/
def knotsNat {n : ℕ} (knots : Fin (n + 1) → ℝ) (k : ℕ) : ℝ :=
  knots ⟨min k n, Nat.lt_succ_of_le (min_le_right _ _)⟩

theorem knotsNat_eq {n : ℕ} (knots : Fin (n + 1) → ℝ) {k : ℕ} (hk : k ≤ n) :
    knotsNat knots k = knots ⟨k, Nat.lt_succ_of_le hk⟩ := by
  unfold knotsNat
  apply congrArg knots
  apply Fin.ext
  exact min_eq_left hk

theorem knotsNat_zero {n : ℕ} (knots : Fin (n + 1) → ℝ) :
    knotsNat knots 0 = knots 0 := by
  have he : (⟨0, Nat.zero_lt_succ n⟩ : Fin (n + 1)) = 0 := Fin.ext (by simp)
  exact (knotsNat_eq knots (Nat.zero_le n)).trans (congrArg knots he)

theorem knotsNat_last {n : ℕ} (knots : Fin (n + 1) → ℝ) :
    knotsNat knots n = knots (Fin.last n) :=
  knotsNat_eq knots le_rfl

/-- A genuine interval derivative does not depend on the ambient time
interval at a point in the interior of the selected piece. -/
theorem speed_restrict_interior (g : RiemannianMetric E M) (gamma : ℝ → M) {a b c d t : ℝ}
    (hac : a ≤ c) (hdb : d ≤ b) (ht : t ∈ Ioo c d) :
    intervalSpeed g gamma a b t = intervalSpeed g gamma c d t := by
  have htFull : Icc a b ∈ 𝓝 t :=
    Icc_mem_nhds (hac.trans_lt ht.1) (ht.2.trans_le hdb)
  have htPart : Icc c d ∈ 𝓝 t := Icc_mem_nhds ht.1 ht.2
  have hDfull : (mfderivWithin IReal IBase gamma (Icc a b) t : ℝ →L[ℝ] E) =
      (mfderiv IReal IBase gamma t : ℝ →L[ℝ] E) := mfderivWithin_of_mem_nhds htFull
  have hDpart : (mfderivWithin IReal IBase gamma (Icc c d) t : ℝ →L[ℝ] E) =
      (mfderiv IReal IBase gamma t : ℝ →L[ℝ] E) := mfderivWithin_of_mem_nhds htPart
  have hv : intervalVelocity (E := E) gamma a b t = intervalVelocity (E := E) gamma c d t :=
    congrArg (fun D : ℝ →L[ℝ] E ↦ D (1 : ℝ)) (hDfull.trans hDpart.symm)
  exact congrArg (fun v : E ↦ metricNorm (E := E) g (gamma t) v) hv

/-- Length on a subinterval of the book's actual ambient speed agrees
with its own interval-defined arc length, with no corner hypothesis. -/
theorem integral_speed_over_piece (g : RiemannianMetric E M) (gamma : ℝ → M)
    {a b c d : ℝ} (hac : a ≤ c) (hcd : c ≤ d) (hdb : d ≤ b) :
    (∫ t in c..d, intervalSpeed g gamma a b t) = intervalArcLength g gamma c d := by
  apply intervalIntegral.integral_congr_Ioo_of_le hcd
  intro t ht
  exact speed_restrict_interior g gamma hac hdb ht

variable [FiniteDimensional ℝ E] [T2Space M] [IsManifold 𝓘(ℝ, E) ∞ M]

/-- The within-piece speed is continuous even where its velocity is zero. -/
theorem piece_speed_continuous (g : SmoothRiemannianMetric E M) (gamma : ℝ → M)
    {c d : ℝ} (hcd : c < d) (h : ContMDiffOn IReal IBase ∞ gamma (Icc c d)) :
    ContinuousOn (intervalSpeed g.metric gamma c d) (Icc c d) :=
  Real.continuous_sqrt.comp_continuousOn (intervalMetricSquare_smooth g gamma hcd h).continuousOn

/-- The actual ambient speed is integrable on every genuinely smooth
piece, even if it fails to be continuous at a partition point. -/
theorem ambient_speed_intervalIntegrable (g : SmoothRiemannianMetric E M) (gamma : ℝ → M)
    {a b c d : ℝ} (hac : a ≤ c) (hcd : c < d) (hdb : d ≤ b)
    (h : ContMDiffOn IReal IBase ∞ gamma (Icc c d)) :
    IntervalIntegrable (intervalSpeed g.metric gamma a b) volume c d := by
  have hi : IntervalIntegrable (intervalSpeed g.metric gamma c d) volume c d :=
    (piece_speed_continuous g gamma hcd h).intervalIntegrable_of_Icc hcd.le
  apply hi.congr_uIoo
  rw [uIoo_of_le hcd.le]
  intro t ht
  exact (speed_restrict_interior g.metric gamma hac hdb ht).symm

/-- Exact finite additivity on the old book carrier of strict
partition knots. No condition at a seam is added to the original
piecewise smoothness hypotheses. -/
theorem intervalArcLength_fin_partition (g : SmoothRiemannianMetric E M) (gamma : ℝ → M)
    {n : ℕ} (knots : Fin (n + 1) → ℝ) (hmono : StrictMono knots)
    (h : ∀ i : Fin n, ContMDiffOn IReal IBase ∞ gamma (Icc (knots i.castSucc) (knots i.succ))) :
    intervalArcLength g.metric gamma (knots 0) (knots (Fin.last n)) =
      ∑ k ∈ Finset.range n, intervalArcLength g.metric gamma (knotsNat knots k) (knotsNat knots (k + 1)) := by
  let l := knots 0
  let r := knots (Fin.last n)
  let s := intervalSpeed g.metric gamma l r
  have hp (k : ℕ) (hk : k < n) :
      IntervalIntegrable s volume (knotsNat knots k) (knotsNat knots (k + 1)) ∧
      (∫ t in knotsNat knots k..knotsNat knots (k + 1), s t) =
        intervalArcLength g.metric gamma (knotsNat knots k) (knotsNat knots (k + 1)) := by
    let i : Fin n := ⟨k, hk⟩
    have hki : knotsNat knots k = knots i.castSucc := knotsNat_eq knots hk.le
    have hks : knotsNat knots (k + 1) = knots i.succ := knotsNat_eq knots (Nat.succ_le_of_lt hk)
    have ha : l ≤ knots i.castSucc := hmono.monotone (Fin.zero_le _)
    have hm : knots i.castSucc < knots i.succ := hmono i.castSucc_lt_succ
    have hb : knots i.succ ≤ r := hmono.monotone (Fin.le_last _)
    rw [hki, hks]
    exact ⟨ambient_speed_intervalIntegrable g gamma ha hm hb (h i),
      integral_speed_over_piece g.metric gamma ha hm.le hb⟩
  have hsum := intervalIntegral.sum_integral_adjacent_intervals (a := knotsNat knots)
    (f := s) (μ := volume) (fun k hk ↦ (hp k hk).1)
  rw [knotsNat_zero, knotsNat_last] at hsum
  calc
    _ = ∑ k ∈ Finset.range n, ∫ t in knotsNat knots k..knotsNat knots (k + 1), s t := hsum.symm
    _ = _ := Finset.sum_congr rfl (fun k hk ↦ (hp k (Finset.mem_range.mp hk)).2)

end CannasHarness.Smooth.Ch04LengthPartition
