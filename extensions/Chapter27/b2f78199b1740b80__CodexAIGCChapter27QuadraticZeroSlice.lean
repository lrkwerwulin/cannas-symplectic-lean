import Mathlib.Analysis.Convex.PathConnected
import Mathlib.Analysis.Normed.Module.Convex
import Mathlib.LinearAlgebra.QuadraticForm.Basic

/-! The centered zero level in a sufficiently small quadratic product chart.
This does not require a signature hypothesis. -/

namespace CannasHarness.Chapter27QuadraticZeroSlice

open Set Metric

variable {K N : Type*}
  [NormedAddCommGroup K] [NormedSpace ℝ K]
  [NormedAddCommGroup N] [NormedSpace ℝ N]

def zeroSlice (Q : QuadraticForm ℝ N) (r : ℝ) : Set (K × N) :=
  {x ∈ ball 0 r | Q x.2 = 0}

theorem zeroSlice_starConvex (Q : QuadraticForm ℝ N) {r : ℝ} (hr : 0 < r) :
    StarConvex ℝ (0 : K × N) (zeroSlice Q r) := by
  intro y hy a b ha hb hab
  have h0 : (0 : K × N) ∈ ball 0 r := mem_ball_self hr
  refine ⟨convex_ball (0 : K × N) r h0 hy.1 ha hb hab, ?_⟩
  change Q ((a • (0 : K × N) + b • y).2) = 0
  rw [smul_zero, zero_add]
  change Q (b • y.2) = 0
  rw [Q.map_smul, hy.2, smul_zero]

theorem zeroSlice_isPathConnected (Q : QuadraticForm ℝ N) {r : ℝ} (hr : 0 < r) :
    IsPathConnected (zeroSlice (K := K) Q r) :=
  (zeroSlice_starConvex Q hr).isPathConnected ⟨mem_ball_self hr, Q.map_zero⟩

end CannasHarness.Chapter27QuadraticZeroSlice
