import CannasHarness.Chapter07ActualBorelTailControl
import Mathlib.Analysis.Calculus.SmoothSeries

/-! Actual smooth sum of the tuned time-dilated compact terms.
All full space-time derivatives admit actual summable uniform bounds,
so infinite summation commutes with the whole iterated derivative. -/
set_option autoImplicit false
set_option warningAsError true
noncomputable section
open Set Filter Topology Function
open scoped ContDiff BigOperators

namespace CannasHarness.Chapter07ActualBorelSmoothSeries
open Chapter07ActualBorelTailControl
variable {E V : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V]
local notation "P" => ℝ×E

/-- Construct the scales, the summable derivative majorants, and the
actual resulting C∞ series; no limit regularity premise is given. -/
theorem exists_actual_smooth_borel_scaled_sum (g : ℕ→P→V)
    (hg : ∀ n,ContDiff ℝ ∞ (g n)) (hc : ∀ n,HasCompactSupport (g n)) :
    ∃ δ : ℕ→ℝ,
      (∀n,0<δ n∧δ n≤(1/2:ℝ)^n) ∧
      ContDiff ℝ ∞ (fun z=>∑' n,borelScaled (g n) n (δ n) z) ∧
      ∀ (k : ℕ) (z : P),
        (Summable fun n=>iteratedFDeriv ℝ k (borelScaled (g n) n (δ n)) z) ∧
        iteratedFDeriv ℝ k (fun q=>∑' n,borelScaled (g n) n (δ n) q) z =
          ∑' n,iteratedFDeriv ℝ k (borelScaled (g n) n (δ n)) z := by
  choose δ hδ hδU hδD using fun n=>exists_actual_borel_scale (g n) (hg n) (hc n) n
  choose C hC hCD using fun n k=>exists_uniform_compact_derivative_bound (hg n) (hc n) k
  let f : ℕ→P→V := fun n=>borelScaled (g n) n (δ n)
  let b : ℕ→ℕ→ℝ := fun k n=>
    if k<n then (1/2:ℝ)^n else (δ n)^n*(C n k*((δ n)⁻¹)^k)
  have hGeo : Summable (fun n : ℕ=>(1/2:ℝ)^n) := summable_geometric_of_lt_one (by norm_num) (by norm_num)
  have hB (k : ℕ) : Summable (b k) := by
    apply (summable_nat_add_iff (f:=b k) (k+1)).mp
    have h := (summable_nat_add_iff (f:=fun n : ℕ=>(1/2:ℝ)^n) (k+1)).mpr hGeo
    apply h.congr
    intro n
    simp [b,show k<n+(k+1) by omega]
  have hF (n : ℕ) : ContDiff ℝ ∞ (f n) := borelScaled_smooth (g n) (hg n) n (δ n)
  have hFD (k n : ℕ) (z : P) : ‖iteratedFDeriv ℝ k (f n) z‖≤b k n := by
    by_cases h : k<n
    · rw [show b k n=(1/2:ℝ)^n from if_pos h]
      exact hδD n k h z
    · rw [show b k n=(δ n)^n*(C n k*((δ n)⁻¹)^k) from if_neg h]
      have hδ1 : δ n≤1 := (hδU n).trans (pow_le_one₀ (by norm_num) (by norm_num))
      exact borelScaled_derivative_le_general (hg n) (hδ n) hδ1 (hC n k) (hCD n k) z
  refine ⟨δ,fun n=>⟨hδ n,hδU n⟩,?_,?_⟩
  · exact contDiff_tsum hF (fun k _=>hB k) (fun k n z _=>hFD k n z)
  · intro k z
    refine ⟨Summable.of_norm_bounded (hB k) (fun n=>hFD k n z),?_⟩
    exact iteratedFDeriv_tsum_apply hF (fun k _=>hB k) (fun k n z _=>hFD k n z) le_top z

#print axioms exists_actual_smooth_borel_scaled_sum
end CannasHarness.Chapter07ActualBorelSmoothSeries
