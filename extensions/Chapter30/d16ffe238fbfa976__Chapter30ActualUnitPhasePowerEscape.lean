import Mathlib.Analysis.Complex.Basic
import Mathlib.Data.Complex.BigOperators
import Mathlib.Algebra.Ring.GeomSum

/-! A nontrivial literal unit phase has a power in the closed set
Re ≤ 1/2, uniformly away from identity. No Lie atlas is needed. -/

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 500000
set_option Elab.async false

noncomputable section
namespace Cannas.ActualBookNearbyFree
open Finset
open scoped BigOperators

/-- If every positive contribution had real part greater than 1/2,
the geometric sum would have unbounded real part. Its norm is in fact
bounded by 2 / |z − 1|. -/
theorem actual_unit_phase_pow_visibly_nonidentity {z : ℂ}
    (hNorm : ‖z‖ = 1) (hz : z ≠ 1) :
    ∃ n : ℕ, (z ^ n).re ≤ (1/2 : ℝ) := by
  by_contra! H
  have hpos : 0 < ‖z-1‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hz)
  obtain ⟨N,hN⟩ := exists_nat_gt (4/‖z-1‖)
  let S := ∑ i ∈ range N, z ^ i
  have hsum : (N : ℝ)/2 ≤ S.re := by
    change (N : ℝ)/2 ≤ (∑ i ∈ range N, z ^ i).re
    rw [Complex.re_sum]
    have h := sum_le_sum (s:=range N) (f:=fun _ => (1/2:ℝ)) (g:=fun i => (z^i).re)
      (fun i _ => (H i).le)
    simpa [sum_const,card_range,nsmul_eq_mul,div_eq_mul_inv] using h
  have hProd : ‖S‖*‖z-1‖ = ‖z^N-1‖ :=
    (norm_mul S (z-1)).symm.trans (congrArg (fun w : ℂ => ‖w‖) (geom_sum_mul z N))
  have hUpper : ‖z^N-1‖ ≤ (2:ℝ) := by
    calc
      _ ≤ ‖z^N‖+‖(1:ℂ)‖ := norm_sub_le _ _
      _ = 2 := by simp [norm_pow,hNorm]; norm_num
  have hUpper' := mul_le_mul_of_nonneg_right
    (hsum.trans (Complex.re_le_norm S)) (norm_nonneg (z-1))
  rw [hProd] at hUpper'
  have hLarge : (4:ℝ) < (N:ℝ)*‖z-1‖ := (div_lt_iff₀ hpos).mp hN
  have hLarge' : (2:ℝ) < ((N:ℝ)/2)*‖z-1‖ := by
    calc
      (2:ℝ) = 4/2 := by norm_num
      _ < ((N:ℝ)*‖z-1‖)/2 := div_lt_div_of_pos_right hLarge (by norm_num)
      _ = ((N:ℝ)/2)*‖z-1‖ := by ring
  exact (not_lt_of_ge (hUpper'.trans hUpper)) hLarge'

end Cannas.ActualBookNearbyFree
