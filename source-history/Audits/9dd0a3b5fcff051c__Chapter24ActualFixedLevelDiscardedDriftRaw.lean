import CannasHarness.Chapter24ActualFixedLevelDiscardedDrift

set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set
open scoped ContDiff

namespace CannasHarness.Chapter24ActualFixedLevelDiscardedDriftRaw
open Chapter24ActualDarbouxReductionRows Chapter24ActualFixedLevelDiscardedDrift

theorem original_last_momentum_partial_descends_on_actual_Ured_raw {n : ℕ}
    (U : Set (Full n)) (hU : IsOpen U) (H : Full n → ℝ) (hH : ContDiffOn ℝ ∞ H U)
    (hzero : ∀ z ∈ U, fderiv ℝ H z (((0 : N n),1),((0 : N n),0)) = 0)
    (c : ℝ) (hconn : ∀ r : Reduced n, IsPreconnected {a : ℝ | ((r.1,a),(r.2,c)) ∈ U}) :
    let Ured : Set (Reduced n) := {r | ∃ a : ℝ, ((r.1,a),(r.2,c)) ∈ U}
    let dLast (z : Full n) := fderiv ℝ H z (((0 : N n),0),((0 : N n),1))
    ∃ V : Reduced n → ℝ, ContDiffOn ℝ ∞ V Ured ∧
      (∀ (r : Reduced n) (a : ℝ), ((r.1,a),(r.2,c)) ∈ U → V r = dLast ((r.1,a),(r.2,c))) ∧
      ∀ W : Reduced n → ℝ,
        (∀ (r : Reduced n) (a : ℝ), ((r.1,a),(r.2,c)) ∈ U → W r = dLast ((r.1,a),(r.2,c))) →
        EqOn W V Ured := by
  exact actual_fixed_level_smooth_discarded_drift hU H hH hzero c hconn

theorem original_full_derivative_from_fixed_level_data_raw {n : ℕ}
    (U : Set (Full n)) (hU : IsOpen U) (H : Full n → ℝ) (hH : ContDiffOn ℝ ∞ H U)
    (hzero : ∀ z ∈ U, fderiv ℝ H z (((0 : N n),1),((0 : N n),0)) = 0)
    (c : ℝ) (K V : Reduced n → ℝ)
    (hK : ∀ (q : Reduced n) (b : ℝ), ((q.1,b),(q.2,c)) ∈ U → K q = H ((q.1,b),(q.2,c)))
    (hV : ∀ (q : Reduced n) (b : ℝ), ((q.1,b),(q.2,c)) ∈ U →
      V q = fderiv ℝ H ((q.1,b),(q.2,c)) (((0 : N n),0),((0 : N n),1)))
    (r Y : Reduced n) (a : ℝ) (ha : ((r.1,a),(r.2,c)) ∈ U)
    (hY : ∀ v, reducedDarboux Y v = fderiv ℝ K r v) (w : Full n) :
    reducedDarboux Y (w.1.1,w.2.1) + V r * w.2.2 =
      fderiv ℝ H ((r.1,a),(r.2,c)) w := by
  simpa only [fullDarboux,retained,mul_zero,sub_zero,Prod.mk.eta,fixedSlice] using
    actual_fixed_level_hamilton_pairing hU H hH hzero K V c hK hV r Y a ha hY w

#print axioms original_last_momentum_partial_descends_on_actual_Ured_raw
#print axioms original_full_derivative_from_fixed_level_data_raw
end CannasHarness.Chapter24ActualFixedLevelDiscardedDriftRaw
