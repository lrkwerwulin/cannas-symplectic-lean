import CannasHarness.Chapter30ActualTransverseCompleteFlow

/-! The literal compact Moser buffer: the clock velocity is one
on the full closed unit interval and is compactly supported
strictly inside the independently established [-1,2] pencil. -/
set_option autoImplicit false
set_option warningAsError true
noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace CannasHarness.Smooth.Ch30ActualCompactMoser

def actualMoserClockBump : ContDiffBump (0:ℝ) :=
  ⟨3/4,5/4,by norm_num,by norm_num⟩

def actualMoserClockWeight (s : ℝ) : ℝ := actualMoserClockBump (s-1/2)

theorem actual_moser_clock_weight_contDiff : ContDiff ℝ ∞ actualMoserClockWeight :=
  actualMoserClockBump.contDiff.comp (contDiff_id.sub contDiff_const)

theorem actual_moser_clock_weight_one (s : ℝ) (hs : s∈Icc (0:ℝ) 1) :
    actualMoserClockWeight s=1 := by
  apply actualMoserClockBump.one_of_mem_closedBall
  rw [Metric.mem_closedBall,Real.dist_eq,sub_zero,abs_le]
  change -(3/4:ℝ)≤s-1/2 ∧ s-1/2≤3/4
  exact ⟨by linarith [hs.1],by linarith [hs.2]⟩

theorem actual_moser_clock_weight_zero_off (s : ℝ) (hs : s∉Icc (-3/4:ℝ) (7/4)) :
    actualMoserClockWeight s=0 := by
  apply actualMoserClockBump.zero_of_le_dist
  rw [Real.dist_eq,sub_zero]
  change (5/4:ℝ)≤|s-1/2|
  by_contra hn
  have h := abs_lt.mp (lt_of_not_ge hn)
  exact hs ⟨by linarith [h.1],by linarith [h.2]⟩

theorem actual_moser_clock_support_buffer :
    Icc (-3/4:ℝ) (7/4) ⊆ Ioo (-1:ℝ) 2 :=
  fun _ hs=>⟨by linarith [hs.1],by linarith [hs.2]⟩

#print axioms actual_moser_clock_weight_one
#print axioms actual_moser_clock_weight_zero_off
end CannasHarness.Smooth.Ch30ActualCompactMoser
