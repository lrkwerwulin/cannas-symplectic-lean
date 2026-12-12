import CannasHarness.Chapter28SmoothGaugeLogLift
import CannasHarness.Chapter28CircleCalibratedExponential
import CannasHarness.Chapter28OriginalCircleCriticalLocus
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct

/-! Extend a genuine ORIGINAL smooth local Circle-valued overlap phase
to a global smooth Circle phase, agreeing on a smaller interval and
IDENTICALLY ONE away from a compact subinterval. The logarithm, real
phase and smooth cutoff are all constructed; no lift is supplied. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 2600000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Filter Topology Metric
open scoped ContDiff Manifold
namespace CannasHarness.Chapter28CircleLocalGaugeCutoff
open CannasHarness.Chapter29IntervalResidualAction
open CannasHarness.Chapter29IntervalResidualSmooth
open CannasHarness.Chapter29IntervalResidualHamiltonian
open CannasHarness.Chapter29IntervalResidualFullMomentMap
open CannasHarness.Chapter28OriginalCircleCriticalLocus
open CannasHarness.Chapter28CircleCalibratedExponential
open CannasHarness.Chapter28SmoothGaugeLogLift
local notation "RI" => 𝓘(ℝ,ℝ)
local notation "CI" => 𝓘(ℝ,CircleModel)

/-- A smooth real function on a neighborhood of the topological support
can actually be cut off; its arbitrary values outside that neighborhood
create NO hidden smoothness assumption. -/
theorem bump_mul_local_contDiff (c : ℝ) (B : ContDiffBump c) (f : ℝ → ℝ)
    (U : Set ℝ) (hU : IsOpen U) (hBU : closedBall c B.rOut ⊆ U)
    (hf : ContDiffOn ℝ ∞ f U) : ContDiff ℝ ∞ (fun t ↦ B t*f t) := by
  rw [contDiff_iff_contDiffAt]
  intro t
  by_cases ht : t ∈ U
  · exact B.contDiffAt.mul ((hf t ht).contDiffAt (hU.mem_nhds ht))
  · have htB : t ∉ tsupport B := by
      rw [B.tsupport_eq]
      exact fun h ↦ ht (hBU h)
    have hZero : B =ᶠ[nhds t] (0 : ℝ → ℝ) :=
      notMem_tsupport_iff_eventuallyEq.mp htB
    apply (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq
    filter_upwards [hZero] with s hs
    change B s = 0 at hs
    rw [hs,zero_mul]

/-- A native C∞ local Circle phase has a CONSTRUCTED globally smooth
cutoff extension. Both radii and a closed support band inside the
ORIGINAL open domain are outputs. The original native Circle atlas and
period-one exponential are retained; no logarithm is an input. -/
theorem exists_smooth_circleGauge_cutoff (h : ℝ → Circle) (J : Set ℝ) (hJ : IsOpen J)
    (hh : ContMDiffOn RI CI ∞ h J) (c : ℝ) (hc : c ∈ J) :
    ∃ (r R : ℝ), 0 < r ∧ r < R ∧ closedBall c R ⊆ J ∧
      ∃ γ : ℝ → Circle, ContMDiff RI CI ∞ γ ∧
        EqOn γ h (closedBall c r) ∧
        (∀ t : ℝ, R ≤ dist t c → γ t = 1) := by
  obtain ⟨ρ,hρ,hρJ,k,hk,_hk0,hLog⟩ :=
    exists_ball_smoothGaugeLogLift circleCalibratedExponential h hJ hh c hc
  obtain ⟨s,hs⟩ := unitPeriodCircle_surjective (h c)
  let f : ℝ → ℝ := fun t ↦ unitLieCoordinate (k t)+s
  have hf : ContDiffOn ℝ ∞ f (ball c ρ) :=
    (unitLieCoordinate.contDiff.comp_contDiffOn hk).add contDiffOn_const
  let B : ContDiffBump c := ⟨ρ/3,2*ρ/3,by linarith,by linarith⟩
  have hBρ : closedBall c B.rOut ⊆ ball c ρ := by
    intro t ht
    change dist t c < ρ
    have ht' : dist t c ≤ 2*ρ/3 := ht
    linarith
  have hCut : ContDiff ℝ ∞ (fun t ↦ B t*f t) :=
    bump_mul_local_contDiff c B f (ball c ρ) isOpen_ball hBρ hf
  let γ : ℝ → Circle := fun t ↦ unitPeriodCircle (B t*f t)
  have hγ : ContMDiff RI CI ∞ γ := unitPeriodCircle_contMDiff.comp hCut.contMDiff
  refine ⟨B.rIn,B.rOut,B.rIn_pos,B.rIn_lt_rOut,fun t ht ↦ hρJ (hBρ ht),γ,hγ,?_,?_⟩
  · intro t ht
    have htρ : t ∈ ball c ρ := hBρ (closedBall_subset_closedBall B.rIn_lt_rOut.le ht)
    change unitPeriodCircle (B t*f t) = h t
    rw [B.one_of_mem_closedBall ht,one_mul]
    change unitPeriodCircle (unitLieCoordinate (k t)+s) = h t
    rw [unitPeriodCircle_add,hs]
    exact (hLog t htρ).symm
  · intro t ht
    change unitPeriodCircle (B t*f t) = 1
    rw [B.zero_of_le_dist ht,zero_mul,unitPeriodCircle_zero]

end CannasHarness.Chapter28CircleLocalGaugeCutoff
