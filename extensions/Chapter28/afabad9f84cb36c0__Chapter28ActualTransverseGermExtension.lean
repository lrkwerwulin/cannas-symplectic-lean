import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Analysis.Calculus.DifferentialForm.Basic

set_option autoImplicit false
set_option quotPrecheck false
set_option warningAsError true
noncomputable section
open Set Filter Function
open scoped ContDiff Topology
namespace CannasHarness.Chapter28ActualTransverseGermExtension

variable {Y K : Type}
  [NormedAddCommGroup Y] [NormedSpace ℝ Y] [FiniteDimensional ℝ Y]
  [NormedAddCommGroup K] [NormedSpace ℝ K]

/-- A verified smooth extension of the literal germ, using an
explicit bump supported strictly in the original smooth domain.
No smoothness of the given total function outside its ball is used. -/
theorem exists_actualSmoothExtensionOnSmallerBall
    (f:Y→K) (c:Y) (r:ℝ) (hr:0<r) (hf:ContDiffOn ℝ ∞ f (Metric.ball c r)) :
    ∃s>0, s<r ∧ ∃F:Y→K, ContDiff ℝ ∞ F ∧ HasCompactSupport F ∧ EqOn F f (Metric.ball c s) := by
  have hs : 0<r/4 := by positivity
  have hR : 0<r/2 := half_pos hr
  let b : ContDiffBump c := ⟨r/4,r/2,hs,by linarith⟩
  let F : Y→K := fun y↦b y • f y
  have hbR : b.rOut=r/2 := rfl
  have hbS : b.rIn=r/4 := rfl
  have hB (y:Y) (hy:y∉Metric.closedBall c (r/2)) : F y=0 := by
    have hd : b.rOut≤dist y c := by
      rw [hbR]
      exact le_of_lt (lt_of_not_ge hy)
    simp [F,b.zero_of_le_dist hd]
  have hF : ContDiff ℝ ∞ F := by
    apply contDiff_iff_contDiffAt.mpr
    intro y
    by_cases hy:y∈Metric.ball c r
    · exact b.contDiffAt.smul ((hf y hy).contDiffAt (Metric.isOpen_ball.mem_nhds hy))
    · have hD : y∉Metric.closedBall c (r/2) := fun hy'↦
        hy ((Metric.closedBall_subset_ball (div_lt_self hr (by norm_num))) hy')
      exact contDiffAt_const.congr_of_eventuallyEq
        (eventuallyEq_of_mem (Metric.isClosed_closedBall.isOpen_compl.mem_nhds hD) hB)
  have hK : HasCompactSupport F := by
    change IsCompact (closure (Function.support F))
    exact (isCompact_closedBall c (r/2)).of_isClosed_subset isClosed_closure
      (closure_minimal (fun y hy↦by by_contra hn; exact hy (hB y hn)) Metric.isClosed_closedBall)
  refine ⟨r/4,hs,div_lt_self hr (by norm_num),F,hF,hK,?_⟩
  intro y hy
  have hb := b.one_of_mem_closedBall (Metric.ball_subset_closedBall (show y∈Metric.ball c b.rIn from hbS ▸ hy))
  change b y • f y=f y
  rw [hb,one_smul]

end CannasHarness.Chapter28ActualTransverseGermExtension
