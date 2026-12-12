import CannasHarness.Chapter06RiemannianUniformNormalBalls
import CannasHarness.Chapter06RiemannianPathExit

/-! The moving-base balls have genuine compact ambient carriers, open
interior, and the correct logarithm and positive boundary metric
bound even when the original chart is not centered at their base. -/

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1000000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Filter Topology
open scoped ContDiff Manifold
namespace CannasHarness.Smooth.Ch06RiemannianCoordinates

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M] [T2Space M]
local notation "IE" => 𝓘(ℝ,E)
local notation "IR" => 𝓘(ℝ,ℝ)
variable {G : SmoothRiemannianMetric E M} {p : M} {A : ActualChartSprayGerm G p} {q : E}
variable (B : ActualBasedNormalBall G p A q)

def ActualBasedNormalBall.point : E → M := (extChartAt IE p).symm ∘ B.e

def ActualBasedNormalBall.log : M → E := B.e.symm ∘ extChartAt IE p

def ActualBasedNormalBall.inside : Set M :=
  (extChartAt IE p).source ∩ (extChartAt IE p) ⁻¹' (B.e '' Metric.ball (0:E) B.radius)

def ActualBasedNormalBall.closedImage : Set M := B.point '' Metric.closedBall (0:E) B.radius

omit [T2Space M] in
lemma ActualBasedNormalBall.output_target {v : E} (hv : v ∈ Metric.closedBall (0:E) B.radius) :
    B.e v ∈ (extChartAt IE p).target := by
  rw [B.apply_eq]
  exact A.unitPhase_stays (B.closed_unit v hv) (show (1:ℝ) ∈ Ioo (-2:ℝ) 2 by constructor <;> norm_num)

omit [T2Space M] in
lemma ActualBasedNormalBall.inside_open : IsOpen B.inside :=
  (continuousOn_extChartAt (I := IE) p).isOpen_inter_preimage (isOpen_extChartAt_source p)
    (B.e.isOpen_image_of_subset_source Metric.isOpen_ball (Metric.ball_subset_closedBall.trans B.closed_source))

omit [T2Space M] in
lemma ActualBasedNormalBall.point_mem_inside {v : E} (hv : v ∈ Metric.ball (0:E) B.radius) :
    B.point v ∈ B.inside := by
  let c := extChartAt IE p
  have he := B.output_target (Metric.ball_subset_closedBall hv)
  exact ⟨c.map_target he,⟨v,hv,(c.right_inv he).symm⟩⟩

omit [T2Space M] in
lemma ActualBasedNormalBall.point_zero : B.point 0 = (extChartAt IE p).symm q := by
  change (extChartAt IE p).symm (B.e (0:E)) = _
  rw [B.apply_eq]
  change (extChartAt IE p).symm (A.exp (q,0)) = _
  rw [A.exp_zero (B.closed_unit 0 (Metric.mem_closedBall_self B.radius_pos.le))]

omit [T2Space M] in
lemma ActualBasedNormalBall.inside_subset_closed : B.inside ⊆ B.closedImage := by
  intro y hy
  obtain ⟨v,hv,h⟩ := hy.2
  refine ⟨v,Metric.ball_subset_closedBall hv,?_⟩
  change (extChartAt IE p).symm (B.e v) = y
  rw [h,(extChartAt IE p).left_inv hy.1]

lemma ActualBasedNormalBall.closure_inside_subset_closed : closure B.inside ⊆ B.closedImage := by
  apply closure_minimal B.inside_subset_closed
  exact ((isCompact_closedBall (0:E) B.radius).image_of_continuousOn
    ((continuousOn_extChartAt_symm (I := IE) p).comp
      (B.e.continuousOn.mono B.closed_source) (fun _ hv => B.output_target hv))).isClosed

omit [T2Space M] in
lemma ActualBasedNormalBall.log_point {v : E} (hv : v ∈ Metric.closedBall (0:E) B.radius) :
    B.log (B.point v) = v := by
  change B.e.symm ((extChartAt IE p) ((extChartAt IE p).symm (B.e v))) = v
  rw [(extChartAt IE p).right_inv (B.output_target hv),B.e.left_inv (B.closed_source hv)]

omit [T2Space M] in
lemma ActualBasedNormalBall.boundary_log_bound {y : M} (hy : y ∈ B.closedImage) (ho : y ∉ B.inside) :
    B.barrier ≤ anchorRadialNorm G p q (B.log y) := by
  obtain ⟨v,hv,rfl⟩ := hy
  have hv' : v ∉ Metric.ball (0:E) B.radius := fun h => ho (B.point_mem_inside h)
  have hS : v ∈ Metric.sphere (0:E) B.radius :=
    Metric.mem_sphere.2 ((Metric.mem_closedBall.1 hv).antisymm (le_of_not_gt fun hh => hv' (Metric.mem_ball.2 hh)))
  rw [B.log_point hv]
  exact B.boundary_bound v hS

omit [T2Space M] in
/-- Explicit chart coordinate identity for any part of an actual
curve that lies in the compact true carrier. -/
theorem ActualBasedNormalBall.chart_log_on_path (γ : ℝ → M) (T : Set ℝ)
    (hγ : ContMDiffOn IR IE 1 γ T) (hC : MapsTo γ T B.closedImage) :
    ContDiffOn ℝ 1 (B.log ∘ γ) T ∧
    (∀ s ∈ T, (q, B.log (γ s)) ∈ A.unitDomain) ∧
    EqOn γ ((extChartAt IE p).symm ∘ fun s => A.exp (q,B.log (γ s))) T := by
  let c := extChartAt IE p
  obtain ⟨N,_,hN,hFn⟩ := B.smoothLogOn
  have hC' : MapsTo γ T c.source := by
    intro s hs
    obtain ⟨v,hv,hv'⟩ := hC hs
    rw [← hv']
    exact c.map_target (B.output_target hv)
  have hc : ContMDiffOn IE IE ∞ c c.source := by
    simpa only [c,extChartAt_source] using (contMDiffOn_extChartAt (I := IE) (x := p) (n := ∞))
  have hγ' : ContDiffOn ℝ 1 (c ∘ γ) T := ((hc.of_le (by simp)).comp hγ hC').contDiffOn
  refine ⟨hFn.comp hγ' ?_,?_,?_⟩
  · intro s hs
    obtain ⟨v,hv,hh⟩ := hC hs
    change c (γ s) ∈ N
    rw [← hh]
    change c (c.symm (B.e v)) ∈ N
    rw [c.right_inv (B.output_target hv)]
    exact hN (mem_image_of_mem B.e hv)
  · intro s hs
    obtain ⟨v,hv,hh⟩ := hC hs
    rw [← hh,B.log_point hv]
    exact B.closed_unit v hv
  · intro s hs
    obtain ⟨v,hv,hh⟩ := hC hs
    change γ s = c.symm (A.exp (q,B.log (γ s)))
    rw [← hh,B.log_point hv]
    exact congrArg c.symm (congrFun B.apply_eq v)

#print axioms ActualBasedNormalBall.closure_inside_subset_closed
#print axioms ActualBasedNormalBall.boundary_log_bound
#print axioms ActualBasedNormalBall.chart_log_on_path
end CannasHarness.Smooth.Ch06RiemannianCoordinates
