import CannasHarness.Chapter06RiemannianVaryingNativeExponential
import CannasHarness.Chapter06RiemannianLocalUniformGram
import CannasHarness.Chapter06RiemannianNativeGeodesicGerm

/-! Uniform genuine normal balls at varying bases, all inside one
original chart, with the same positive lower length on each sphere
and the true smooth fixed-endpoint variations. -/

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1100000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Function Filter Topology
open scoped ContDiff Manifold
namespace CannasHarness.Smooth.Ch06RiemannianCoordinates

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M] [T2Space M]
local notation "IE" => 𝓘(ℝ,E)

omit [T2Space M] in
def anchorRadialNorm (G : SmoothRiemannianMetric E M) (p : M) (q v : E) : ℝ :=
  Real.sqrt (chartGram G p q v v)

omit [T2Space M] in
lemma anchorRadialNorm_nonneg (G : SmoothRiemannianMetric E M) (p : M) (q v : E) :
    0 ≤ anchorRadialNorm G p q v := Real.sqrt_nonneg _

omit [T2Space M] in
@[simp] lemma anchorRadialNorm_zero (G : SmoothRiemannianMetric E M) (p : M) (q : E) :
    anchorRadialNorm G p q 0 = 0 := by simp [anchorRadialNorm]

structure ActualBasedNormalBall (G : SmoothRiemannianMetric E M) (p : M)
    (A : ActualChartSprayGerm G p) (q : E) where
  base_target : q ∈ (extChartAt IE p).target
  e : OpenPartialHomeomorph E E
  radius : ℝ
  barrier : ℝ
  radius_pos : 0 < radius
  barrier_pos : 0 < barrier
  apply_eq : (e : E → E) = fun v => A.exp (q,v)
  closed_source : Metric.closedBall (0:E) radius ⊆ e.source
  closed_unit : ∀ v ∈ Metric.closedBall (0:E) radius, (q,v) ∈ A.unitDomain
  smoothLogOn : ∃ N : Set E, IsOpen N ∧ e '' Metric.closedBall (0:E) radius ⊆ N ∧
    ContDiffOn ℝ 1 e.symm N
  boundary_bound : ∀ v ∈ Metric.sphere (0:E) radius, barrier ≤ anchorRadialNorm G p q v
  actual_fixed_end_variation : ∀ v ∈ Metric.closedBall (0:E) radius, ∀ (β : ℝ → E) (u : E),
    HasDerivAt β u 0 → β 0 = q →
      ∃ Z : ℝ → E × E, Z 0 = (q,v) ∧
        (∀ᶠ t in 𝓝 (0:ℝ), Z t ∈ A.unitDomain ∧ (Z t).1 = β t ∧ A.exp (Z t) = A.exp (q,v)) ∧
        HasDerivAt (phaseEnergy (chartGram G p) ∘ Z) (-2 * chartGram G p q v u) 0

/-- In one original chart and for a single original spray, genuine
normal balls at all nearby points share one radius and barrier.
Their logs and fixed-terminal variations come from the same
actual endpoint-pair inverse. -/
theorem exists_uniform_actual_based_normal_pairs (G : SmoothRiemannianMetric E M) (p : M)
    (A : ActualChartSprayGerm G p) :
    ∃ (e : OpenPartialHomeomorph (E × E) (E × E))
      (he : (e : (E × E) → E × E) = fun z => (z.1,A.exp z)) (W : Set E) (r δ : ℝ),
      IsOpen W ∧ extChartAt IE p p ∈ W ∧ 0 < r ∧ 0 < δ ∧
      (extChartAt IE p p,extChartAt IE p p) ∈ e.target ∧
      e.symm (extChartAt IE p p,extChartAt IE p p) = (extChartAt IE p p,0) ∧
      ∀ q ∈ W, ∃ B : ActualBasedNormalBall G p A q, B.radius = r ∧ B.barrier = δ ∧ B.e = endpointFiber A e he q := by
  let c := extChartAt IE p
  let g := chartGram G p
  have hp : c p ∈ c.target := c.map_source (mem_extChartAt_source p)
  obtain ⟨V,a,hVo,hVp,hVt,ha,hLower⟩ := exists_positive_gram_uniform_lower g
    (isOpen_extChartAt_target p) (chartGram_smooth G p).continuousOn hp
    (fun v hv => chartGram_positive G p hp v hv)
  obtain ⟨e,he,S,N,r,_,hNo,hr,hRS,hSD,hNe,hNt,hN,hs⟩ :=
    exists_varying_endpoint_fibers A A.zero_in_unitDomain
  let W := V ∩ Metric.ball (c p) r
  let δ := Real.sqrt (a*r^2)
  have hδ : 0 < δ := Real.sqrt_pos.mpr (mul_pos ha (sq_pos_of_pos hr))
  have hS0 : (c p,0) ∈ e.source :=
    (hSD (hRS (show (c p,(0 : E)) ∈ _ from ⟨Metric.mem_ball_self hr,Metric.mem_closedBall_self hr.le⟩))).1
  have hE0 : e (c p,0) = (c p,c p) := by
    rw [he]
    change (c p,A.exp (c p,0)) = (c p,c p)
    rw [A.exp_zero A.zero_in_unitDomain]
  have hZ : (c p,c p) ∈ e.target := hE0 ▸ e.map_source hS0
  have hEZ : e.symm (c p,c p) = (c p,0) := by rw [← hE0,e.left_inv hS0]
  refine ⟨e,he,W,r,δ,hVo.inter Metric.isOpen_ball,⟨hVp,Metric.mem_ball_self hr⟩,hr,hδ,hZ,hEZ,?_⟩
  intro q hq
  let b := endpointFiber A e he q
  let j : E → E × E := fun y => (q,y)
  let Nq : Set E := j ⁻¹' N
  obtain ⟨hCs,hNs,hSn⟩ := hs q hq.2
  have hO : IsOpen Nq := hNo.preimage (continuous_const.prodMk continuous_id)
  have hUnit (v : E) (hv : v ∈ Metric.closedBall (0:E) r) : (q,v) ∈ A.unitDomain :=
    (hSD (hRS (show (q,v) ∈ _ from ⟨hq.2,hv⟩))).2
  have hBound (v : E) (hv : v ∈ Metric.sphere (0:E) r) : δ ≤ anchorRadialNorm G p q v := by
    have hv' : ‖v‖ = r := by simpa only [Metric.mem_sphere,dist_zero_right] using hv
    exact Real.sqrt_le_sqrt (hv' ▸ hLower q hq.1 v)
  let B : ActualBasedNormalBall G p A q :=
    { base_target := hVt hq.1
      e := b
      radius := r
      barrier := δ
      radius_pos := hr
      barrier_pos := hδ
      apply_eq := funext (endpointFiber_apply A e he q)
      closed_source := hCs
      closed_unit := hUnit
      smoothLogOn := ⟨Nq,hO,hNs,hSn⟩
      boundary_bound := hBound
      actual_fixed_end_variation := by
        intro v hv β u hβ hβ0
        have hPhS := hRS (show (q,v) ∈ _ from ⟨hq.2,hv⟩)
        have hPhN : e (q,v) ∈ N := by
          rw [hNe]
          exact mem_image_of_mem e hPhS
        exact A.fixed_endpoint_variation_at_regular_pair (actual_chart_metric G p) e he
          (hUnit v hv) (hSD hPhS).1 (hN.contDiffAt (hNo.mem_nhds hPhN)) hβ hβ0 }
  exact ⟨B,rfl,rfl,rfl⟩

theorem exists_uniform_actual_based_normal_balls (G : SmoothRiemannianMetric E M) (p : M)
    (A : ActualChartSprayGerm G p) :
    ∃ (W : Set E) (r δ : ℝ), IsOpen W ∧ extChartAt IE p p ∈ W ∧ 0 < r ∧ 0 < δ ∧
      ∀ q ∈ W, ∃ B : ActualBasedNormalBall G p A q, B.radius = r ∧ B.barrier = δ := by
  obtain ⟨_,_,W,r,δ,hWo,hWp,hr,hδ,_,_,hB⟩ := exists_uniform_actual_based_normal_pairs G p A
  refine ⟨W,r,δ,hWo,hWp,hr,hδ,?_⟩
  intro q hq
  obtain ⟨B,hR,hD,_⟩ := hB q hq
  exact ⟨B,hR,hD⟩

#print axioms exists_uniform_actual_based_normal_pairs
#print axioms exists_uniform_actual_based_normal_balls
end CannasHarness.Smooth.Ch06RiemannianCoordinates
