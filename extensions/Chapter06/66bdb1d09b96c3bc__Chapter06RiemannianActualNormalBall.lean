import CannasHarness.Chapter06RiemannianNativeGeodesicGerm
import Mathlib.Analysis.Normed.Module.FiniteDimension

/-! A true normal chart with a smaller compact ball and positive radial
metric cost at its boundary, constructed from the original metric. -/

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 850000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Filter Topology Bundle
open scoped ContDiff Manifold
namespace CannasHarness.Smooth.Ch06RiemannianCoordinates

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M] [T2Space M]
local notation "IE" => 𝓘(ℝ,E)

omit [T2Space M] in
def radialNorm (G : SmoothRiemannianMetric E M) (p : M) (v : E) : ℝ :=
  Real.sqrt (chartGram G p (extChartAt IE p p) v v)

omit [T2Space M] in
lemma radialNorm_nonneg (G : SmoothRiemannianMetric E M) (p : M) (v : E) :
    0 ≤ radialNorm G p v := Real.sqrt_nonneg _

omit [T2Space M] in
@[simp] lemma radialNorm_zero (G : SmoothRiemannianMetric E M) (p : M) :
    radialNorm G p (0 : E) = 0 := by simp [radialNorm]

omit [T2Space M] in
lemma radialNorm_continuous (G : SmoothRiemannianMetric E M) (p : M) :
    Continuous (radialNorm G p) :=
  Real.continuous_sqrt.comp ((chartGram G p (extChartAt IE p p)).continuous.clm_apply continuous_id)

lemma radialNorm_positive (G : SmoothRiemannianMetric E M) (p : M) {v : E} (hv : v ≠ 0) :
    0 < radialNorm G p v :=
  Real.sqrt_pos.2 ((actual_chart_metric G p).positive _ ((extChartAt IE p).map_source
    (mem_extChartAt_source p)) _ hv)

theorem exists_radial_sphere_barrier (G : SmoothRiemannianMetric E M) (p : M)
    {r : ℝ} (hr : 0 < r) :
    ∃ δ > 0, ∀ v ∈ Metric.sphere (0:E) r, δ ≤ radialNorm G p v := by
  apply (isCompact_sphere (0:E) r).exists_forall_le' (radialNorm_continuous G p).continuousOn
  intro v hv
  apply radialNorm_positive G p
  rintro rfl
  have he := mem_sphere_zero_iff_norm.mp hv
  simp at he
  linarith

structure ActualNormalBall (G : SmoothRiemannianMetric E M) (p : M) (A : ActualChartSprayGerm G p) where
  e : OpenPartialHomeomorph E E
  radius : ℝ
  barrier : ℝ
  radius_pos : 0 < radius
  barrier_pos : 0 < barrier
  apply_eq : (e : E → E) = fun v => A.exp (extChartAt IE p p,v)
  closed_source : Metric.closedBall (0:E) radius ⊆ e.source
  closed_unit : ∀ v ∈ Metric.closedBall (0:E) radius, (extChartAt IE p p,v) ∈ A.unitDomain
  smoothLogOn : ∃ N : Set E, IsOpen N ∧ e '' Metric.closedBall (0:E) radius ⊆ N ∧
    ContDiffOn ℝ 1 e.symm N
  boundary_bound : ∀ v ∈ Metric.sphere (0:E) radius, barrier ≤ radialNorm G p v

/-- The actual fixed-base exponential has a C¹ inverse on a
neighborhood of the compact radial ball image. -/
theorem exists_actualNormalBall (G : SmoothRiemannianMetric E M) (p : M) (A : ActualChartSprayGerm G p) :
    Nonempty (ActualNormalBall G p A) := by
  letI : CompleteSpace E := FiniteDimensional.complete ℝ E
  let q := extChartAt IE p p
  let J : E → E × E := fun v => (q,v)
  let f : E → E := A.exp ∘ J
  have hz : (q,0) ∈ A.unitDomain := A.zero_in_unitDomain
  have hA := A.exp_smooth.contDiffAt (A.unitDomain_open.mem_nhds hz)
  have hJ : ContDiff ℝ ∞ J := contDiff_const.prodMk contDiff_id
  have hf : ContDiffAt ℝ ∞ f (0:E) := hA.comp (0:E) hJ.contDiffAt
  let K : E →L[ℝ] E × E := (0 : E →L[ℝ] E).prod (ContinuousLinearMap.id ℝ E)
  have hJ' : HasFDerivAt J K (0:E) :=
    (hasFDerivAt_const q (0:E)).prodMk (hasFDerivAt_id (0:E))
  let D := ContinuousLinearEquiv.refl ℝ E
  have hD : HasFDerivAt f (D : E →L[ℝ] E) (0:E) := by
    have hh := (hA.differentiableAt (by simp)).hasFDerivAt.comp (0:E) hJ'
    change HasFDerivAt f ((fderiv ℝ A.exp (q,0)).comp K) (0:E) at hh
    have he : (fderiv ℝ A.exp (q,0)).comp K = (D : E →L[ℝ] E) := by
      apply ContinuousLinearMap.ext
      intro w
      change fderiv ℝ A.exp (q,0) (0,w) = w
      exact A.exp_deriv_fiber hz w
    simpa only [he] using hh
  let e := hf.toOpenPartialHomeomorph f hD (by simp)
  have he : (e : E → E) = f := rfl
  have h0e : (0:E) ∈ e.source := hf.mem_toOpenPartialHomeomorph_source hD (by simp)
  have hInv : ContDiffAt ℝ ∞ e.symm (f 0) := hf.to_localInverse hD (by simp)
  obtain ⟨V,hV,hVC⟩ := hInv.contDiffOn (m := 1) (by simp) (by simp)
  obtain ⟨N,hNV,hNo,hN0⟩ := mem_nhds_iff.mp hV
  have hU : J ⁻¹' A.unitDomain ∈ 𝓝 (0:E) :=
    hJ.continuous.continuousAt.preimage_mem_nhds (A.unitDomain_open.mem_nhds hz)
  have hF : f ⁻¹' N ∈ 𝓝 (0:E) := hf.continuousAt.preimage_mem_nhds (hNo.mem_nhds hN0)
  have hSet : e.source ∩ (J ⁻¹' A.unitDomain ∩ f ⁻¹' N) ∈ 𝓝 (0:E) :=
    inter_mem (e.open_source.mem_nhds h0e) (inter_mem hU hF)
  obtain ⟨ε,hε,hB⟩ := Metric.mem_nhds_iff.mp hSet
  let r := ε / 2
  have hr : 0 < r := by dsimp [r]; positivity
  have hC : Metric.closedBall (0:E) r ⊆ e.source ∩ (J ⁻¹' A.unitDomain ∩ f ⁻¹' N) :=
    (Metric.closedBall_subset_ball (show r < ε by dsimp [r]; linarith)).trans hB
  obtain ⟨δ,hδ,hb⟩ := exists_radial_sphere_barrier G p hr
  refine ⟨⟨e,r,δ,hr,hδ,he,fun _ hv => (hC hv).1,fun _ hv => (hC hv).2.1,
    ⟨N,hNo,?_,hVC.mono hNV⟩,hb⟩⟩
  rintro _ ⟨v,hv,rfl⟩
  exact (hC hv).2.2

variable {G : SmoothRiemannianMetric E M} {p : M} {A : ActualChartSprayGerm G p}
variable (B : ActualNormalBall G p A)

def ActualNormalBall.point : E → M := (extChartAt IE p).symm ∘ B.e

def ActualNormalBall.log : M → E := B.e.symm ∘ extChartAt IE p

def ActualNormalBall.inside : Set M :=
  (extChartAt IE p).source ∩ (extChartAt IE p) ⁻¹' (B.e '' Metric.ball (0:E) B.radius)

def ActualNormalBall.closedImage : Set M := B.point '' Metric.closedBall (0:E) B.radius

omit [T2Space M] in
theorem ActualNormalBall.exp_maps_target {v : E} (hv : v ∈ Metric.closedBall (0:E) B.radius) :
    B.e v ∈ (extChartAt IE p).target := by
  rw [B.apply_eq]
  exact A.unitPhase_stays (B.closed_unit v hv) (show (1:ℝ) ∈ Ioo (-2:ℝ) 2 by constructor <;> norm_num)

omit [T2Space M] in
theorem ActualNormalBall.inside_open : IsOpen B.inside :=
  (continuousOn_extChartAt (I := IE) p).isOpen_inter_preimage (isOpen_extChartAt_source p)
    (B.e.isOpen_image_of_subset_source Metric.isOpen_ball (Metric.ball_subset_closedBall.trans B.closed_source))

omit [T2Space M] in
theorem ActualNormalBall.point_inside {v : E} (hv : v ∈ Metric.ball (0:E) B.radius) :
    B.point v ∈ B.inside := by
  let c := extChartAt IE p
  have he := B.exp_maps_target (Metric.ball_subset_closedBall hv)
  exact ⟨c.map_target he,⟨v,hv,(c.right_inv he).symm⟩⟩

omit [T2Space M] in
theorem ActualNormalBall.inside_subset_closed : B.inside ⊆ B.closedImage := by
  intro y hy
  obtain ⟨v,hv,hv'⟩ := hy.2
  refine ⟨v,Metric.ball_subset_closedBall hv,?_⟩
  change (extChartAt IE p).symm (B.e v) = y
  rw [hv']
  exact (extChartAt IE p).left_inv hy.1

theorem ActualNormalBall.closedImage_isClosed : IsClosed B.closedImage := by
  apply IsCompact.isClosed
  exact (isCompact_closedBall (0:E) B.radius).image_of_continuousOn
    ((continuousOn_extChartAt_symm (I := IE) p).comp
      (B.e.continuousOn.mono B.closed_source) (fun _ hv => B.exp_maps_target hv))

theorem ActualNormalBall.closure_inside_subset : closure B.inside ⊆ B.closedImage :=
  closure_minimal B.inside_subset_closed B.closedImage_isClosed

omit [T2Space M] in
theorem ActualNormalBall.log_point {v : E} (hv : v ∈ Metric.closedBall (0:E) B.radius) :
    B.log (B.point v) = v := by
  change B.e.symm ((extChartAt IE p) ((extChartAt IE p).symm (B.e v))) = v
  rw [(extChartAt IE p).right_inv (B.exp_maps_target hv)]
  exact B.e.left_inv (B.closed_source hv)

omit [T2Space M] in
theorem ActualNormalBall.point_zero : B.point 0 = p := by
  change (extChartAt IE p).symm (B.e (0:E)) = p
  rw [B.apply_eq]
  change (extChartAt IE p).symm (A.exp (extChartAt IE p p,0)) = p
  rw [A.exp_zero A.zero_in_unitDomain]
  exact (extChartAt IE p).left_inv (mem_extChartAt_source p)

omit [T2Space M] in
theorem ActualNormalBall.boundary_log_bound {y : M} (hy : y ∈ B.closedImage) (hyi : y ∉ B.inside) :
    B.barrier ≤ radialNorm G p (B.log y) := by
  obtain ⟨v,hv,rfl⟩ := hy
  have hv' : v ∉ Metric.ball (0:E) B.radius := fun hc => hyi (B.point_inside hc)
  have hS : v ∈ Metric.sphere (0:E) B.radius := by
    rw [Metric.mem_sphere]
    exact le_antisymm (Metric.mem_closedBall.mp hv) (le_of_not_gt fun hh => hv' (Metric.mem_ball.mpr hh))
  rw [B.log_point hv]
  exact B.boundary_bound v hS

#print axioms exists_radial_sphere_barrier
#print axioms exists_actualNormalBall
#print axioms ActualNormalBall.closedImage_isClosed
#print axioms ActualNormalBall.boundary_log_bound
end CannasHarness.Smooth.Ch06RiemannianCoordinates
