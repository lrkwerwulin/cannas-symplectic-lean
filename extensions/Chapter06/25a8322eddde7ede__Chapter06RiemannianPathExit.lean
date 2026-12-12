import CannasHarness.Chapter06RiemannianIntrinsicPathLength
import CannasHarness.Chapter06RiemannianActualNormalBall

/-! An arbitrary manifold path has a first exit from the genuine normal
chart ball. Only its initial prefix is put in normal coordinates. -/

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1000000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Filter Topology Bundle MeasureTheory
open scoped ContDiff Manifold ENNReal Interval
namespace CannasHarness.Smooth.Ch06RiemannianCoordinates

theorem exists_first_exit_closed_prefix {X : Type*} [TopologicalSpace X] {γ : ℝ → X}
    {a b : ℝ} {V : Set X} (hV : IsOpen V) (hγ : ContinuousOn γ (Icc a b))
    (hstart : γ a ∈ V) (hOut : ∃ s ∈ Icc a b, γ s ∉ V) :
    ∃ t ∈ Ioc a b, γ t ∉ V ∧ MapsTo γ (Icc a t) (closure V) := by
  let C := Icc a b ∩ γ ⁻¹' Vᶜ
  have hC : IsClosed C := hγ.preimage_isClosed_of_isClosed isClosed_Icc hV.isClosed_compl
  have hN : C.Nonempty := by
    obtain ⟨s,hs,hsv⟩ := hOut
    exact ⟨s,hs,hsv⟩
  obtain ⟨t,ht⟩ := (isCompact_Icc.of_isClosed_subset hC inter_subset_left).exists_isLeast hN
  have hat : a < t := lt_of_le_of_ne ht.1.1.1 (fun h => ht.1.2 (h ▸ hstart))
  have hBefore : MapsTo γ (Ico a t) V := by
    intro s hs
    by_contra hout
    exact hs.2.not_ge (ht.2 ⟨⟨hs.1,hs.2.le.trans ht.1.1.2⟩,hout⟩)
  have hCont : ContinuousOn γ (closure (Ico a t)) := by
    rw [closure_Ico hat.ne]
    exact hγ.mono (Icc_subset_Icc le_rfl ht.1.1.2)
  have hEnd := hBefore.closure_of_continuousOn hCont
  rw [closure_Ico hat.ne] at hEnd
  exact ⟨t,⟨hat,ht.1.1.2⟩,ht.1.2,hEnd⟩

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M] [T2Space M]
local notation "IE" => 𝓘(ℝ,E)
local notation "IR" => 𝓘(ℝ,ℝ)

variable {G : SmoothRiemannianMetric E M} {p : M} {A : ActualChartSprayGerm G p}
variable (B : ActualNormalBall G p A)

omit [T2Space M] in
lemma ActualNormalBall.closedImage_source : B.closedImage ⊆ (extChartAt IE p).source := by
  rintro _ ⟨v,hv,rfl⟩
  exact (extChartAt IE p).map_target (B.exp_maps_target hv)

omit [T2Space M] in
lemma ActualNormalBall.chart_closedImage_maps (γ : ℝ → M) (T : Set ℝ)
    (hγ : MapsTo γ T B.closedImage) :
    MapsTo (extChartAt IE p ∘ γ) T (B.e '' Metric.closedBall (0:E) B.radius) := by
  intro s hs
  obtain ⟨v,hv,he⟩ := hγ hs
  refine ⟨v,hv,?_⟩
  change B.e v = (extChartAt IE p) (γ s)
  rw [← he]
  exact ((extChartAt IE p).right_inv (B.exp_maps_target hv)).symm

omit [T2Space M] in
/-- A manifold-C¹ curve in the true compact normal carrier has its
genuine C¹ logarithm, and the true coordinate path is the exponential
of that logarithm. -/
theorem ActualNormalBall.log_path (γ : ℝ → M) (T : Set ℝ)
    (hγ : ContMDiffOn IR IE 1 γ T) (hC : MapsTo γ T B.closedImage) :
    ContDiffOn ℝ 1 (B.log ∘ γ) T ∧
    (∀ s ∈ T, (extChartAt IE p p, B.log (γ s)) ∈ A.unitDomain) ∧
    EqOn (extChartAt IE p ∘ γ)
      (fun s => A.exp (extChartAt IE p p,B.log (γ s))) T := by
  let c := extChartAt IE p
  have hQ := B.chart_closedImage_maps γ T hC
  have hc : ContMDiffOn IE IE ∞ c c.source := by
    simpa only [c,extChartAt_source] using (contMDiffOn_extChartAt (I := IE) (x := p) (n := ∞))
  have hq : ContDiffOn ℝ 1 (c ∘ γ) T :=
    ((hc.of_le (by simp)).comp hγ (fun _ hs => B.closedImage_source (hC hs))).contDiffOn
  obtain ⟨N,_,hN,hLog⟩ := B.smoothLogOn
  refine ⟨hLog.comp hq (fun _ hs => hN (hQ hs)),?_,?_⟩
  · intro s hs
    obtain ⟨v,hv,he⟩ := hC hs
    change (c p, B.log (γ s)) ∈ A.unitDomain
    rw [← he,B.log_point hv]
    exact B.closed_unit v hv
  · intro s hs
    obtain ⟨v,hv,he⟩ := hQ hs
    have hw : B.log (γ s) = v := by
      change B.e.symm (c (γ s)) = v
      rw [← show B.e v = c (γ s) from he]
      exact B.e.left_inv (B.closed_source hv)
    change c (γ s) = A.exp (c p,B.log (γ s))
    rw [hw]
    exact he.symm.trans (congrFun B.apply_eq v)

/-- Coordinate-invariant radial bound on the genuine compact-carrier
prefix, with no premise on any later portion of the path. -/
theorem ActualNormalBall.prefix_length_bound (γ : ℝ → M) {a b : ℝ} (hab : a < b)
    (hγ : ContMDiffOn IR IE 1 γ (Icc a b)) (hC : MapsTo γ (Icc a b) B.closedImage) :
    ENNReal.ofReal (radialNorm G p (B.log (γ b))) ≤
      ENNReal.ofReal (radialNorm G p (B.log (γ a))) + intrinsicELength G γ a b := by
  let c := extChartAt IE p
  let y : ℝ → E := fun s => A.exp (c p,B.log (γ s))
  obtain ⟨hW,hU,hEq⟩ := B.log_path γ (Icc a b) hγ hC
  have hy : ContDiffOn ℝ 1 y (Icc a b) :=
    (A.exp_smooth.of_le (by simp)).comp (contDiffOn_const.prodMk hW) hU
  have hyT : MapsTo y (Icc a b) c.target := fun s hs =>
    A.unitPhase_stays (hU s hs) (show (1:ℝ) ∈ Ioo (-2:ℝ) 2 by constructor <;> norm_num)
  have hRy : EqOn γ (c.symm ∘ y) (Icc a b) := by
    intro s hs
    exact (c.left_inv (B.closedImage_source (hC hs))).symm.trans (congrArg c.symm (hEq hs))
  have hL := intrinsicELength_of_chart G p γ y hab hy hyT hRy
  have hR := A.radial_length_comparison (actual_chart_metric G p) (c p) (B.log ∘ γ) hab hW hU
  change radialNorm G p (B.log (γ b)) - radialNorm G p (B.log (γ a)) ≤
    chartPathLength (chartGram G p) y a b at hR
  have hLen : 0 ≤ chartPathLength (chartGram G p) y a b :=
    intervalIntegral.integral_nonneg_of_forall hab.le (fun _ => Real.sqrt_nonneg _)
  rw [hL,← ENNReal.ofReal_add (radialNorm_nonneg G p (B.log (γ a))) hLen]
  exact ENNReal.ofReal_le_ofReal (by linarith)

open Classical in
def ActualNormalBall.clippedRadius (y : M) : ℝ :=
  if y ∈ B.inside then min (radialNorm G p (B.log y)) B.barrier else B.barrier

omit [T2Space M] in
theorem ActualNormalBall.clipped_le_barrier (y : M) : B.clippedRadius y ≤ B.barrier := by
  classical
  by_cases h : y ∈ B.inside <;> simp [ActualNormalBall.clippedRadius,h]

omit [T2Space M] in
theorem ActualNormalBall.clipped_point {v : E} (hv : v ∈ Metric.ball (0:E) B.radius) :
    B.clippedRadius (B.point v) = min (radialNorm G p v) B.barrier := by
  simp only [ActualNormalBall.clippedRadius,if_pos (B.point_inside hv),
    B.log_point (Metric.ball_subset_closedBall hv)]

omit [T2Space M] in
theorem ActualNormalBall.clipped_center : B.clippedRadius p = 0 := by
  have h0 : (0:E) ∈ Metric.ball (0:E) B.radius := by simpa only [Metric.mem_ball,dist_self] using B.radius_pos
  calc
    B.clippedRadius p = B.clippedRadius (B.point 0) := congrArg B.clippedRadius B.point_zero.symm
    _ = 0 := by rw [B.clipped_point h0,radialNorm_zero,min_eq_left B.barrier_pos.le]

/-- Any C¹ manifold segment increases the clipped radial gauge by no
more than its true length. It may leave the entire coordinate chart. -/
theorem ActualNormalBall.clipped_segment_bound (γ : ℝ → M) {a b : ℝ} (hab : a ≤ b)
    (hγ : ContMDiffOn IR IE 1 γ (Icc a b)) :
    ENNReal.ofReal (B.clippedRadius (γ b)) ≤
      ENNReal.ofReal (B.clippedRadius (γ a)) + intrinsicELength G γ a b := by
  classical
  rcases hab.eq_or_lt with rfl | hab
  · simp
  have byBarrier : ENNReal.ofReal (B.clippedRadius (γ b)) ≤ ENNReal.ofReal B.barrier :=
    ENNReal.ofReal_le_ofReal (B.clipped_le_barrier _)
  by_cases hI : γ a ∈ B.inside
  · by_cases hR : radialNorm G p (B.log (γ a)) < B.barrier
    · have hAt : B.clippedRadius (γ a) = radialNorm G p (B.log (γ a)) := by
        simp [ActualNormalBall.clippedRadius,hI,min_eq_left hR.le]
      rw [hAt]
      by_cases hAll : MapsTo γ (Icc a b) B.inside
      · have hb : γ b ∈ B.inside := hAll (show b ∈ Icc a b from ⟨hab.le,le_rfl⟩)
        have hr : B.clippedRadius (γ b) ≤ radialNorm G p (B.log (γ b)) := by
          simp [ActualNormalBall.clippedRadius,hb]
        exact (ENNReal.ofReal_le_ofReal hr).trans
          (B.prefix_length_bound γ hab hγ (fun _ hs => B.inside_subset_closed (hAll hs)))
      · have hExit : ∃ t ∈ Icc a b, γ t ∉ B.inside := by
          by_contra h
          apply hAll
          intro t ht
          by_contra ho
          exact h ⟨t,ht,ho⟩
        obtain ⟨t,ht,hOut,hPrefix⟩ :=
          exists_first_exit_closed_prefix B.inside_open hγ.continuousOn hI hExit
        have hC : MapsTo γ (Icc a t) B.closedImage :=
          fun _ hs => B.closure_inside_subset (hPrefix hs)
        have hS := B.boundary_log_bound (hC (show t ∈ Icc a t from ⟨ht.1.le,le_rfl⟩)) hOut
        have hP := B.prefix_length_bound γ ht.1 (hγ.mono (Icc_subset_Icc le_rfl ht.2)) hC
        have hM := intrinsicELength_mono G γ (a := a) (a' := a) (b := t) le_rfl ht.2
        exact byBarrier.trans ((ENNReal.ofReal_le_ofReal hS).trans (hP.trans (add_le_add_right hM _)))
    · have ha : B.clippedRadius (γ a) = B.barrier := by
        simp [ActualNormalBall.clippedRadius,hI,min_eq_right (le_of_not_gt hR)]
      rw [ha]
      exact byBarrier.trans (by simp)
  · have ha : B.clippedRadius (γ a) = B.barrier := by simp [ActualNormalBall.clippedRadius,hI]
    rw [ha]
    exact byBarrier.trans (by simp)

#print axioms exists_first_exit_closed_prefix
#print axioms ActualNormalBall.log_path
#print axioms ActualNormalBall.prefix_length_bound
#print axioms ActualNormalBall.clipped_segment_bound
end CannasHarness.Smooth.Ch06RiemannianCoordinates
