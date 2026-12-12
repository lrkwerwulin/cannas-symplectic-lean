import CannasHarness.Chapter06RiemannianPathExit

/-! Actual intrinsic path distance over all finite piecewise-C¹ paths.
The proof handles curves that do not stay within a single chart. -/

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 900000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Filter Topology Bundle MeasureTheory
open scoped ContDiff Manifold ENNReal
namespace CannasHarness.Smooth.Ch06RiemannianCoordinates

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
local notation "IE" => 𝓘(ℝ,E)
local notation "IR" => 𝓘(ℝ,ℝ)

/-- Finite subdivision of a single native manifold curve into intervals
on each of which it is C¹. Different pieces need not share a chart,
but as restrictions of the same curve they share the endpoints. -/
inductive OriginalPiecewiseC1 (γ : ℝ → M) : ℝ → ℝ → Prop
  | segment {a b : ℝ} (ordered : a ≤ b) (smooth : ContMDiffOn IR IE 1 γ (Icc a b)) :
      OriginalPiecewiseC1 γ a b
  | join {a b c : ℝ} : OriginalPiecewiseC1 γ a b → OriginalPiecewiseC1 γ b c →
      OriginalPiecewiseC1 γ a c

omit [IsManifold IE ∞ M] in
theorem OriginalPiecewiseC1.ordered {γ : ℝ → M} {a b : ℝ}
    (h : OriginalPiecewiseC1 (E := E) γ a b) : a ≤ b := by
  induction h with
  | segment h _ => exact h
  | join _ _ hl hr => exact hl.trans hr

omit [IsManifold IE ∞ M] in
theorem OriginalPiecewiseC1.restrict {γ : ℝ → M} {a b : ℝ}
    (h : OriginalPiecewiseC1 (E := E) γ a b) {s t : ℝ}
    (hs : a ≤ s) (ht : t ≤ b) (hst : s ≤ t) : OriginalPiecewiseC1 (E := E) γ s t := by
  induction h generalizing s t with
  | segment _ hγ =>
    exact .segment hst (hγ.mono (Icc_subset_Icc hs ht))
  | @join a m b _ _ hL hR =>
    by_cases htm : t ≤ m
    · exact hL hs htm hst
    by_cases hms : m ≤ s
    · exact hR hms ht hst
    exact .join (hL hs le_rfl (le_of_not_ge hms)) (hR le_rfl ht (le_of_not_ge htm))

/-- Extended Riemannian distance is the infimum of the original metric
lengths of actual piecewise-C¹ competitors. If no competitor exists,
the infimum is ∞ rather than the ambiguous real infimum of an empty set. -/
def originalPiecewiseEDist (G : SmoothRiemannianMetric E M) (x y : M) : ℝ≥0∞ :=
  sInf {l | ∃ γ : ℝ → M, OriginalPiecewiseC1 (E := E) γ 0 1 ∧
    γ 0 = x ∧ γ 1 = y ∧ l = intrinsicELength G γ 0 1}

variable [FiniteDimensional ℝ E] [T2Space M]
variable {G : SmoothRiemannianMetric E M} {p : M} {A : ActualChartSprayGerm G p}
variable (B : ActualNormalBall G p A)

theorem ActualNormalBall.clipped_piecewise_bound (γ : ℝ → M) {a b : ℝ}
    (h : OriginalPiecewiseC1 (E := E) γ a b) :
    ENNReal.ofReal (B.clippedRadius (γ b)) ≤
      ENNReal.ofReal (B.clippedRadius (γ a)) + intrinsicELength G γ a b := by
  induction h with
  | segment hab hγ => exact B.clipped_segment_bound γ hab hγ
  | @join a b c hL hR l r =>
    calc
      ENNReal.ofReal (B.clippedRadius (γ c)) ≤
          ENNReal.ofReal (B.clippedRadius (γ b)) + intrinsicELength G γ b c := r
      _ ≤ (ENNReal.ofReal (B.clippedRadius (γ a)) + intrinsicELength G γ a b) +
          intrinsicELength G γ b c := add_le_add_left l _
      _ = ENNReal.ofReal (B.clippedRadius (γ a)) + intrinsicELength G γ a c := by
        rw [add_assoc,intrinsicELength_add G γ hL.ordered hR.ordered]

/-- If a genuine piecewise-C¹ path from the center ever leaves the
small chart, its entire length is at least the positive boundary
barrier. There is no hypothesis on its other portions. -/
theorem ActualNormalBall.escape_length_lower (γ : ℝ → M)
    (h : OriginalPiecewiseC1 (E := E) γ 0 1) (h0 : γ 0 = p)
    {t : ℝ} (ht : t ∈ Icc (0:ℝ) 1) (hout : γ t ∉ B.inside) :
    ENNReal.ofReal B.barrier ≤ intrinsicELength G γ 0 1 := by
  have hP := B.clipped_piecewise_bound γ (h.restrict le_rfl ht.2 ht.1)
  have hF : B.clippedRadius (γ t) = B.barrier := by
    classical
    simp [ActualNormalBall.clippedRadius,hout]
  rw [hF,h0,B.clipped_center,ENNReal.ofReal_zero,zero_add] at hP
  exact hP.trans (intrinsicELength_mono G γ le_rfl ht.2)

theorem ActualNormalBall.clipped_lower_edist (y : M) :
    ENNReal.ofReal (B.clippedRadius y) ≤ originalPiecewiseEDist G p y := by
  apply le_sInf
  rintro _ ⟨γ,hγ,h0,h1,rfl⟩
  have hL := B.clipped_piecewise_bound γ hγ
  simpa only [h0,h1,B.clipped_center,ENNReal.ofReal_zero,zero_add] using hL

theorem ActualNormalBall.radial_competitor {v : E} (hv : v ∈ Metric.closedBall (0:E) B.radius) :
    let γ := nativeGeodesicInChart A (extChartAt IE p p,v)
    OriginalPiecewiseC1 (E := E) γ 0 1 ∧ γ 0 = p ∧ γ 1 = B.point v ∧
    intrinsicELength G γ 0 1 = ENNReal.ofReal (radialNorm G p v) := by
  let c := extChartAt IE p
  let z : E × E := (c p,v)
  let γ := nativeGeodesicInChart A z
  have hz : z ∈ A.unitDomain := B.closed_unit v hv
  have hSubset : Icc (0:ℝ) 1 ⊆ Ioo (-2:ℝ) 2 :=
    fun _ ht => ⟨by linarith [ht.1],by linarith [ht.2]⟩
  have h0 : γ 0 = p := (nativeGeodesicInChart_initial A hz).1.trans (c.left_inv (mem_extChartAt_source p))
  have h1 : γ 1 = B.point v := congrArg c.symm (congrFun B.apply_eq v).symm
  refine ⟨.segment zero_le_one ((nativeGeodesicInChart_smooth A hz).of_le (by simp) |>.mono hSubset),
    h0,h1,?_⟩
  let q : ℝ → E := fun t => A.position (t,z)
  have hQ : ContDiffOn ℝ 1 q (Icc (0:ℝ) 1) := by
    have hP : ContDiffOn ℝ ∞ (fun t : ℝ => A.unitPhase (t,z)) (Icc (0:ℝ) 1) :=
      A.unitPhase_smooth.comp (contDiffOn_id.prodMk contDiffOn_const)
        (fun _ ht => ⟨hSubset ht,hz⟩)
    exact hP.fst.of_le (by simp)
  have hT : MapsTo q (Icc (0:ℝ) 1) c.target := fun _ ht => A.unitPhase_stays hz (hSubset ht)
  have hE : EqOn γ (c.symm ∘ q) (Icc (0:ℝ) 1) := fun _ _ => rfl
  rw [intrinsicELength_of_chart G p γ q zero_lt_one hQ hT hE,
    A.radial_curve_length (actual_chart_metric G p) hz]
  rfl

/-- The distance over all piecewise-C¹ paths, including those leaving
the chart, equals the actual initial metric norm for a short radial
geodesic. That genuine geodesic attains the infimum. -/
theorem ActualNormalBall.radial_edist_eq {v : E}
    (hv : v ∈ Metric.ball (0:E) B.radius) (hshort : radialNorm G p v ≤ B.barrier) :
    originalPiecewiseEDist G p (B.point v) = ENNReal.ofReal (radialNorm G p v) := by
  obtain ⟨hR,h0,h1,hL⟩ := B.radial_competitor (Metric.ball_subset_closedBall hv)
  apply le_antisymm
  · apply sInf_le
    exact ⟨_,hR,h0,h1,hL.symm⟩
  · have hF := B.clipped_lower_edist (B.point v)
    rwa [B.clipped_point hv,min_eq_left hshort] at hF

/-- There exists a real normal chart about every original metric base
point on which all-competitor local distance has the radial formula. -/
theorem actual_normal_edist (G : SmoothRiemannianMetric E M) (p : M) :
    ∃ (A : ActualChartSprayGerm G p) (B : ActualNormalBall G p A),
      ∀ v ∈ Metric.ball (0:E) B.radius, radialNorm G p v < B.barrier →
        originalPiecewiseEDist G p (B.point v) = ENNReal.ofReal (radialNorm G p v) := by
  obtain ⟨A⟩ := exists_actualChartSprayGerm G p
  obtain ⟨B⟩ := exists_actualNormalBall G p A
  exact ⟨A,B,fun _ hv hδ => B.radial_edist_eq hv hδ.le⟩

#print axioms ActualNormalBall.clipped_piecewise_bound
#print axioms ActualNormalBall.escape_length_lower
#print axioms ActualNormalBall.radial_competitor
#print axioms ActualNormalBall.radial_edist_eq
#print axioms actual_normal_edist
end CannasHarness.Smooth.Ch06RiemannianCoordinates
