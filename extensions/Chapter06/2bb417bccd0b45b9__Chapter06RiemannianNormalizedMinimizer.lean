import CannasHarness.Chapter06RiemannianBasedUniqueGeodesic
import CannasHarness.Chapter06RiemannianGlobalDistance

/-! Actual normalized shortest curves. The path length is that of the
original Riemannian metric, compared with every original piecewise C¹
competitor. Reversal preserves that very notion, and path uniqueness
concerns the prescribed time interval rather than arbitrary extensions. -/

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 950000
set_option maxSynthPendingDepth 6
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Filter Topology Function Bundle MeasureTheory
open scoped ContDiff Manifold ENNReal
namespace CannasHarness.Smooth.Ch06RiemannianCoordinates

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M] [T2Space M]
local notation "IE" => 𝓘(ℝ,E)
local notation "IR" => 𝓘(ℝ,ℝ)
local notation "T" => Icc (0:ℝ) 1

/-- This predicate asserts actual attainment of the intrinsic distance;
it does not depend on an ambient chart, an ODE, or any supplied flow. -/
def OriginalNormalizedMinimizer (G : SmoothRiemannianMetric E M) (x y : M) (γ : ℝ → M) : Prop :=
  ContMDiffOn IR IE 1 γ T ∧ γ 0 = x ∧ γ 1 = y ∧
    (∃ c : ℝ, ∀ t ∈ Ioo (0:ℝ) 1, intrinsicSpeed G γ t = c) ∧
    intrinsicELength G γ 0 1 = originalPiecewiseEDist G x y

/-- Existence of an actual smooth normalized shortest curve, with
uniqueness even among once-differentiable constant-speed competitors. -/
def OriginalUniqueSmoothGeodesic (G : SmoothRiemannianMetric E M) (x y : M) : Prop :=
  ∃ γ : ℝ → M, ContMDiffOn IR IE ∞ γ T ∧ OriginalNormalizedMinimizer G x y γ ∧
    ∀ η, OriginalNormalizedMinimizer G x y η → EqOn η γ T

theorem reverseNormalized_mapsTo_unit :
    MapsTo (affineTime (-1) 1) (Icc (0:ℝ) 1) (Icc (0:ℝ) 1) := by
  intro t ht
  change _ ≤ _ ∧ _ ≤ _
  simp only [affineTime]
  constructor <;> linarith [ht.1,ht.2]

theorem reverseNormalized_mapsTo_open :
    MapsTo (affineTime (-1) 1) (Ioo (0:ℝ) 1) (Ioo (0:ℝ) 1) := by
  intro t ht
  change _ < _ ∧ _ < _
  simp only [affineTime]
  constructor <;> linarith [ht.1,ht.2]

omit [FiniteDimensional ℝ E] [T2Space M] in
theorem OriginalNormalizedMinimizer.reverse {G : SmoothRiemannianMetric E M}
    {x y : M} {γ : ℝ → M} (h : OriginalNormalizedMinimizer G x y γ) :
    OriginalNormalizedMinimizer G y x (γ ∘ affineTime (-1) 1) := by
  rcases h with ⟨hs,h0,h1,⟨c,hv⟩,hL⟩
  refine ⟨hs.comp (((affineTime_smooth (-1) 1).of_le (by simp)).contMDiff.contMDiffOn)
      reverseNormalized_mapsTo_unit,?_,?_,⟨c,?_⟩,?_⟩
  · simpa only [Function.comp_apply,affineTime,mul_zero,zero_add] using h1
  · simpa [affineTime] using h0
  · intro t ht
    rw [intrinsicSpeed_affineTime G γ (show (-1:ℝ) ≠ 0 by norm_num) 1 t,
      hv _ (reverseNormalized_mapsTo_open ht)]
    norm_num
  · rw [intrinsicELength_reverseUnitPath,hL,originalPiecewiseEDist_comm G x y]

omit [FiniteDimensional ℝ E] [T2Space M] in
/-- Uniqueness on the true closed time interval in one direction also
gives uniqueness in the opposite direction, with exactly the reversed
constant-speed minimizing curve. -/
theorem original_normalized_reverse_uniqueness {G : SmoothRiemannianMetric E M}
    {x y : M} {γ : ℝ → M} (h : OriginalNormalizedMinimizer G x y γ)
    (hu : ∀ η, OriginalNormalizedMinimizer G x y η → EqOn η γ T) :
    OriginalNormalizedMinimizer G y x (γ ∘ affineTime (-1) 1) ∧
      ∀ η, OriginalNormalizedMinimizer G y x η → EqOn η (γ ∘ affineTime (-1) 1) T := by
  refine ⟨h.reverse,?_⟩
  intro η hη t ht
  have he := hu (η ∘ affineTime (-1) 1) hη.reverse (reverseNormalized_mapsTo_unit ht)
  have hR : affineTime (-1) 1 (affineTime (-1) 1 t) = t := by
    unfold affineTime; ring
  simpa only [Function.comp_apply,hR] using he

theorem ActualBasedNormalBall.actual_normalized_minimizer {G : SmoothRiemannianMetric E M}
    {p : M} {A : ActualChartSprayGerm G p} {q : E} (B : ActualBasedNormalBall G p A q)
    {v : E} (hv : v ∈ Metric.ball (0:E) B.radius) (hshort : anchorRadialNorm G p q v < B.barrier) :
    let γ := nativeGeodesicInChart A (q,v)
    ContMDiffOn IR IE ∞ γ T ∧ OriginalNormalizedMinimizer G ((extChartAt IE p).symm q) (B.point v) γ ∧
      ∀ η, OriginalNormalizedMinimizer G ((extChartAt IE p).symm q) (B.point v) η → EqOn η γ T := by
  let c := extChartAt IE p
  let γ := nativeGeodesicInChart A (q,v)
  have hz := B.closed_unit v (Metric.ball_subset_closedBall hv)
  have hT : T ⊆ Ioo (-2:ℝ) 2 := fun _ ht => ⟨by linarith [ht.1],by linarith [ht.2]⟩
  have hS : ContMDiffOn IR IE ∞ γ T := (nativeGeodesicInChart_smooth A hz).mono hT
  have h0 : γ 0 = c.symm q := (nativeGeodesicInChart_initial A hz).1
  have h1 : γ 1 = B.point v := by
    change c.symm (A.exp (q,v)) = c.symm (B.e v)
    rw [B.apply_eq]
  have hV (t : ℝ) (ht : t ∈ Ioo (0:ℝ) 1) :
      intrinsicSpeed G γ t = anchorRadialNorm G p q v := by
    have hG := nativeGeodesicInChart_metric_energy A hz (hT (mem_Icc_of_Ioo ht))
    exact congrArg Real.sqrt (hG.trans (chartGram_apply G p q v v).symm)
  have hL : intrinsicELength G γ 0 1 = ENNReal.ofReal (anchorRadialNorm G p q v) := by
    simpa only [sub_zero,one_mul] using intrinsicELength_of_ae_constant_speed G γ zero_le_one
      ((ae_restrict_mem measurableSet_Ioo).mono hV)
  refine ⟨hS,⟨hS.of_le (by simp),h0,h1,⟨anchorRadialNorm G p q v,hV⟩,
      hL.trans (B.short_radial_is_actual_distance hv hshort.le).symm⟩,?_⟩
  rintro η ⟨hη,hη0,hη1,hC,hMin⟩
  exact B.unique_constant_speed_minimizer η hv hshort hη hη0 hη1 hC hMin

theorem ActualBasedNormalBall.reversed_actual_normalized_minimizer
    {G : SmoothRiemannianMetric E M} {p : M} {A : ActualChartSprayGerm G p} {q : E}
    (B : ActualBasedNormalBall G p A q)
    {v : E} (hv : v ∈ Metric.ball (0:E) B.radius) (hshort : anchorRadialNorm G p q v < B.barrier) :
    let γ := nativeGeodesicInChart A (q,v) ∘ affineTime (-1) 1
    ContMDiffOn IR IE ∞ γ T ∧ OriginalNormalizedMinimizer G (B.point v) ((extChartAt IE p).symm q) γ ∧
      ∀ η, OriginalNormalizedMinimizer G (B.point v) ((extChartAt IE p).symm q) η → EqOn η γ T := by
  obtain ⟨hs,h,hu⟩ := B.actual_normalized_minimizer hv hshort
  exact ⟨hs.comp (affineTime_smooth (-1) 1).contMDiff.contMDiffOn reverseNormalized_mapsTo_unit,
    original_normalized_reverse_uniqueness h hu⟩

#print axioms OriginalNormalizedMinimizer.reverse
#print axioms ActualBasedNormalBall.actual_normalized_minimizer
#print axioms ActualBasedNormalBall.reversed_actual_normalized_minimizer
end CannasHarness.Smooth.Ch06RiemannianCoordinates
