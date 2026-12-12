import CannasHarness.Chapter27ActualHW21TangentAInChart
import CannasHarness.Chapter27ActualHW21InversePolarFactor

/-!
# The actual smooth compatible J on the manifold's native tangent bundle

The symplectic musical map uses the exact original tensor and the
actual Haar metric. The canonical positive root and its inverse
intertwine the real chart transitions and the moving-base action.
-/

set_option autoImplicit false
set_option warningAsError true
set_option quotPrecheck false
set_option maxHeartbeats 3100000
set_option synthInstance.maxHeartbeats 65000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Function Bundle
open scoped Manifold ContDiff

namespace CannasHarness.Smooth.Ch27HW21NativePolar
open Ch06RiemannianCoordinates Ch27HW21PositivePolar Ch27HW21InvariantMetric
open CannasHarness.Chapter29StandardCircleProductManifold

variable {E M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
local notation "I" => 𝓘(ℝ,E)

theorem hw21TangentA_negSquare_locus (G : SmoothRiemannianMetric E M) {w : Form E M 2}
    (hW : w.IsNondegenerate) (p : M) : hw21NegSquare (hw21TangentA G w p) ∈ hw21PositiveMetricLocus E :=
  hw21NegSquare_locus (hw21TangentMetricFlat G p) (hw21TangentA G w p)
    (G.metric p).symmetric (G.metric p).positive (hw21TangentA_skew G w p)
    (hw21TangentA_injective G hW p)

theorem hw21ChartA_injective (G : SmoothRiemannianMetric E M) {w : Form E M 2}
    (hW : w.IsNondegenerate) (p : M) {y : E} (hy : y ∈ (extChartAt I p).target) :
    Injective (hw21ChartA G w p y) := by
  apply (injective_iff_map_eq_zero _).2
  intro x hx
  have h := DFunLike.congr_fun (hw21ChartA_transport G w p hy) x
  change hw21TangentA G w ((extChartAt I p).symm y) (hw21ChartInvD p y x) =
    hw21ChartInvD p y (hw21ChartA G w p y x) at h
  rw [hx,map_zero] at h
  have h₀ := (injective_iff_map_eq_zero _).1
    (hw21TangentA_injective G hW ((extChartAt I p).symm y)) _ h
  exact (injective_iff_map_eq_zero _).1 (hw21ChartInvD_invertible p hy).injective _ h₀

theorem hw21ChartGram_symm (G : SmoothRiemannianMetric E M) (p : M) (y u v : E) :
    chartGram G p y u v = chartGram G p y v u := by
  rw [chartGram_apply,chartGram_apply]
  exact (G.metric _).symmetric _ _

theorem hw21ChartA_skew (G : SmoothRiemannianMetric E M) (w : Form E M 2)
    (p : M) {y : E} (hy : y ∈ (extChartAt I p).target) (u v : E) :
    chartGram G p y (hw21ChartA G w p y u) v =
      -chartGram G p y u (hw21ChartA G w p y v) := by
  have hG := hw21MetricGram_invertible _ (chartGram_positive G p hy)
  rw [hw21ChartGram_symm G p y u (hw21ChartA G w p y v)]
  simp only [hw21ChartA,hw21Raise_pair _ _ hG]
  exact hw21FormFlat_skew (w.inChart p y) u v

theorem hw21ChartA_negSquare_locus (G : SmoothRiemannianMetric E M) {w : Form E M 2}
    (hW : w.IsNondegenerate) (p : M) {y : E} (hy : y ∈ (extChartAt I p).target) :
    hw21NegSquare (hw21ChartA G w p y) ∈ hw21PositiveMetricLocus E :=
  hw21NegSquare_locus (chartGram G p y) (hw21ChartA G w p y) (hw21ChartGram_symm G p y)
    (chartGram_positive G p hy) (hw21ChartA_skew G w p hy) (hw21ChartA_injective G hW p hy)

omit [FiniteDimensional ℝ E] [IsManifold I ∞ M] in
theorem hw21TangentFormFlat_eval (w : Form E M 2) (p : M) (u v : E) :
    hw21TangentFormFlat w p u v = Form.eval₂ w p u v := by
  rw [hw21TangentFormFlat,hw21FormFlat_eval]
  rfl

/-- Actual original tangent operator J, using no chosen coordinate atlas
other than the manifold's and no separately supplied positive root. -/
def hw21TangentJ (G : SmoothRiemannianMetric E M) (w : Form E M 2) (p : M) : Op E :=
  hw21PolarRotation (hw21TangentA G w p)

theorem hw21TangentJ_properties (G : SmoothRiemannianMetric E M) {w : Form E M 2}
    (hW : w.IsNondegenerate) (p : M) :
    (∀ u : E, hw21TangentJ G w p (hw21TangentJ G w p u) = -u) ∧
      (∀ u v : E, Form.eval₂ w p u (hw21TangentJ G w p v) =
        Form.eval₂ w p v (hw21TangentJ G w p u)) ∧
      ∀ u : E, u ≠ 0 → 0 < Form.eval₂ w p u (hw21TangentJ G w p u) := by
  have hPair (u v : E) :
      hw21TangentMetricFlat G p (hw21TangentA G w p u) v = hw21TangentFormFlat w p u v := by
    rw [hw21TangentMetricFlat,hw21BilinGram_eval,hw21TangentFormFlat_eval]
    exact hw21TangentA_pair G w p u v
  have h := hw21PolarRotation_properties (hw21TangentMetricFlat G p) (hw21TangentFormFlat w p)
    (hw21TangentA G w p) (G.metric p).symmetric (G.metric p).positive (hw21TangentA_skew G w p)
    (hw21TangentA_injective G hW p) hPair
  refine ⟨fun u => DFunLike.congr_fun h.1 u, ?_, ?_⟩
  · intro u v
    simpa only [hw21TangentJ,hw21TangentFormFlat_eval] using h.2.2.1 u v
  · intro u hu
    simpa only [hw21TangentJ,hw21TangentFormFlat_eval] using h.2.2.2 u hu

/-- Transport along the actual inverse chart, so the coordinate operator
is obtained from the actual tangent field and not assigned separately. -/
theorem hw21TangentJ_inChart (G : SmoothRiemannianMetric E M) {w : Form E M 2}
    (hW : w.IsNondegenerate) (p : M) {y : E} (hy : y ∈ (extChartAt I p).target) :
    hw21EndoInChart (hw21TangentJ G w) p y = hw21PolarRotation (hw21ChartA G w p y) := by
  have h := hw21PolarRotation_intertwines (hw21TangentA_negSquare_locus G hW _)
    (hw21ChartA_negSquare_locus G hW p hy) (hw21ChartA_transport G w p hy)
  unfold hw21EndoInChart hw21TangentJ
  rw [h,←mul_assoc,hw21ChartD_mul_invD p hy,one_mul]

variable [T2Space M]

theorem hw21TangentJ_chartSmooth (G : SmoothRiemannianMetric E M) {w : Form E M 2}
    (hw : w.IsSmooth) (hW : w.IsNondegenerate) (p : M) :
    ContDiffOn ℝ ∞ (hw21EndoInChart (hw21TangentJ G w) p) (extChartAt I p).target := by
  have h := hw21PolarRotation_family_contDiffOn (hw21ChartA G w p)
    (hw21ChartA_contDiffOn G w hw p) (fun _ hy => hw21ChartA_negSquare_locus G hW p hy)
  exact h.congr (fun y hy => hw21TangentJ_inChart G hW p hy)

variable {K : Type} [Fintype K]
local notation "T" => (K → Circle)
local notation "D" => CircleProductModel K
local instance hw21JAtlas : ChartedSpace D T := standardCircleProductChartedSpace K

/-- Equivariance of the actual polar rotation for each group element,
on the original moving tangent fibers. -/
theorem hw21TangentJ_haarAction (ψ : SmoothAction D T E M) (w : SymplecticForm E M)
    (hψ : ψ.IsSymplectic w) (G : SmoothRiemannianMetric E M) (g : T) (p : M) :
    let d : Op E := mfderiv I I (ψ.action g) p
    hw21TangentJ (hw21HaarMetric ψ G) w.form (ψ.action g p) * d =
      d * hw21TangentJ (hw21HaarMetric ψ G) w.form p := by
  let H := hw21HaarMetric ψ G
  exact hw21PolarRotation_intertwines
    (hw21TangentA_negSquare_locus H w.isSymplectic.2.2 (ψ.action g p))
    (hw21TangentA_negSquare_locus H w.isSymplectic.2.2 p)
    (hw21TangentA_haarAction ψ w hψ G g p)

/-- A global actual invariant compatible complex field from a smooth
seed metric. This statement explicitly exposes that seed input.
The endomorphism field really acts on native tangent vectors. -/
theorem hw21InvariantCompatibleJ_of_seed (ψ : SmoothAction D T E M)
    (w : SymplecticForm E M) (hψ : ψ.IsSymplectic w) (seed : SmoothRiemannianMetric E M) :
    ∃ J : (p : M) → TangentSpace I p →L[ℝ] TangentSpace I p,
      (∀ p : M, ContDiffOn ℝ ∞ (hw21EndoInChart (fun q => show Op E from J q) p)
        (extChartAt I p).target) ∧
      (∀ p : M, ∀ u : E, J p (J p u) = -u) ∧
      (∀ p : M, ∀ u v : E, Form.eval₂ w.form p u (J p v) = Form.eval₂ w.form p v (J p u)) ∧
      (∀ p : M, ∀ u : E, u ≠ 0 → 0 < Form.eval₂ w.form p u (J p u)) ∧
      ∀ (g : T) (p : M) (u : E),
        J (ψ.action g p) (mfderiv I I (ψ.action g) p u) = mfderiv I I (ψ.action g) p (J p u) := by
  let H := hw21HaarMetric ψ seed
  let J := hw21TangentJ H w.form
  have h := fun p => hw21TangentJ_properties H w.isSymplectic.2.2 p
  refine ⟨J, hw21TangentJ_chartSmooth H w.isSymplectic.1 w.isSymplectic.2.2,
    fun p => (h p).1, fun p => (h p).2.1, fun p => (h p).2.2, ?_⟩
  intro g p u
  exact DFunLike.congr_fun (hw21TangentJ_haarAction ψ w hψ seed g p) u

#print axioms hw21TangentA_negSquare_locus
#print axioms hw21ChartA_negSquare_locus
#print axioms hw21TangentJ_properties
#print axioms hw21TangentJ_inChart
#print axioms hw21TangentJ_chartSmooth
#print axioms hw21TangentJ_haarAction
#print axioms hw21InvariantCompatibleJ_of_seed
end CannasHarness.Smooth.Ch27HW21NativePolar
