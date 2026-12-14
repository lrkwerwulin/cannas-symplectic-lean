import CannasHarness.Chapter30ActualOriginalTorusNearbyFreeLevels
import Mathlib.Geometry.Manifold.MFDeriv.Basic
import Mathlib.Topology.MetricSpace.ProperSpace

/-! Intersect the true free-value neighbourhood with an actual
previously supplied native regular band of the SAME proper moment
map, retaining a nested compact buffer and physical saturation. -/

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 850000
set_option maxRecDepth 2048
set_option Elab.async false

noncomputable section
namespace Cannas.ActualBookNearbyFree
open Set Function Manifold
open scoped Manifold

variable {I M E F : Type*} [Finite I]
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [ProperSpace F]
  [TopologicalSpace M] [T2Space M] [ChartedSpace E M]
  [MulAction (BookRadianTorus I) M] [ContinuousSMul (BookRadianTorus I) M]

/-- Retain precisely the true closed regular-buffer output of the
old proper-regular-band theorem on this same original map. Since
its exact object graph is not resident we do not reprove or claim
that input, and no smooth band product is needed for this join. -/
theorem actual_book_original_proper_free_regular_common_band
    (μ : M → F) (hμ : IsProperMap μ)
    (hInv : ∀ (g : BookRadianTorus I) x, μ (g • x) = μ x) {c : F}
    (hFree : ∀ x : M, μ x = c → ∀ g : BookRadianTorus I, g • x = x → g = 1)
    (hRegularBand : ∃ R > 0, ∀ p ∈ μ ⁻¹' Metric.closedBall c (2*R),
      Surjective (mfderiv 𝓘(ℝ,E) 𝓘(ℝ,F) μ p)) :
    ∃ r > 0, IsCompact (μ ⁻¹' Metric.closedBall c (2*r)) ∧
      IsOpen (μ ⁻¹' Metric.ball c r) ∧
      (∀ (g : BookRadianTorus I) x, g • x ∈ μ ⁻¹' Metric.ball c r ↔
        x ∈ μ ⁻¹' Metric.ball c r) ∧
      (∀ p ∈ μ ⁻¹' Metric.closedBall c (2*r),
        Surjective (mfderiv 𝓘(ℝ,E) 𝓘(ℝ,F) μ p) ∧
          ∀ g : BookRadianTorus I, g • p = p → g = 1) := by
  obtain ⟨ε,hε,hf⟩ := actual_book_proper_original_torus_nearby_fibres_free μ hμ hFree
  obtain ⟨R,hR,hRegular⟩ := hRegularBand
  let r := min R (ε/4)
  have hr : 0 < r := lt_min hR (by positivity)
  have hRr : r ≤ R := min_le_left _ _
  have hεr : r ≤ ε/4 := min_le_right _ _
  have h2r : 2*r < ε := by linarith
  refine ⟨r,hr,hμ.isCompact_preimage (isCompact_closedBall c (2*r)),
    Metric.isOpen_ball.preimage hμ.continuous,?_,?_⟩
  · intro g x
    change μ (g • x) ∈ Metric.ball c r ↔ μ x ∈ Metric.ball c r
    rw [hInv]
  · intro p hp
    have hp' : μ p ∈ Metric.closedBall c (2*r) := hp
    have ht₁ : μ p ∈ Metric.closedBall c (2*R) :=
      Metric.closedBall_subset_closedBall (by linarith) hp'
    have ht₂ : μ p ∈ Metric.ball c ε := Metric.closedBall_subset_ball h2r hp'
    exact ⟨hRegular p ht₁,hf (μ p) ht₂ p rfl⟩

end Cannas.ActualBookNearbyFree
