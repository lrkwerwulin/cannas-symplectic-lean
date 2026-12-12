import CannasHarness.Chapter07ActualCompactNearestRetraction
import Mathlib.Geometry.Manifold.WhitneyEmbedding

/-! Arbitrary nonempty compact Hausdorff finite-dimensional smooth manifold:
use the pinned official compact Whitney embedding, then construct the
actual smooth nearest retraction by the small, independent stationary proof. -/
set_option autoImplicit false
set_option warningAsError true
noncomputable section
open Set Topology Function
open scoped ContDiff Manifold

namespace CannasHarness.Chapter07ActualCompactWhitneyRetraction
open Chapter07ActualCompactNearestRetraction
variable {F M : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  [FiniteDimensional ℝ F] [TopologicalSpace M] [ChartedSpace F M]
  [IsManifold 𝓘(ℝ,F) ∞ M] [T2Space M] [CompactSpace M] [Nonempty M]

/-- The actual finite-dimensional Euclidean model, open neighborhood
and smooth nearest retraction are ALL produced from compactness and the
original manifold. No open atlas or tubular data is a premise. -/
theorem exists_actual_compact_whitney_retraction :
    ∃ (n : ℕ) (e : M→EuclideanSpace ℝ (Fin n)) (W : Set (EuclideanSpace ℝ (Fin n)))
      (r : EuclideanSpace ℝ (Fin n)→M),
      ContMDiff 𝓘(ℝ,F) 𝓘(ℝ,EuclideanSpace ℝ (Fin n)) ∞ e ∧
      IsClosedEmbedding e ∧ (∀ p,Injective (mfderiv 𝓘(ℝ,F) 𝓘(ℝ,EuclideanSpace ℝ (Fin n)) e p)) ∧
      IsOpen W ∧ range e⊆W ∧
      ContMDiffOn 𝓘(ℝ,EuclideanSpace ℝ (Fin n)) 𝓘(ℝ,F) ∞ r W ∧
      (∀ p,r (e p)=p) ∧ ∀ q∈W,IsNearest e q (r q) ∧ ∀ a,IsNearest e q a→a=r q := by
  obtain ⟨n,e,he,hemb,himm⟩ := exists_embedding_euclidean_of_compact (I:=𝓘(ℝ,F)) (M:=M)
  obtain ⟨W,hW,hEW,hr,hrl,hu⟩ :=
    exists_actual_compact_nearest_retraction he hemb.injective himm
  exact ⟨n,e,W,actualNearest e he.continuous,he,hemb,himm,hW,hEW,hr,hrl,
    fun q hq=>⟨actualNearest_isNearest e he.continuous q,hu q hq⟩⟩

#print axioms exists_actual_compact_whitney_retraction
end CannasHarness.Chapter07ActualCompactWhitneyRetraction
