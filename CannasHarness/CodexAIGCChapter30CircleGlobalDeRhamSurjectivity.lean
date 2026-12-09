import CannasHarness.CodexAIGCChapter30CircleFixedCoverDeRhamSurjectivity

set_option autoImplicit false
set_option warningAsError true
noncomputable section
open scoped ContDiff Manifold
open Set
namespace CannasHarness.Smooth.Ch30Chern
variable {E B : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace B] [ChartedSpace E B]
  [IsManifold 𝓘(ℝ,E) ∞ B] [T2Space B] [SigmaCompactSpace B]

/-- The inherited partition is indexed by this actual cover, with
topological supports subordinate to its given open sets. -/
theorem PointOpenCover.exists_subordinateSmoothPartition (O : PointOpenCover B) :
    ∃ p : SmoothPartitionOfUnity B 𝓘(ℝ,E) B (univ : Set B), p.IsSubordinate O.opens := by
  apply SmoothPartitionOfUnity.exists_isSubordinate 𝓘(ℝ,E) isClosed_univ O.opens O.isOpen_opens
  intro x _
  exact mem_iUnion.mpr ⟨x,O.mem_opens x⟩

/-- Actual surjectivity of ordinary de Rham augmentation for Hausdorff
sigma-compact smooth manifolds with finite-dimensional real model. -/
theorem deRhamH2ToGlobalTotal_surjective :
    Function.Surjective (deRhamH2ToGlobalTotal (E := E) (B := B)) := by
  intro y
  induction y using Quotient.inductionOn with
  | h z =>
    obtain ⟨p,hp⟩ := PointOpenCover.exists_subordinateSmoothPartition (E := E) z.1
    exact fixedCoverTotalH2_in_global_ordinary_image z.1 p hp z.2

#print axioms PointOpenCover.exists_subordinateSmoothPartition
#print axioms deRhamH2ToGlobalTotal_surjective
end CannasHarness.Smooth.Ch30Chern

