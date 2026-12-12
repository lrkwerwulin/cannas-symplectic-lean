import CannasHarness.Chapter09NativeNearbyLagrangianGraph
import Mathlib.Topology.UniformSpace.OfCompactT2
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 2400000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Filter Topology Bundle
open scoped ContDiff Manifold
namespace CannasHarness.Smooth.Ch09OriginalNearbyLagrangianGraph
open Ch09CanonicalZeroSection Ch09PartialCotangentProjection Ch09WeinsteinNativeC1Transfer
open Ch09NativeC1IdentityDiffeomorphism Ch09ActualGraphReparametrization
variable {E F M N : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M] [T2Space M] [SigmaCompactSpace M]
  [TopologicalSpace N] [ChartedSpace F N] [IsManifold 𝓘(ℝ,F) ∞ N] [CompactSpace N] [Nonempty N]
local notation "IE" => 𝓘(ℝ,E)
local notation "IF" => 𝓘(ℝ,F)
local notation "IC" => 𝓘(ℝ,CotangentModel F)
local notation "C" => CotangentBundle F N
local notation "TM" => TangentBundle IE M
local notation "TN" => TangentBundle IF N
local instance : IsManifold IC ∞ C := Ch02Cotangent.cotangent_manifold

/-- Actual nearby-Lagrangian closed-form graph and exact intersection zero
set in the ORIGINAL topological-manifold signature. Even a base uniformity
or tangent uniformity is not supplied: the genuine compact uniformity and
compatible true tangent uniformity are constructed. Only the original
ambient compatible uniformities from the historical C1Near API are inputs.
No two-intersection/H1/extrema conclusion is claimed yet. -/
theorem actual_nearby_graph_original_topology (S : ClosedSubmanifold F N E M)
    (w : SymplecticForm E M) (hLag : IsLagrangianSubmanifold w S)
    (u : UniformSpace M) (hu : u.toTopologicalSpace = (inferInstance : TopologicalSpace M))
    (ut : UniformSpace TM) (hut : ut.toTopologicalSpace = (inferInstance : TopologicalSpace TM)) :
    ∃ r : PartialDiffeomorph IC IE C M ∞,
      (∀ p : N, zero p ∈ r.source ∧ S.inclusion p ∈ r.target ∧ r (zero p) = S.inclusion p) ∧
      (∀ q ∈ r.source, Form.pullback (E := CotangentModel F) r w.form q =
        canonicalCotangentForm (E := F) (M := N) q) ∧
      ∃ A ∈ u.uniformity, ∃ K : Set TN, IsCompact K ∧ ∃ W ∈ ut.uniformity,
        ∀ T : ClosedSubmanifold F N E M, IsLagrangianSubmanifold w T →
          C1Near A K W T.inclusion S.inclusion →
          ∃ (ψ : N ≃ₘ⟮IF,IF⟯ N) (μ : Form F N 1),
            (ψ : N → N) = projection r ∘ T.inclusion ∧ μ.IsSmooth ∧ μ.IsClosed ∧
            Ch09PartialCotangentProjection.cotangentLift r T.inclusion =
              cotangentSection μ ∘ (ψ : N → N) ∧
            (∀ p, cotangentSection μ p ∈ r.source) ∧
            T.inclusion = (r : C → M) ∘ cotangentSection μ ∘ (ψ : N → N) ∧
            range T.inclusion ∩ range S.inclusion = S.inclusion '' {p : N | μ p = 0} := by
  letI : T2Space N := T2Space.of_injective_continuous S.closedEmbedding.2.1 S.closedEmbedding.1.1.continuous
  letI : UniformSpace N := uniformSpaceOfCompactR1
  exact Ch09NativeNearbyLagrangianGraph.actual_nearby_lagrangian_graph S w hLag u hu ut hut

#print axioms actual_nearby_graph_original_topology
end CannasHarness.Smooth.Ch09OriginalNearbyLagrangianGraph
