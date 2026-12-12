import CannasHarness.Chapter09OriginalNearbyLagrangianGraph
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 3000000
noncomputable section
open Set Filter Topology Bundle
open scoped ContDiff Manifold
namespace CannasHarness.Smooth.ActualNearbyGraphRawAudit
open Ch09CanonicalZeroSection Ch09PartialCotangentProjection Ch09ActualGraphReparametrization
open Ch09NativeTangentUniformity Ch09NativeNearbyLagrangianGraph Ch09OriginalNearbyLagrangianGraph
theorem raw_section_zero_iff {F N : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [TopologicalSpace N] [ChartedSpace F N] [IsManifold 𝓘(ℝ,F) ∞ N]
 (μ : Form F N 1) (p : N) :
    cotangentSection μ p = zero p ↔ μ p = 0 :=
  section_zero_iff μ p

theorem raw_reparametrize_actual_lift {F N : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [TopologicalSpace N] [ChartedSpace F N] [IsManifold 𝓘(ℝ,F) ∞ N]
    [FiniteDimensional ℝ F]
 (L : N → (CotangentBundle F N)) (hL : ContMDiff 𝓘(ℝ,F) 𝓘(ℝ,CotangentModel F) ∞ L)
    (hIsotropic : Form.pullback (E := F) L (canonicalCotangentForm (E := F) (M := N)) = 0)
    (ψ : N ≃ₘ⟮𝓘(ℝ,F),𝓘(ℝ,F)⟯ N) (hπ : (fun z : (CotangentBundle F N) => z.proj) ∘ L = (ψ : N → N)) :
    ∃ μ : Form F N 1, μ.IsSmooth ∧ μ.IsClosed ∧
      L = cotangentSection μ ∘ (ψ : N → N) :=
  reparametrize_actual_lift L hL hIsotropic ψ hπ

theorem raw_actual_intersection_zero_set {E F M N : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
    [TopologicalSpace N] [ChartedSpace F N] [IsManifold 𝓘(ℝ,F) ∞ N]
 (S T : ClosedSubmanifold F N E M)
    (r : PartialDiffeomorph 𝓘(ℝ,CotangentModel F) 𝓘(ℝ,E) (CotangentBundle F N) M ∞)
    (hz : ∀ p, zero p ∈ r.source) (hFix : ∀ p, r (zero p) = S.inclusion p)
    (hT : ∀ p, T.inclusion p ∈ r.target)
    (ψ : N ≃ₘ⟮𝓘(ℝ,F),𝓘(ℝ,F)⟯ N) (μ : Form F N 1)
    (hGraph : Ch09PartialCotangentProjection.cotangentLift r T.inclusion =
      cotangentSection μ ∘ (ψ : N → N)) :
    range T.inclusion ∩ range S.inclusion = S.inclusion '' {p : N | μ p = 0} :=
  actual_intersection_zero_set S T r hz hFix hT ψ μ hGraph

theorem raw_actual_zero_iff_intersection {E F M N : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
    [TopologicalSpace N] [ChartedSpace F N] [IsManifold 𝓘(ℝ,F) ∞ N]
 (S T : ClosedSubmanifold F N E M)
    (r : PartialDiffeomorph 𝓘(ℝ,CotangentModel F) 𝓘(ℝ,E) (CotangentBundle F N) M ∞)
    (hz : ∀ p, zero p ∈ r.source) (hFix : ∀ p, r (zero p) = S.inclusion p)
    (hT : ∀ p, T.inclusion p ∈ r.target)
    (ψ : N ≃ₘ⟮𝓘(ℝ,F),𝓘(ℝ,F)⟯ N) (μ : Form F N 1)
    (hGraph : Ch09PartialCotangentProjection.cotangentLift r T.inclusion =
      cotangentSection μ ∘ (ψ : N → N)) (p : N) :
    S.inclusion p ∈ range T.inclusion ↔ μ p = 0 :=
  actual_zero_iff_intersection S T r hz hFix hT ψ μ hGraph p

theorem raw_native_tangent_t2 {F N : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [TopologicalSpace N] [ChartedSpace F N] [IsManifold 𝓘(ℝ,F) ∞ N]
    [T2Space N]
 : T2Space (TangentBundle 𝓘(ℝ,F) N) :=
  native_tangent_t2 (F := F) (N := N)

theorem raw_exists_native_tangent_uniformity {F N : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [TopologicalSpace N] [ChartedSpace F N] [IsManifold 𝓘(ℝ,F) ∞ N]
    [FiniteDimensional ℝ F] [T2Space N]
 :
    ∃ ut : UniformSpace (TangentBundle 𝓘(ℝ,F) N), ut.toTopologicalSpace = (inferInstance : TopologicalSpace (TangentBundle 𝓘(ℝ,F) N)) :=
  exists_native_tangent_uniformity (F := F) (N := N)

theorem raw_actual_nearby_lagrangian_graph {E F M N : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M] [T2Space M] [SigmaCompactSpace M]
    [UniformSpace N] [ChartedSpace F N] [IsManifold 𝓘(ℝ,F) ∞ N] [CompactSpace N] [Nonempty N]
 (S : ClosedSubmanifold F N E M)
    (w : SymplecticForm E M) (hLag : IsLagrangianSubmanifold w S)
    (u : UniformSpace M) (hu : u.toTopologicalSpace = (inferInstance : TopologicalSpace M))
    (ut : UniformSpace (TangentBundle 𝓘(ℝ,E) M)) (hut : ut.toTopologicalSpace = (inferInstance : TopologicalSpace (TangentBundle 𝓘(ℝ,E) M))) :
    ∃ r : PartialDiffeomorph 𝓘(ℝ,CotangentModel F) 𝓘(ℝ,E) (CotangentBundle F N) M ∞,
      (∀ p : N, zero p ∈ r.source ∧ S.inclusion p ∈ r.target ∧ r (zero p) = S.inclusion p) ∧
      (∀ q ∈ r.source, Form.pullback (E := CotangentModel F) r w.form q =
        canonicalCotangentForm (E := F) (M := N) q) ∧
      ∃ A ∈ u.uniformity, ∃ K : Set (TangentBundle 𝓘(ℝ,F) N), IsCompact K ∧ ∃ W ∈ ut.uniformity,
        ∀ T : ClosedSubmanifold F N E M, IsLagrangianSubmanifold w T →
          C1Near A K W T.inclusion S.inclusion →
          ∃ (ψ : N ≃ₘ⟮𝓘(ℝ,F),𝓘(ℝ,F)⟯ N) (μ : Form F N 1),
            (ψ : N → N) = projection r ∘ T.inclusion ∧ μ.IsSmooth ∧ μ.IsClosed ∧
            Ch09PartialCotangentProjection.cotangentLift r T.inclusion =
              cotangentSection μ ∘ (ψ : N → N) ∧
            (∀ p, cotangentSection μ p ∈ r.source) ∧
            T.inclusion = (r : (CotangentBundle F N) → M) ∘ cotangentSection μ ∘ (ψ : N → N) ∧
            range T.inclusion ∩ range S.inclusion = S.inclusion '' {p : N | μ p = 0} :=
  actual_nearby_lagrangian_graph S w hLag u hu ut hut

theorem raw_actual_nearby_graph_original_topology {E F M N : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M] [T2Space M] [SigmaCompactSpace M]
    [TopologicalSpace N] [ChartedSpace F N] [IsManifold 𝓘(ℝ,F) ∞ N] [CompactSpace N] [Nonempty N]
 (S : ClosedSubmanifold F N E M)
    (w : SymplecticForm E M) (hLag : IsLagrangianSubmanifold w S)
    (u : UniformSpace M) (hu : u.toTopologicalSpace = (inferInstance : TopologicalSpace M))
    (ut : UniformSpace (TangentBundle 𝓘(ℝ,E) M)) (hut : ut.toTopologicalSpace = (inferInstance : TopologicalSpace (TangentBundle 𝓘(ℝ,E) M))) :
    ∃ r : PartialDiffeomorph 𝓘(ℝ,CotangentModel F) 𝓘(ℝ,E) (CotangentBundle F N) M ∞,
      (∀ p : N, zero p ∈ r.source ∧ S.inclusion p ∈ r.target ∧ r (zero p) = S.inclusion p) ∧
      (∀ q ∈ r.source, Form.pullback (E := CotangentModel F) r w.form q =
        canonicalCotangentForm (E := F) (M := N) q) ∧
      ∃ A ∈ u.uniformity, ∃ K : Set (TangentBundle 𝓘(ℝ,F) N), IsCompact K ∧ ∃ W ∈ ut.uniformity,
        ∀ T : ClosedSubmanifold F N E M, IsLagrangianSubmanifold w T →
          C1Near A K W T.inclusion S.inclusion →
          ∃ (ψ : N ≃ₘ⟮𝓘(ℝ,F),𝓘(ℝ,F)⟯ N) (μ : Form F N 1),
            (ψ : N → N) = projection r ∘ T.inclusion ∧ μ.IsSmooth ∧ μ.IsClosed ∧
            Ch09PartialCotangentProjection.cotangentLift r T.inclusion =
              cotangentSection μ ∘ (ψ : N → N) ∧
            (∀ p, cotangentSection μ p ∈ r.source) ∧
            T.inclusion = (r : (CotangentBundle F N) → M) ∘ cotangentSection μ ∘ (ψ : N → N) ∧
            range T.inclusion ∩ range S.inclusion = S.inclusion '' {p : N | μ p = 0} :=
  actual_nearby_graph_original_topology S w hLag u hu ut hut

#print axioms raw_section_zero_iff
#print axioms raw_reparametrize_actual_lift
#print axioms raw_actual_intersection_zero_set
#print axioms raw_actual_zero_iff_intersection
#print axioms raw_native_tangent_t2
#print axioms raw_exists_native_tangent_uniformity
#print axioms raw_actual_nearby_lagrangian_graph
#print axioms raw_actual_nearby_graph_original_topology
end CannasHarness.Smooth.ActualNearbyGraphRawAudit
