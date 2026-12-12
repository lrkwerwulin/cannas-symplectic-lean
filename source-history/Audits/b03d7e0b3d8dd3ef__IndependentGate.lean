import CannasHarness.Chapter09NearbySymplectomorphismFixedPointsRepaired
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 3000000
noncomputable section
open Set Filter Topology Bundle
open scoped ContDiff Manifold
namespace CannasHarness.Smooth.Repaired96RawAudit
open Ch09NativeProductTangentPairing Ch09GraphC1Transfer Ch09NearbySymplectomorphismFixedPointsRepaired
open Ch03GraphLagrangianComplete Ch03TwistedProductSymplectic
local instance rawProductCharts {E M : Type*} [NormedAddCommGroup E]
    [TopologicalSpace M] [ChartedSpace E M] : ChartedSpace (E×E) (M×M) := by
  change ChartedSpace (ModelProd E E) (M×M)
  infer_instance
local instance rawProductManifold {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M] :
    IsManifold 𝓘(ℝ,E×E) ∞ (M×M) := by
  rw [modelWithCornersSelf_prod]
  exact IsManifold.prod M M
theorem raw_pair_coordinates {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
 (a b : M) (z : (TangentBundle 𝓘(ℝ,E) M)×(TangentBundle 𝓘(ℝ,E) M))
    (ha : z.1.proj ∈ (chartAt E a).source) (hb : z.2.proj ∈ (chartAt E b).source) :
    ((trivializationAt (E×E) (TangentSpace 𝓘(ℝ,E×E)) (a,b)) (pairTangent z)).2 =
      (((trivializationAt E (TangentSpace 𝓘(ℝ,E)) a) z.1).2,
       ((trivializationAt E (TangentSpace 𝓘(ℝ,E)) b) z.2).2) :=
  pair_coordinates a b z ha hb

theorem raw_pairTangent_continuous {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
 : Continuous (pairTangent (E := E) (M := M)) :=
  pairTangent_continuous (E := E) (M := M)

theorem raw_tangent_graph {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
 (f : M→M) (hf : ContMDiff 𝓘(ℝ,E) 𝓘(ℝ,E) ∞ f) (q : (TangentBundle 𝓘(ℝ,E) M)) :
    tangentMap 𝓘(ℝ,E) 𝓘(ℝ,E×E) (Ch03GraphLagrangianComplete.graph f) q =
      pairTangent (q,tangentMap 𝓘(ℝ,E) 𝓘(ℝ,E) f q) :=
  tangent_graph f hf q

theorem raw_compact_pair_entourage {X Z : Type*} [TopologicalSpace X] [TopologicalSpace Z]
    (u : UniformSpace X) (hu : u.toTopologicalSpace = (inferInstance : TopologicalSpace X))
    (v : UniformSpace Z) (hv : v.toTopologicalSpace = (inferInstance : TopologicalSpace Z))
    (g : X×X → Z) (hg : Continuous g) (K : Set X) (hK : IsCompact K)
    (B : Set (Z×Z)) (hB : B ∈ v.uniformity) :
    ∃ A ∈ u.uniformity, ∀ x ∈ K, ∀ y, (y,x) ∈ A → (g (x,y),g (x,x)) ∈ B :=
  compact_pair_entourage u hu v hv g hg K hK B hB

theorem raw_actual_graph_c1_transfer {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
    [CompactSpace M]

    (u : UniformSpace M) (hu : u.toTopologicalSpace = (inferInstance : TopologicalSpace M))
    (ut : UniformSpace (TangentBundle 𝓘(ℝ,E) M)) (hut : ut.toTopologicalSpace = (inferInstance : TopologicalSpace (TangentBundle 𝓘(ℝ,E) M)))
    (v : UniformSpace (M×M)) (hv : v.toTopologicalSpace = (inferInstance : TopologicalSpace (M×M)))
    (vt : UniformSpace (TangentBundle 𝓘(ℝ,E×E) (M×M))) (hvt : vt.toTopologicalSpace = (inferInstance : TopologicalSpace (TangentBundle 𝓘(ℝ,E×E) (M×M))))
    (K : Set (TangentBundle 𝓘(ℝ,E) M)) (hK : IsCompact K)
    (B : Set ((M×M)×(M×M))) (hB : B ∈ v.uniformity)
    (D : Set ((TangentBundle 𝓘(ℝ,E×E) (M×M))×(TangentBundle 𝓘(ℝ,E×E) (M×M)))) (hD : D ∈ vt.uniformity) :
    ∃ A ∈ u.uniformity, ∃ W ∈ ut.uniformity,
      ∀ f : M→M, ContMDiff 𝓘(ℝ,E) 𝓘(ℝ,E) ∞ f → C1Near (E := E) (F := E) A K W f id →
        C1Near (E := E×E) (F := E) B K D
          (Ch03GraphLagrangianComplete.graph f) (Ch03GraphLagrangianComplete.graph id) :=
  actual_graph_c1_transfer u hu ut hut v hv vt hvt K hK B hB D hD

/-- Exact accepted3.8 geometry; no Lagrangian graph hypothesis supplied. -/
theorem raw_actual_graph_lagrangian {E M : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M] [T2Space M]
    (w : SymplecticForm E M) (f : M ≃ₘ⟮𝓘(ℝ,E),𝓘(ℝ,E)⟯ M)
    (hf : IsSymplectomorphism w w f) :
    IsLagrangianSubmanifold (twistedSymplectic w w) (graphSubmanifold (f : M→M) f.contMDiff) :=
  (graph_lagrangian_iff w w f rfl).mp hf

/-- FULL literal original-style conclusion, with original H1(M) and
original native C1Near input. Nontrivial is explicit, not silently dropped. -/
theorem raw_literal_repaired_9_6 {E M : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
    [T2Space M] [CompactSpace M] [Nontrivial M]
    (w : SymplecticForm E M) (u : UniformSpace M)
    (ut : UniformSpace (TangentBundle 𝓘(ℝ,E) M))
    (hu : u.toTopologicalSpace = (inferInstance : TopologicalSpace M))
    (hut : ut.toTopologicalSpace = (inferInstance : TopologicalSpace (TangentBundle 𝓘(ℝ,E) M)))
    (hH : Subsingleton (DeRhamCohomology E M univ 1)) :
    ∃ V ∈ u.uniformity, ∃ K : Set (TangentBundle 𝓘(ℝ,E) M), IsCompact K ∧ ∃ W ∈ ut.uniformity,
      ∀ f : M ≃ₘ⟮𝓘(ℝ,E),𝓘(ℝ,E)⟯ M, IsSymplectomorphism w w f →
        C1Near (E := E) (F := E) V K W f id →
        ∃ x y : M, x ≠ y ∧ f x = x ∧ f y = y :=
  repaired_nearby_symplectomorphisms_fixed_points_9_6 w u ut hu hut hH

theorem raw_original_API_repaired_scope {E M : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
    [T2Space M] [CompactSpace M] [Nontrivial M]
    (w : SymplecticForm E M) (u : UniformSpace M)
    (ut : UniformSpace (TangentBundle 𝓘(ℝ,E) M)) :
    nearbySymplectomorphismsFixedPointsStatement w u ut :=
  repaired_nearby_symplectomorphisms_fixed_points_9_6 w u ut

#print axioms raw_pair_coordinates
#print axioms raw_pairTangent_continuous
#print axioms raw_tangent_graph
#print axioms raw_compact_pair_entourage
#print axioms raw_actual_graph_c1_transfer
#print axioms raw_actual_graph_lagrangian
#print axioms raw_literal_repaired_9_6
#print axioms raw_original_API_repaired_scope
end CannasHarness.Smooth.Repaired96RawAudit
