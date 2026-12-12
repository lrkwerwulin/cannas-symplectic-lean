import CannasHarness.Chapter06ConvexTubularComplete
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 3500000
noncomputable section
open Set Filter Topology Bundle
open scoped ContDiff Manifold
namespace CannasHarness.Smooth.Convex65RawAudit
open Ch06PositiveQuadraticControl Ch06NativeNormalQuadratic Ch06ConvexNormalRefinement
open Ch06ConvexTubularComplete Ch09GeneralNormalAtlas

theorem raw_actual_uniform_control {X V : Type*} [TopologicalSpace X]
    [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    (B:X→V→L[ℝ]StrongDual ℝ V) (p:X) (hB:ContinuousAt B p)
    (hpos:∀v:V,v≠0→0<B p v v):
    ∃c:ℝ,0<c ∧ ∀ᶠq in 𝓝 p,∀v:V,c*‖v‖*‖v‖≤B q v v:=locally_uniform_coercive B p hB hpos

theorem raw_original_normal_topology {E F M N : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
    [T2Space M] [SigmaCompactSpace M]
    [TopologicalSpace N] [ChartedSpace F N] [IsManifold 𝓘(ℝ,F) ∞ N]
    (S:ClosedSubmanifold F N E M) (g:SmoothRiemannianMetric E M):
    Continuous (lengthSq S g):=lengthSq_continuous S g

theorem raw_actual_fiber_convex {E F M N : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
    [T2Space M] [SigmaCompactSpace M]
    [TopologicalSpace N] [ChartedSpace F N] [IsManifold 𝓘(ℝ,F) ∞ N]
    (S:ClosedSubmanifold F N E M) (g:SmoothRiemannianMetric E M) (p:N) (r:ℝ):
    Convex ℝ {v:orthogonalNormalFiber S g p | lengthSq S g (orthogonalNormalPoint p v)<r}:=
  lengthSq_fiber_convex S g p r

theorem raw_constructed_convex_refinement {E F M N : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
    [T2Space M] [SigmaCompactSpace M]
    [TopologicalSpace N] [ChartedSpace F N] [IsManifold 𝓘(ℝ,F) ∞ N]
    [T2Space N] [SigmaCompactSpace N]
    (S:ClosedSubmanifold F N E M) (g:SmoothRiemannianMetric E M)
    (O:Set (OrthogonalNormalBundle S g)) (hO:IsOpen O)
    (hz:∀p:N,orthogonalNormalPoint (S := S) (g := g) p 0∈O):
    ∃ρ:N→ℝ,ContMDiff 𝓘(ℝ,F) 𝓘(ℝ,ℝ) ∞ ρ ∧ (∀p:N,0<ρ p) ∧
      ∃V:Set (OrthogonalNormalBundle S g),IsOpen V ∧
        (∀p:N,orthogonalNormalPoint (S := S) (g := g) p 0∈V) ∧ V⊆O ∧
        (∀p:N,Convex ℝ {v:orthogonalNormalFiber S g p | orthogonalNormalPoint p v∈V}):=exists_convex_normal_refinement S g O hO hz

theorem raw_literal_original_convex_tube {E F M N : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
    [T2Space M] [SigmaCompactSpace M]
    [TopologicalSpace N] [ChartedSpace F N] [IsManifold 𝓘(ℝ,F) ∞ N]
    (S:ClosedSubmanifold F N E M) (g:SmoothRiemannianMetric E M):
    letI:=nativeAtlas S g
    ∃(U₀:TopologicalSpace.Opens (OrthogonalNormalBundle S g)) (U:TopologicalSpace.Opens M)
      (hz:∀p:N,orthogonalNormalPoint (S := S) (g := g) p 0∈U₀)
      (_:∀p:N,S.inclusion p∈U) (ψ:U₀≃ₘ⟮𝓘(ℝ,E),𝓘(ℝ,E)⟯U),
      (∀p:N,(ψ ⟨orthogonalNormalPoint p 0,hz p⟩:M)=S.inclusion p) ∧
      ∀p:N,Convex ℝ {v:orthogonalNormalFiber S g p | orthogonalNormalPoint p v∈U₀}:=original_convex_tubular_theorem_6_5 S g

theorem raw_original_metric_not_supplied {E F M N : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
    [T2Space M] [SigmaCompactSpace M]
    [TopologicalSpace N] [ChartedSpace F N] [IsManifold 𝓘(ℝ,F) ∞ N]
    (S:ClosedSubmanifold F N E M):
    ∃g:SmoothRiemannianMetric E M,
    letI:=nativeAtlas S g
    ∃(U₀:TopologicalSpace.Opens (OrthogonalNormalBundle S g)) (U:TopologicalSpace.Opens M)
      (hz:∀p:N,orthogonalNormalPoint (S := S) (g := g) p 0∈U₀)
      (_:∀p:N,S.inclusion p∈U) (ψ:U₀≃ₘ⟮𝓘(ℝ,E),𝓘(ℝ,E)⟯U),
      (∀p:N,(ψ ⟨orthogonalNormalPoint p 0,hz p⟩:M)=S.inclusion p) ∧
      ∀p:N,Convex ℝ {v:orthogonalNormalFiber S g p | orthogonalNormalPoint p v∈U₀}:=original_convex_tubular_metric_constructed S

theorem raw_unchanged_historical_bridge {E F M N : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
    [T2Space M] [SigmaCompactSpace M]
    [TopologicalSpace N] [ChartedSpace F N] [IsManifold 𝓘(ℝ,F) ∞ N]
    [Nonempty N] (S:ClosedSubmanifold F N E M) (g:SmoothRiemannianMetric E M):
    convexNormalTubularStatement S g:=convex_normal_tubular_historical_api S g

theorem raw_old_representation_not_original_failure {E F M N : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
    [T2Space M] [SigmaCompactSpace M]
    [TopologicalSpace N] [ChartedSpace F N] [IsManifold 𝓘(ℝ,F) ∞ N]
    [IsEmpty N] [Nonempty M] (S:ClosedSubmanifold F N E M) (g:SmoothRiemannianMetric E M):
    ¬convexNormalTubularStatement S g:=historical_convex_api_empty_obstruction S g

#print axioms raw_actual_uniform_control
#print axioms raw_original_normal_topology
#print axioms raw_actual_fiber_convex
#print axioms raw_constructed_convex_refinement
#print axioms raw_literal_original_convex_tube
#print axioms raw_original_metric_not_supplied
#print axioms raw_unchanged_historical_bridge
#print axioms raw_old_representation_not_original_failure
end CannasHarness.Smooth.Convex65RawAudit
