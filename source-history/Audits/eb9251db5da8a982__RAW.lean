import CannasHarness.Chapter23ActualOrbitNativeDifferentials
import CannasHarness.Chapter23ActualOrbitUniformRank

set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2600000
noncomputable section
open Set Function Topology Manifold ChartedSpace
open scoped ContDiff Manifold
open CannasHarness.Smooth CannasHarness.Smooth.Ch23ActualOrbit
open CannasHarness.Smooth.Ch22HW17.ConstantRank

namespace CannasChapter23OrbitRaw
variable {D G E M : Type*}
  [NormedAddCommGroup D] [NormedSpace ℝ D] [FiniteDimensional ℝ D]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [Group G] [TopologicalSpace G] [ChartedSpace D G] [LieGroup 𝓘(ℝ,D) ∞ G] [CompactSpace G]
  [TopologicalSpace M] [T2Space M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]

theorem actual_native_nonfree_compact_orbit_smooth_quotient
    (ψ : SmoothAction D G E M) (p : M) :
    let o : Set M := Set.range (fun g : G => ψ.action g p)
    let R := LinearMap.range (fderiv ℝ
      (fun x : D => chartAt E p (ψ.action ((chartAt D (1:G)).symm x) p))
      (chartAt D (1:G) 1)).toLinearMap
    let Q := G ⧸ ψ.stabilizer p
    ∃ (cO : ChartedSpace R o) (cQ : ChartedSpace R Q),
      letI := cO
      letI := cQ
      IsManifold 𝓘(ℝ,R) ∞ o ∧ IsManifold 𝓘(ℝ,R) ∞ Q ∧
      IsCompact o ∧ IsClosed o ∧ IsEmbedding (Subtype.val : o → M) ∧
      ContMDiff 𝓘(ℝ,R) 𝓘(ℝ,E) ∞ (Subtype.val : o → M) ∧
      (∀ q : o, Function.Injective (mfderiv 𝓘(ℝ,R) 𝓘(ℝ,E) (Subtype.val : o → M) q)) ∧
      (∀ q : o, Module.finrank ℝ R = Module.finrank ℝ
        (mfderiv 𝓘(ℝ,D) 𝓘(ℝ,E) (fun g : G => ψ.action g q.val) (1:G)).range) ∧
      ContMDiff 𝓘(ℝ,D) 𝓘(ℝ,R) ∞ (QuotientGroup.mk : G → Q) ∧
      (∀ g : G, Function.Surjective (mfderiv 𝓘(ℝ,D) 𝓘(ℝ,R) (QuotientGroup.mk : G → Q) g)) ∧
      ∃ f : Q ≃ₘ⟮𝓘(ℝ,R),𝓘(ℝ,R)⟯ o, ∀ g : G, (f (QuotientGroup.mk g)).val = ψ.action g p := by
  let H := Classical.choice (actual_orbit_chart_graph ψ p)
  let B := exactOrbitPatch ψ p H
  refine ⟨actualOrbitChartedSpace ψ p H B,actualCosetChartedSpace ψ p H B,
    actualOrbitIsManifold ψ p H B,actualCosetIsManifold ψ p H B,
    Ch22OrbitStabilizer.compact_actual_orbit ψ p,
    Ch22OrbitStabilizer.closed_actual_orbit ψ p,IsEmbedding.subtypeVal,
    actualOrbit_inclusion_smooth ψ p H B,actualOrbit_inclusion_derivative_injective ψ p H B,
    actualOrbit_model_dimension ψ p,actualCosetProjection_smooth ψ p H B,
    actualCosetProjection_derivative_surjective ψ p H B,
    actualCompactOrbitDiffeomorph ψ p H B,actualCompactOrbitDiffeomorph_mk ψ p H B⟩

#print axioms actual_native_nonfree_compact_orbit_smooth_quotient
end CannasChapter23OrbitRaw
