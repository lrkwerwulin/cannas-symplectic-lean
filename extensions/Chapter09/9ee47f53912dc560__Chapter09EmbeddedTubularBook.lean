import CannasHarness.Chapter09AmbientNormalTube
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 4000000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Filter Topology
open scoped ContDiff Manifold
namespace CannasHarness.Smooth.Ch09EmbeddedTubularBook
open Ch09AmbientNormalTopology
variable {E F M N : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M] [T2Space M] [SigmaCompactSpace M]
  [TopologicalSpace N] [ChartedSpace F N] [IsManifold 𝓘(ℝ,F) ∞ N]
local notation "IE" => 𝓘(ℝ,E)
local notation "IF" => 𝓘(ℝ,F)
local notation "IZ" => ModelWithCorners.prod IF (ModelWithCorners.tangent IE)

/-- Original Theorem9.2 for genuine smooth EMBEDDED submanifolds,
without compactness, ambient properness or Nonempty. The normal space
is the ACTUAL original ambient tangent quotient, represented by the
constructed positive metric along i on its ORIGINAL subspace topology.
The actual atlas, ambient inclusion immersion and BOTH smooth tube
inverse directions are constructed, not supplied. -/
theorem original_embedded_tubular (i : N→M) (hi : IsSmoothEmbedding (E := E) (F := F) i) :
    ∃ (b : N→PositiveInnerProduct E)
      (a : ChartedSpace E (NormalBundle (E := E) (F := F) i b)),
      letI := a
      ∃ _ : IsManifold IE ∞ (NormalBundle (E := E) (F := F) i b),
        ContMDiff IE IZ ∞ (Subtype.val : NormalBundle (E := E) (F := F) i b→N×TangentBundle IE M) ∧
        (∀ n : NormalBundle (E := E) (F := F) i b,Function.Injective
          (mfderiv IE IZ (Subtype.val : NormalBundle (E := E) (F := F) i b→N×TangentBundle IE M) n)) ∧
        (∀ p : N,Nonempty
          ((E ⧸ (show F→L[ℝ]E from mfderiv IF IE i p).toLinearMap.range) ≃ₗ[ℝ]
            normalFiber (E := E) (F := F) i b p)) ∧
        ∃ (U : TopologicalSpace.Opens (NormalBundle (E := E) (F := F) i b))
          (V : TopologicalSpace.Opens M)
          (hz : ∀ p : N,normalPoint (E := E) (F := F) (i := i) (b := b) p 0∈U)
          (_ : ∀ p : N,i p∈V) (ψ : U≃ₘ⟮IE,IE⟯V),
          ∀ p : N,(ψ ⟨normalPoint (E := E) (F := F) p 0,hz p⟩ : M)=i p := by
  let W := Ch09NonproperProperReduction.ambientOpen i hi
  let S := Ch09NonproperProperReduction.properModel i hi
  letI : SigmaCompactSpace W := Ch09NonproperProperReduction.ambientOpen_sigmaCompact i hi
  letI : LocallyCompactSpace W := Manifold.locallyCompact_of_finiteDimensional IE
  let g := Ch13SmoothMetricExhaustion.smoothMetricOfExhaustion (E := E) (CompactExhaustion.choice W)
  let b := metricAlong W S g
  have hinc : ambientInclusion W S=i := Ch09NonproperProperReduction.properModel_original i hi
  rw [← hinc]
  refine ⟨b,Ch09AmbientNormalNative.nativeAtlas W S g,?_⟩
  letI := Ch09AmbientNormalNative.nativeAtlas W S g
  refine ⟨Ch09AmbientNormalNative.native_manifold W S g,
    Ch09AmbientNormalNative.native_inclusion_smooth W S g,
    Ch09AmbientNormalNative.native_inclusion_derivative_injective W S g,
    fun p=>⟨quotientNormal W S g p⟩,?_⟩
  exact Ch09AmbientNormalTube.intrinsic_ambient_normal_tubular W S g

#print axioms original_embedded_tubular
end CannasHarness.Smooth.Ch09EmbeddedTubularBook
