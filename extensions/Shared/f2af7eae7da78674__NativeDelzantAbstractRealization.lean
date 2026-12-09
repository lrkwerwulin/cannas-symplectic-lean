import CannasHarness.NativeLegacyFacetPresentation
import CannasHarness.NativeDelzantPresentedRealization

set_option autoImplicit false
noncomputable section
open Set
open scoped ContDiff Manifold

namespace CannasHarness.Delzant
open CannasHarness.Smooth

/-- Existence direction of Delzant's theorem, from the original
edge-basis definition alone. The produced space is the actual
symplectic quotient and its image is the supplied abstract polytope. -/
theorem nativeDelzantAbstract_realization {n : ℕ} {K : Set (Fin n → ℝ)}
    (hK : IsDelzant K) :
    ∃ (d : ℕ) (v : Fin d → Fin n → ℤ) (bounds : Fin d → ℝ)
      (hD : IsDelzant (halfspacePolytope v bounds)) (hF : IsFacetPresentation v bounds),
    let hs := (ch28Projection_surjective_of_delzant v bounds hD hF).2
    let ht := (ch28TorusProjection_surjective_connectedKernel_of_delzant v bounds hD hF).1
    letI := ch29TorusChartedSpace n
    letI := ch29TorusIsManifold n
    letI := ch29VertexChartedSpace hD hF
    letI := ch29VertexIsManifold hD hF
    let top := ch29KernelOrbitQuotient_compact_pathConnected_of_delzant v bounds hD
    letI := top.1
    letI := top.2
    CompactSpace (ch29KernelOrbitQuotient v bounds) ∧
    PathConnectedSpace (ch29KernelOrbitQuotient v bounds) ∧
    IsSymplecticToric (ch29ResidualSmoothAction hD hF ht) (ch29VertexSymplecticForm hD hF)
      (ch29OrbitQuotientDualMoment v bounds hs) ∧
    range (nativePeriodOneCoordinates ∘ ch29OrbitQuotientDualMoment v bounds hs) = K ∧
    T2Space (ch29KernelOrbitQuotient v bounds) ∧
    SecondCountableTopology (ch29KernelOrbitQuotient v bounds) := by
  obtain ⟨d,v,bounds,he,hF⟩ := nativeAbstractDelzant_legacy_presentation hK
  let hD : IsDelzant (halfspacePolytope v bounds) := he ▸ hK
  refine ⟨d,v,bounds,hD,hF,?_⟩
  dsimp only
  let top := ch29KernelOrbitQuotient_compact_pathConnected_of_delzant v bounds hD
  have hr := nativeDelzantPresented_realization hD hF
  exact ⟨top.1,top.2,hr.1,hr.2.1.trans he.symm,hr.2.2⟩

end CannasHarness.Delzant
