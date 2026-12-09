import CannasHarness.NativeDelzantEffective
import CannasHarness.CodexAIGCUnnumbered29MomentMfderiv
import CannasHarness.CodexAIGCUnnumbered29Connectedness
import CannasHarness.CodexAIGCUnnumbered29Hausdorff
import Mathlib.LinearAlgebra.Complex.FiniteDimensional

set_option autoImplicit false

noncomputable section
open Set
open scoped ContDiff Manifold BigOperators

namespace CannasHarness.Delzant
open CannasHarness.Smooth

variable {n d : ℕ}
variable {v : Fin d → Fin n → ℤ} {bounds : Fin d → ℝ}

/-- Literal period-one lattice coordinates on the continuous dual moment. -/
def nativePeriodOneCoordinates
    (μ : ch29TorusModel n →L[ℝ] ℝ) : Fin n → ℝ :=
  fun i ↦ μ (ch29PeriodOneTangentEquiv n (Pi.single i 1))

theorem nativePeriodOneCoordinates_moment
    (hs : Function.Surjective (ch28RealProjection v))
    (q : ch29KernelOrbitQuotient v bounds) :
    nativePeriodOneCoordinates (ch29OrbitQuotientDualMoment v bounds hs q) =
      ch29OrbitQuotientMoment v bounds hs q := by
  funext i
  change ch29PeriodOneMomentDual n (ch29OrbitQuotientMoment v bounds hs q)
    (ch29PeriodOneTangentEquiv n (Pi.single i 1)) = _
  rw [ch29PeriodOneMomentDual_apply, LinearEquiv.symm_apply_apply]
  simp [Pi.single_apply, mul_ite]

/-- For a Delzant polytope given by its primitive facets, its actual quotient
is a compact connected smooth symplectic toric manifold; its genuine
Hamiltonian moment map has the given image in period-one coordinates.
The manifold and Lie algebra model spaces here are the established chart
models of the actual quotient and period-one product torus. -/
theorem nativeDelzantPresented_realization
    (hD : IsDelzant (halfspacePolytope v bounds)) (hF : IsFacetPresentation v bounds) :
    let hs := (ch28Projection_surjective_of_delzant v bounds hD hF).2
    let ht := (ch28TorusProjection_surjective_connectedKernel_of_delzant v bounds hD hF).1
    letI := ch29TorusChartedSpace n
    letI := ch29TorusIsManifold n
    letI := ch29VertexChartedSpace hD hF
    letI := ch29VertexIsManifold hD hF
    let top := ch29KernelOrbitQuotient_compact_pathConnected_of_delzant v bounds hD
    letI := top.1
    letI := top.2
    IsSymplecticToric (ch29ResidualSmoothAction hD hF ht) (ch29VertexSymplecticForm hD hF)
      (ch29OrbitQuotientDualMoment v bounds hs) ∧
    range (nativePeriodOneCoordinates ∘ ch29OrbitQuotientDualMoment v bounds hs) =
      halfspacePolytope v bounds ∧
    T2Space (ch29KernelOrbitQuotient v bounds) ∧
    SecondCountableTopology (ch29KernelOrbitQuotient v bounds) := by
  dsimp only
  let hs := (ch28Projection_surjective_of_delzant v bounds hD hF).2
  let ht := (ch28TorusProjection_surjective_connectedKernel_of_delzant v bounds hD hF).1
  letI := ch29TorusChartedSpace n
  letI := ch29TorusIsManifold n
  letI := ch29VertexChartedSpace hD hF
  letI := ch29VertexIsManifold hD hF
  let top := ch29KernelOrbitQuotient_compact_pathConnected_of_delzant v bounds hD
  letI := top.1
  letI := top.2
  refine ⟨⟨ch29ResidualSmoothAction_isSymplectic hD hF ht, ?_, ?_, ?_⟩,
    ?_, ch29KernelOrbitQuotient_t2Space v bounds, ch29KernelOrbitQuotient_secondCountableTopology v bounds⟩
  · exact ch29ResidualSmoothAction_isMomentMap hD hF hs ht
  · obtain ⟨q, hq⟩ := nativeResidual_effective_of_delzant v bounds hD hF ht
    intro g hg
    exact hq g (hg q)
  · simp [ch29TorusModel, Module.finrank_pi_fintype, finrank_euclideanSpace,
      Complex.finrank_real_complex, Nat.mul_comm]
  · have H : nativePeriodOneCoordinates ∘ ch29OrbitQuotientDualMoment v bounds hs =
        ch29OrbitQuotientMoment v bounds hs := funext (nativePeriodOneCoordinates_moment hs)
    change range (nativePeriodOneCoordinates ∘ ch29OrbitQuotientDualMoment v bounds hs) = _
    rw [H, ch29OrbitQuotientMoment_range]

end CannasHarness.Delzant
