import CannasHarness.CodexAIGCChapter24FiniteReynoldsProjection
import CannasHarness.CodexAIGCChapter24NativeStabilizerTangent

set_option autoImplicit false
noncomputable section
open scoped ContDiff Manifold
open CannasHarness.Smooth.Ch23MomentImage
open CannasHarness.Smooth.Ch24FiniteStabilizer

namespace CannasHarness.Smooth.Ch24FiniteSlice

variable {D G E M : Type*}
  [NormedAddCommGroup D] [NormedSpace ℝ D] [FiniteDimensional ℝ D]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [CommGroup G] [TopologicalSpace G] [ChartedSpace D G] [LieGroup 𝓘(ℝ,D) ∞ G]
  [CompactSpace G] [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
  [T1Space M]

/-- At a regular moment point of the compact abelian action, the actual
finite stabilizer preserves a complementary real subspace to the actual
infinitesimal orbit inside the literal kernel of the moment differential.

The linear product map is exactly "infinitesimal orbit vector + transverse
vector", not an unspecified equality of dimensions. This is the
pointwise transversality needed for any subsequent invariant slice
construction; no nonlinear slice or quotient chart is assumed or proved. -/
theorem momentRegular_exists_stabilizerInvariant_tangentSlice
    (ψ : SmoothAction D G E M) (η : SymplecticForm E M)
    (μ : M → D →L[ℝ] ℝ) (hμ : IsMomentMap ψ η μ) (p : M)
    (hreg : Function.Surjective (momentLinear (E := E) μ p)) :
    ∃ (N : Submodule ℝ (momentKernel (E := E) μ p))
      (L : (D × N) ≃L[ℝ] momentKernel (E := E) μ p),
      IsCompl (orbitInMomentKernel ψ μ p) N ∧
      (∀ g : ψ.stabilizer p, N.map (momentKernelStabilizer ψ η μ hμ p g) = N) ∧
      ∀ (x : D) (n : N), (L (x,n)).val = orbitLinear ψ p x + n.val.val := by
  letI : Finite ↥(ψ.stabilizer p) := stabilizer_finite_of_moment_regular ψ η μ hμ p hreg
  letI : Fintype ↥(ψ.stabilizer p) := Fintype.ofFinite _
  let A := momentKernelStabilizer ψ η μ hμ p
  let O := orbitInMomentKernel ψ μ p
  obtain ⟨N,hC,hN⟩ := exists_finiteInvariantComplement A O
    (momentKernelStabilizer_one ψ η μ hμ p)
    (momentKernelStabilizer_mul ψ η μ hμ p)
    (momentKernelStabilizer_fix_orbit ψ η μ hμ p)
  have hi := (moment_surjective_iff_orbit_injective ψ η μ hμ p).mp hreg
  have hO := orbitRange_le_momentKernel ψ η μ hμ p
  let lo : D ≃ₗ[ℝ] O := (LinearEquiv.ofInjective (orbitLinear ψ p) hi).trans
    (Submodule.comapSubtypeEquivOfLe hO).symm
  let L₀ : (D × N) ≃ₗ[ℝ] momentKernel (E := E) μ p :=
    (lo.prodCongr (LinearEquiv.refl ℝ N)).trans (Submodule.prodEquivOfIsCompl O N hC)
  let L : (D × N) ≃L[ℝ] momentKernel (E := E) μ p := L₀.toContinuousLinearEquiv
  exact ⟨N,L,hC,hN,fun _ _ ↦ rfl⟩

/-- The actual finite transverse decomposition at every point of the true
regular moment level from the torus example of §24.5. -/
theorem commMomentLevel_has_stabilizerInvariant_tangentSlice
    (ψ : SmoothAction D G E M) (η : SymplecticForm E M)
    (μ : M → D →L[ℝ] ℝ) (hμ : IsMomentMap ψ η μ) (ξ : D →L[ℝ] ℝ)
    (hξ : ∀ p : M, μ p = ξ → Function.Surjective (momentLinear (E := E) μ p))
    (p : NativeMomentLevel μ ξ) :
    ∃ (N : Submodule ℝ (momentKernel (E := E) μ p.val))
      (L : (D × N) ≃L[ℝ] momentKernel (E := E) μ p.val),
      IsCompl (orbitInMomentKernel ψ μ p.val) N ∧
      (∀ g : ψ.stabilizer p.val, N.map (momentKernelStabilizer ψ η μ hμ p.val g) = N) ∧
      ∀ (x : D) (n : N), (L (x,n)).val = orbitLinear ψ p.val x + n.val.val :=
  momentRegular_exists_stabilizerInvariant_tangentSlice ψ η μ hμ p.val (hξ p.val p.property)

end CannasHarness.Smooth.Ch24FiniteSlice
