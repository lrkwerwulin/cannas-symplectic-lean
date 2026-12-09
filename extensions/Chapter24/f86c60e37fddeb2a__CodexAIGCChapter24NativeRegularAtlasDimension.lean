import CannasHarness.CodexAIGCChapter24NativeRegularDiskAtlas
import Mathlib.LinearAlgebra.FreeModule.Finite.Matrix

/-! All actual transverse models in the globally compatible family have
dimension dim(M) - 2 dim(G), derived from their actual invertible chart
differentials at the center. -/

set_option autoImplicit false
set_option maxHeartbeats 1000000
noncomputable section
open scoped Manifold ContDiff Topology
open Module
open CannasHarness.Smooth.Ch23MomentImage

namespace CannasHarness.Smooth.Ch24FiniteSlice

variable {D G E M : Type*}
  [NormedAddCommGroup D] [NormedSpace ℝ D] [FiniteDimensional ℝ D]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [CommGroup G] [TopologicalSpace G] [ChartedSpace D G]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
  {ψ : SmoothAction D G E M} {η : SymplecticForm E M} {μ : M → D →L[ℝ] ℝ} {p : M}
  {P : E →L[ℝ] (orbitLinear ψ p).range}
  {K : Type*} [NormedAddCommGroup K] [NormedSpace ℝ K] [FiniteDimensional ℝ K]

local notation "F" => (D →L[ℝ] ℝ)
local notation "Iₑ" => 𝓘(ℝ,E)

/-- The actual chart differential is a linear isomorphism into the two
constraint directions and the actual transverse model, so the dimension
identity includes the actual moment and orbit contributions. -/
theorem NativeSmoothOverlapDisk.dimension
    (S : NativeSmoothOverlapDisk ψ μ p P K) (hμ : IsMomentMap ψ η μ)
    (hreg : Function.Surjective (momentLinear (E := E) μ p)) :
    finrank ℝ E = 2 * finrank ℝ D + finrank ℝ K ∧
      finrank ℝ K = finrank ℝ E - 2 * finrank ℝ D := by
  let O := (orbitLinear ψ p).range
  let Z := (F × O) × K
  have hD : S.cut.MDifferentiable Iₑ 𝓘(ℝ,Z) :=
    ⟨S.smooth_cut.mdifferentiableOn (by simp),S.smooth_inv.mdifferentiableOn (by simp)⟩
  let A : E ≃L[ℝ] Z := hD.mfderiv S.at_base
  have hRank : finrank ℝ E = finrank ℝ Z := A.toLinearEquiv.finrank_eq
  have hO : finrank ℝ O = finrank ℝ D :=
    (LinearEquiv.ofInjective (orbitLinear ψ p)
      ((moment_surjective_iff_orbit_injective ψ η μ hμ p).mp hreg)).symm.finrank_eq
  have hF : finrank ℝ F = finrank ℝ D :=
    ((LinearMap.toContinuousLinearMap : (D →ₗ[ℝ] ℝ) ≃ₗ[ℝ] F).symm.finrank_eq).trans
      (Module.finrank_linearMap_self ℝ ℝ D)
  change finrank ℝ E = finrank ℝ ((F × O) × K) at hRank
  rw [Module.finrank_prod,Module.finrank_prod,hF,hO] at hRank
  exact ⟨by omega,by omega⟩

variable [LieGroup 𝓘(ℝ,D) ∞ G] [CompactSpace G] [T2Space M]

/-- The common dimension of the entire actual regular chart family. -/
theorem NativeRegularDiskChart.finrank_model
    {hμ : IsMomentMap ψ η μ} {ξ : F} {hreg : NativeRegularMomentValue E μ ξ}
    (c : NativeRegularDiskChart hμ ξ hreg) :
    finrank ℝ (momentCutKernel μ c.base.val c.P) = finrank ℝ E - 2 * finrank ℝ D :=
  (c.model.dimension hμ (hreg c.base)).2

/-- Every actual model can be coordinatized in the same finite
Euclidean dimension. The model action is still the genuine chart
stabilizer action, not a substituted quotient space. -/
def NativeRegularDiskChart.euclideanModel
    {hμ : IsMomentMap ψ η μ} {ξ : F} {hreg : NativeRegularMomentValue E μ ξ}
    (c : NativeRegularDiskChart hμ ξ hreg) :
    momentCutKernel μ c.base.val c.P ≃L[ℝ]
      EuclideanSpace ℝ (Fin (finrank ℝ E - 2 * finrank ℝ D)) :=
  ContinuousLinearEquiv.ofFinrankEq
    (c.finrank_model.trans finrank_euclideanSpace_fin.symm)

end CannasHarness.Smooth.Ch24FiniteSlice
