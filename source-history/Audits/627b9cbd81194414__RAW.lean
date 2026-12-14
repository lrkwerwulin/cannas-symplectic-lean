import CannasHarness.Chapter24ActualFirstMomentRegularWindow

set_option autoImplicit false
set_option warningAsError true
open Function Set Topology Manifold
open scoped ContDiff Manifold
open CannasHarness.Smooth
open CannasHarness.Smooth.Ch24ActualFirstRegular

namespace CannasRaw24FirstRegular

variable {C D E G M : Type}
  [NormedAddCommGroup C] [NormedSpace ℝ C] [FiniteDimensional ℝ C]
  [NormedAddCommGroup D] [NormedSpace ℝ D] [FiniteDimensional ℝ D]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [Group G] [TopologicalSpace G] [ChartedSpace D G] [LieGroup 𝓘(ℝ,D) ∞ G]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
  (ψ : SmoothAction D G E M) (w : SymplecticForm E M)
  (μ : M → D →L[ℝ] ℝ) (hm : IsMomentMap ψ w μ)
  (N : Subgroup G) [ChartedSpace C N] [LieGroup 𝓘(ℝ,C) ∞ N]
  (hi : ContMDiff 𝓘(ℝ,C) 𝓘(ℝ,D) ∞ (Subtype.val : N → G))

include hi hm in
theorem literalActualFirstRegularWindow
    (hf : ∀ x : M, μ x = 0 → ∀ g : G, ψ.action g x = x → g = 1) :
    let I : C →L[ℝ] D := mfderiv 𝓘(ℝ,C) 𝓘(ℝ,D) (Subtype.val : N → G) (1 : N)
    let μN : M → C →L[ℝ] ℝ := fun x ↦ (μ x).comp I
    Injective I ∧
    (∀ x : M, μ x = 0 → Surjective (mfderiv 𝓘(ℝ,E) 𝓘(ℝ,C →L[ℝ] ℝ) μN x)) ∧
    ∃ U : Set M, U = {x : M | Surjective (mfderiv 𝓘(ℝ,E) 𝓘(ℝ,D →L[ℝ] ℝ) μ x)} ∧
      IsOpen U ∧ μ ⁻¹' {0} ⊆ U ∧
      (∀ g x, x ∈ U → ψ.action g x ∈ U) ∧
      ∀ x ∈ U, Surjective (mfderiv 𝓘(ℝ,E) 𝓘(ℝ,C →L[ℝ] ℝ) μN x) :=
  ⟨actual_subgroup_identityDerivative_injective N hi,
    actualFirstMoment_regular_at_originalZero ψ w μ hm N hi hf,
    actualFirstMoment_invariant_open_regular_window ψ w μ hm N hi hf⟩

#print axioms literalActualFirstRegularWindow
end CannasRaw24FirstRegular
