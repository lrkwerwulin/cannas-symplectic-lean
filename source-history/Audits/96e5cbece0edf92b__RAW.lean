import CannasHarness.Chapter24ActualCompactFreeRegularWindow

set_option autoImplicit false
set_option warningAsError true
open Function Set Topology Manifold
open scoped ContDiff Manifold
open CannasHarness.Smooth
open CannasHarness.Smooth.Ch24ActualCompactFreeRegular

namespace CannasRaw24FreeRegular

variable {C D E G M : Type}
  [NormedAddCommGroup C] [NormedSpace ℝ C] [FiniteDimensional ℝ C]
  [NormedAddCommGroup D] [NormedSpace ℝ D] [FiniteDimensional ℝ D]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [Group G] [TopologicalSpace G] [CompactSpace G] [ChartedSpace D G] [LieGroup 𝓘(ℝ,D) ∞ G]
  [TopologicalSpace M] [T2Space M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
  (ψ : SmoothAction D G E M) (w : SymplecticForm E M)
  (μ : M → D →L[ℝ] ℝ) (hm : IsMomentMap ψ w μ)
  (N : Subgroup G) [ChartedSpace C N] [LieGroup 𝓘(ℝ,C) ∞ N]
  (hi : ContMDiff 𝓘(ℝ,C) 𝓘(ℝ,D) ∞ (Subtype.val : N → G))

include hi hm in
theorem literalActualFreeRegularWindow
    (hf : ∀ x : M, μ x = 0 → ∀ g : G, ψ.action g x = x → g = 1) :
    let J : C →L[ℝ] D := mfderiv 𝓘(ℝ,C) 𝓘(ℝ,D) (Subtype.val : N → G) (1 : N)
    let μN : M → C →L[ℝ] ℝ := fun x ↦ (μ x).comp J
    let Free : Set M := {x | ∀ g : G, ψ.action g x = x → g = 1}
    IsOpen Free ∧
    ∃ U : Set M, U = {x : M | Surjective (mfderiv 𝓘(ℝ,E) 𝓘(ℝ,D →L[ℝ] ℝ) μ x)} ∩ Free ∧
      IsOpen U ∧ μ ⁻¹' {0} ⊆ U ∧
      (∀ g x, x ∈ U → ψ.action g x ∈ U) ∧
      (∀ x ∈ U, Surjective (mfderiv 𝓘(ℝ,E) 𝓘(ℝ,C →L[ℝ] ℝ) μN x)) ∧
      ∀ x ∈ U, ∀ n : N, ψ.action n.val x = x → n = 1 :=
  ⟨actualCompactFreeLocus_isOpen ψ,actual_first_free_regular_window ψ w μ hm N hi hf⟩

#print axioms literalActualFreeRegularWindow
end CannasRaw24FreeRegular
