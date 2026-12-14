import CannasHarness.Chapter24ActualResidualZeroRegular

set_option autoImplicit false
set_option warningAsError true
open Set Function Topology Manifold
open scoped ContDiff Manifold
open CannasHarness.Smooth
open CannasHarness.Smooth.Ch22OrbitStabilizer
open CannasHarness.Smooth.Ch24NativeNormalMomentStages
open CannasHarness.Smooth.Ch24NativeNormalResidualDual
open CannasHarness.Smooth.Ch24ActualResidualZeroStages
open CannasHarness.Smooth.Ch24ActualNormalResidualHamiltonian
open CannasHarness.Smooth.Ch24ActualResidualRegular

namespace CannasRaw24ResidualRegular

variable {C D E F G M : Type}
  [NormedAddCommGroup C] [NormedSpace ℝ C]
  [NormedAddCommGroup D] [NormedSpace ℝ D]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  [Group G] [TopologicalSpace G] [ChartedSpace D G] [LieGroup 𝓘(ℝ,D) ∞ G]
  (N : Subgroup G) [N.Normal] [ChartedSpace C N]
  [ChartedSpace F (G ⧸ N)] [LieGroup 𝓘(ℝ,F) ∞ (G ⧸ N)]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
  (e : NativeNormalExactDifferential N C D F)
  (ψ : SmoothAction D G E M) (w : SymplecticForm E M)
  (μ : M → D →L[ℝ] ℝ) (hm : IsMomentMap ψ w μ)

variable {A B : Type}
  [NormedAddCommGroup A] [NormedSpace ℝ A]
  [NormedAddCommGroup B] [NormedSpace ℝ B] [FiniteDimensional ℝ B]
  [ChartedSpace A (firstLevelType N e ψ w μ hm)]
  [ChartedSpace B (firstQuotientType N e ψ w μ hm)]
  [IsManifold 𝓘(ℝ,B) ∞ (firstQuotientType N e ψ w μ hm)]
  (r : GivenActualFirstSmoothReduction N e ψ w μ hm A B)

include r in
theorem literalNormalResidualZero_regular
    (hf : ∀ x : M, μ x = 0 → ∀ g : G, ψ.action g x = x → g = 1) :
    letI : MulAction G M := asMulAction ψ
    let L := firstZeroLevel N e ψ w μ hm
    let ρ := descendedResidualFunctional N e ψ w μ hm
    ∀ y : Quotient (MulAction.orbitRel N L), ρ y = 0 →
      Surjective (mfderiv 𝓘(ℝ,B) 𝓘(ℝ,F →L[ℝ] ℝ) ρ y) :=
  actualResidualZero_regular_of_directZero_free N e ψ w μ hm r hf

#print axioms literalNormalResidualZero_regular
end CannasRaw24ResidualRegular
