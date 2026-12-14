import CannasHarness.Chapter24ActualNormalResidualFree

set_option autoImplicit false
set_option warningAsError true
open Set Topology Manifold
open scoped ContDiff Manifold
open CannasHarness.Smooth
open CannasHarness.Smooth.Ch22OrbitStabilizer
open CannasHarness.Smooth.Ch24NativeNormalMomentStages
open CannasHarness.Smooth.Ch24NativeNormalResidualDual
open CannasHarness.Smooth.Ch24ActualResidualZeroStages
open CannasHarness.Smooth.Ch24ActualNormalResidualFree

namespace CannasRaw24ResidualFree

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

theorem literalNormalResidualFree
    (h : ∀ x : M, μ x = 0 → ∀ g : G, ψ.action g x = x → g = 1) :
    letI : MulAction G M := asMulAction ψ
    let Z := nativeFinalLevel ψ w μ hm 0 (fun _ _ ↦ rfl)
    let R := residualZeroSubAction N e ψ w μ hm
    (Z : Set M) = μ ⁻¹' {0} ∧
    ((R : Set (Quotient (MulAction.orbitRel N (firstZeroLevel N e ψ w μ hm)))) =
      (descendedResidualFunctional N e ψ w μ hm) ⁻¹' {0}) ∧
    (∀ (y : R) (a : G ⧸ N), a • y = y → a = 1) ∧
    (∀ (z : Z) (a : G ⧸ N),
      let f := directZeroFirstQuotientHomeomorph N e ψ w μ hm
      let y := f (Quotient.mk (MulAction.orbitRel N Z) z)
      a • y = y ↔
        ∃ g : G, (QuotientGroup.mk g : G ⧸ N) = a ∧ ψ.action g z.val = z.val) := by
  letI : MulAction G M := asMulAction ψ
  exact ⟨rfl,rfl,residualZero_free_of_directZero_free N e ψ w μ hm h,
    residualStabilizer_iff_lift N e ψ w μ hm⟩

#print axioms literalNormalResidualFree
end CannasRaw24ResidualFree
