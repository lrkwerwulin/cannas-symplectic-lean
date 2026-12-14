import CannasHarness.Chapter24ActualNormalResidualDualDescended

set_option autoImplicit false
set_option warningAsError true
open Manifold Function Set
open scoped ContDiff Manifold
open CannasHarness.Smooth
open CannasHarness.Smooth.Ch22OrbitStabilizer
open CannasHarness.Smooth.Ch24NativeMomentRestriction
open CannasHarness.Smooth.Ch24NativeNormalResidualDual
open CannasHarness.Chapter24ActualNormalOrbitStages

namespace CannasRaw24ResidualDual

variable {C D E F G M : Type}
  [NormedAddCommGroup C] [NormedSpace ℝ C]
  [NormedAddCommGroup D] [NormedSpace ℝ D]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  [Group G] [TopologicalSpace G] [ChartedSpace D G] [LieGroup 𝓘(ℝ,D) ∞ G]
  (N : Subgroup G) [N.Normal] [ChartedSpace C N]
  [ChartedSpace F (G ⧸ N)] [LieGroup 𝓘(ℝ,F) ∞ (G ⧸ N)]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]

omit [N.Normal] [TopologicalSpace M] [LieGroup 𝓘(ℝ,D) ∞ G] [LieGroup 𝓘(ℝ,F) ∞ (G ⧸ N)] in
theorem literalUniqueNativeDualFactor (e : NativeNormalExactDifferential N C D F)
    (μ : M → D →L[ℝ] ℝ) (p : M)
    (h0 : (μ p).comp (mfderiv 𝓘(ℝ,C) 𝓘(ℝ,D) (Subtype.val : N → G) (1 : N)) = 0) :
    ∃! ℓ : F →L[ℝ] ℝ,
      ℓ.comp (mfderiv 𝓘(ℝ,D) 𝓘(ℝ,F) (QuotientGroup.mk : G → G ⧸ N) (1 : G)) = μ p :=
  ambientResidualFunctional_unique N μ e.surjProjection e.kerProjection p h0

theorem literalFirstStageDescendedFactor (e : NativeNormalExactDifferential N C D F)
    (ψ : SmoothAction D G E M) (w : SymplecticForm E M) (μ : M → D →L[ℝ] ℝ)
    (hm : IsMomentMap ψ w μ) :
    letI : MulAction G M := asMulAction ψ
    let L := firstZeroLevel N e ψ w μ hm
    let Q := Quotient (MulAction.orbitRel N L)
    letI : MulAction (G ⧸ N) Q := residualAction N
    let f := descendedResidualFunctional N e ψ w μ hm
    (L : Set M) = {p : M | (μ p).comp
      (mfderiv 𝓘(ℝ,C) 𝓘(ℝ,D) (Subtype.val : N → G) (1 : N)) = 0} ∧
    Continuous f ∧
    (∀ (g : G ⧸ N) (q : Q) (v : F), f (g • q) v = f q (adjointAtOne (D := F) g⁻¹ v)) ∧
    ∀ p : L, f (Quotient.mk (MulAction.orbitRel N L) p) = 0 ↔ μ p.val = 0 :=
  ⟨rfl,descendedResidualFunctional_continuous N e ψ w μ hm,
    descendedResidualFunctional_equivariant N e ψ w μ hm,
    descendedResidualFunctional_zero_iff N e ψ w μ hm⟩

#print axioms literalUniqueNativeDualFactor
#print axioms literalFirstStageDescendedFactor
end CannasRaw24ResidualDual

