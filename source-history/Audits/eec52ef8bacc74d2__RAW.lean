import CannasHarness.Chapter24ActualMomentRestriction

set_option autoImplicit false
set_option warningAsError true
open Manifold
open scoped ContDiff Manifold
open CannasHarness.Smooth
open CannasHarness.Smooth.Ch24NativeMomentRestriction

namespace CannasRaw24MomentRestriction

variable {C D E G M : Type}
  [NormedAddCommGroup C] [NormedSpace ℝ C]
  [NormedAddCommGroup D] [NormedSpace ℝ D]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [Group G] [TopologicalSpace G] [ChartedSpace D G] [LieGroup 𝓘(ℝ,D) ∞ G]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
  (N : Subgroup G) [ChartedSpace C N] [LieGroup 𝓘(ℝ,C) ∞ N]

local notation "K" => 𝓘(ℝ,C)
local notation "J" => 𝓘(ℝ,D)
local notation "Iₘ" => 𝓘(ℝ,E)

theorem literalSubgroupMomentMap (hN : ContMDiff K J ∞ (Subtype.val : N → G))
    (ψ : SmoothAction D G E M) (w : SymplecticForm E M)
    (μ : M → D →L[ℝ] ℝ) (hm : IsMomentMap ψ w μ) :
    IsMomentMap (restrictedSmoothAction (C := C) N.subtype hN ψ) w
      (fun p ↦ (μ p).comp (mfderiv K J (Subtype.val : N → G) (1 : N))) :=
  actualSubgroupRestrictedMoment_isMomentMap ψ μ N hN w hm

omit [LieGroup 𝓘(ℝ,D) ∞ G] [LieGroup 𝓘(ℝ,C) ∞ N]
  [FiniteDimensional ℝ E] [IsManifold 𝓘(ℝ,E) ∞ M] in
theorem literalSubgroupFundamental (hN : ContMDiff K J ∞ (Subtype.val : N → G))
    (ψ : SmoothAction D G E M) (p : M) (X : C) :
    mfderiv K Iₘ (fun h : N ↦ ψ.action h.val p) (1 : N) X =
      mfderiv J Iₘ (fun g : G ↦ ψ.action g p) (1 : G)
        (mfderiv K J (Subtype.val : N → G) (1 : N) X) :=
  actualSubgroupFundamental ψ N hN X p

#print axioms literalSubgroupMomentMap
#print axioms literalSubgroupFundamental
end CannasRaw24MomentRestriction

