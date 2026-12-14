import CannasHarness.Chapter24ActualNormalGroupQuotientSection


set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3500000
noncomputable section
open Set Function Filter Topology Manifold TopologicalSpace ChartedSpace
open scoped ContDiff Manifold

namespace CannasHarness.Smooth.Ch24ActualNormalGroupQuotientSectionRaw

open Ch24ActualNormalGroupQuotientSection

open Ch24NativeNormalResidualDual Ch24ActualNativeSliceParameter

variable {C D H G : Type}
  [NormedAddCommGroup C] [NormedSpace ℝ C]
  [NormedAddCommGroup D] [NormedSpace ℝ D]
  [NormedAddCommGroup H] [NormedSpace ℝ H] [FiniteDimensional ℝ H]
  [Group G] [TopologicalSpace G] [ChartedSpace D G] [LieGroup 𝓘(ℝ,D) ∞ G]
  (N : Subgroup G) [N.Normal] [ChartedSpace C N]
  [ChartedSpace H (G ⧸ N)] [LieGroup 𝓘(ℝ,H) ∞ (G ⧸ N)]
  (e : NativeNormalExactDifferential N C D H)

local notation "ID" => 𝓘(ℝ,D)
local notation "IH" => 𝓘(ℝ,H)
local notation "p" => (QuotientGroup.mk' N : G →* (G ⧸ N))
local notation "T" => quotientIdentitySection N e.surjProjection
include e

/-- The original group projection on the literal quotient, with
the original given charts and a genuine eventual right inverse. -/
theorem literalNormalGroupQuotientLocalSections :
    (∀ g : G, ∃ s : (G ⧸ N) → G, s (QuotientGroup.mk g) = g ∧
      ContMDiffAt 𝓘(ℝ,H) 𝓘(ℝ,D) ∞ s (QuotientGroup.mk g) ∧
      (QuotientGroup.mk : G → G ⧸ N) ∘ s =ᶠ[𝓝 (QuotientGroup.mk g : G ⧸ N)] id) ∧
    (∀ y : G ⧸ N, ∃ s : (G ⧸ N) → G, ContMDiffAt 𝓘(ℝ,H) 𝓘(ℝ,D) ∞ s y ∧
      (QuotientGroup.mk : G → G ⧸ N) ∘ s =ᶠ[𝓝 y] id) :=
  ⟨actual_normalGroupQuotient_localSectionThrough N e,actual_normalGroupQuotient_localSection N e⟩

#print axioms literalNormalGroupQuotientLocalSections
end CannasHarness.Smooth.Ch24ActualNormalGroupQuotientSectionRaw
