import CannasHarness.Chapter24ActualSaturatedSlice

/-! Cannas §24.3 b010: a genuine saturated open slice neighborhood
on the unchanged actual first zero level. No quotient atlas. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Function Topology Manifold TopologicalSpace
open scoped ContDiff Manifold

namespace CannasHarness.Smooth.Ch24ActualFirstLevelSaturation

open Ch24ActualFirstLevel Ch24ActualFirstLevelSubgroup Ch24ActualFirstLevelForm
open Ch24ActualSliceComplement Ch24ActualNativeSliceParameter Ch24ActualFreeActionSlice
open Ch24ActualSaturatedSlice Ch30ActualSliceLevelAtlas

variable {C D E G M : Type}
  [NormedAddCommGroup C] [NormedSpace ℝ C] [FiniteDimensional ℝ C]
  [NormedAddCommGroup D] [NormedSpace ℝ D] [FiniteDimensional ℝ D]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [Group G] [TopologicalSpace G] [CompactSpace G] [ChartedSpace D G] [LieGroup 𝓘(ℝ,D) ∞ G]
  [TopologicalSpace M] [T2Space M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
  (ψ : SmoothAction D G E M) (w : SymplecticForm E M)
  (μ : M → D →L[ℝ] ℝ) (hm : IsMomentMap ψ w μ)
  (N : Subgroup G) [ChartedSpace C N] [LieGroup 𝓘(ℝ,C) ∞ N]
  (hi : ContMDiff 𝓘(ℝ,C) 𝓘(ℝ,D) ∞ (N.subtype : N → G))

local notation "A" => actualFirstWindowLevelAtlas ψ w μ hm N hi
local notation "K" => ActualStandardLevelCoordinates E (C →L[ℝ] ℝ)
local notation "IK" => 𝓘(ℝ,K)
local notation "L" => NativeFirstWindowLevel (C := C) ψ w μ hm N
local notation "aN" => actualFirstLevelSubgroupSmoothAction ψ w μ hm N hi
local notation "S" => actualFirstLevelGeneratorMap ψ w μ hm N hi

/-- The subgroup is the actual closed subgroup of the original compact
group, and the parametrization is the same literal first-level IFT
map. No compactness of the level is required. -/
theorem actual_firstLevel_saturatedSlice_open_injective (hN : IsClosed (N : Set G)) (p : L) :
    letI := A
    let V := actualSliceComplement (S p)
    let T := (actualSliceComplement (S p)).subtypeL
    let σ := nativeSliceParameter p T
    let Φ := nativeActionSliceMap aN p T
    ∃ (P : Set N) (B : Set V), IsOpen P ∧ (1 : N) ∈ P ∧
      IsOpen B ∧ (0 : V) ∈ B ∧ B ⊆ (nativeSliceDomain p T : Set V) ∧
      (∀ n (v z : V), v ∈ B → z ∈ B → (aN).action n (σ v) = σ z → n ∈ P) ∧
      IsOpen (Φ '' (P ×ˢ B)) ∧ InjOn Φ (univ ×ˢ B) ∧
      IsOpen (Φ '' (univ ×ˢ B)) ∧ p ∈ Φ '' (univ ×ˢ B) ∧
      (∀ n : N, (aN).action n '' (Φ '' (univ ×ˢ B)) = Φ '' (univ ×ˢ B)) := by
  letI := A
  letI : IsManifold IK ∞ L := (actual_firstWindowLevel_geometry ψ w μ hm N hi).1
  letI : CompactSpace N := isCompact_iff_compactSpace.mp hN.isCompact
  exact native_actionSlice_saturated_open_injective aN p
    (actual_firstLevel_generator_injective ψ w μ hm N hi p)
    (fun n ↦ actual_firstLevel_subgroup_action_free ψ w μ hm N hi n p)

#print axioms actual_firstLevel_saturatedSlice_open_injective
end CannasHarness.Smooth.Ch24ActualFirstLevelSaturation

