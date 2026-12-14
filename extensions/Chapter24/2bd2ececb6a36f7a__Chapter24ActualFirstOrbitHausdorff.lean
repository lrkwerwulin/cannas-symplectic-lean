import CannasHarness.Chapter24ActualFirstLevelOrbitChart

/-! The original restricted quotient topology is Hausdorff:
the true proper action graph is the closed preimage of the diagonal. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3500000
noncomputable section
open Set Function Topology Manifold TopologicalSpace ChartedSpace
open scoped ContDiff Manifold

namespace CannasHarness.Smooth.Ch24ActualFirstOrbitHausdorff

open Ch24ActualOrbitPatchProjection


open Ch24ActualFirstLevel Ch24ActualFirstLevelSubgroup Ch24ActualFirstLevelForm
open Ch24ActualSliceComplement Ch24ActualFreeActionSlice Ch24ActualFirstLevelOrbitChart
open Ch30ActualSliceLevelAtlas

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
  (hN : IsClosed (N : Set G))

local notation "A" => actualFirstWindowLevelAtlas ψ w μ hm N hi
local notation "K" => ActualStandardLevelCoordinates E (C →L[ℝ] ℝ)
local notation "IK" => 𝓘(ℝ,K)
local notation "L" => NativeFirstWindowLevel (C := C) ψ w μ hm N
local notation "aN" => actualFirstLevelSubgroupSmoothAction ψ w μ hm N hi
local notation "S" => actualFirstLevelGeneratorMap ψ w μ hm N hi
local notation "Q" => NativeFirstLevelOrbitQuotient ψ w μ hm N hi
local notation "π₀" => actualFirstLevelOrbitProjection ψ w μ hm N hi
include hN
/-- The unchanged quotient is Hausdorff, using the actual closed
subgroup action graph and the literal original open projection. -/
theorem actual_firstWindowOrbitQuotient_t2 : T2Space Q := by
  letI := A
  have hp := actual_firstLevel_orbitProjection_openQuotient ψ w μ hm N hi
  let q₂ : L × L → Q × Q := Prod.map π₀ π₀
  have hq₂ : IsOpenQuotientMap q₂ := hp.prodMap hp
  let r : N × L → L × L := fun z ↦ ((aN).action z.1 z.2,z.2)
  have hr : IsProperMap r := actual_firstLevel_subgroup_proper ψ w μ hm N hi hN
  have hrs : IsClosed (range r) := hr.isClosedMap.isClosed_range
  have he : q₂ ⁻¹' diagonal Q = range r := by
    ext z
    rcases z with ⟨x,y⟩
    change (π₀ x,π₀ y) ∈ diagonal Q ↔ (x,y) ∈ range r
    constructor
    · intro h
      have h₀ : π₀ x = π₀ y := h
      obtain ⟨n,hn⟩ := (nativeActionOrbitProjection_eq_iff aN x y).mp h₀
      exact ⟨(n,y),Prod.ext hn rfl⟩
    · rintro ⟨⟨n,z⟩,h⟩
      have hy : z = y := congrArg Prod.snd h
      have hx : (aN).action n z = x := congrArg Prod.fst h
      exact (nativeActionOrbitProjection_eq_iff aN x y).mpr
        ⟨n,(congrArg ((aN).action n) hy.symm).trans hx⟩
  rw [t2_iff_isClosed_diagonal,← hq₂.isQuotientMap.isClosed_preimage,he]
  exact hrs

#print axioms actual_firstWindowOrbitQuotient_t2
end CannasHarness.Smooth.Ch24ActualFirstOrbitHausdorff
