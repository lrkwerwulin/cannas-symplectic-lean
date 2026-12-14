import CannasHarness.Chapter24ActualFirstOrbitResidualContinuous


set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3500000
noncomputable section
open Set Function Topology Manifold TopologicalSpace ChartedSpace
open scoped ContDiff Manifold

namespace CannasHarness.Smooth.Ch24ActualFirstOrbitResidualContinuousRaw

open Ch24ActualFirstOrbitResidualAction Ch24ActualFirstOrbitResidualContinuous

open Ch24ActualFirstLevel Ch24ActualFirstLevelSubgroup Ch24ActualFirstLevelNormal
open Ch24ActualFirstLevelOrbitChart Ch24ActualOrbitPatchProjection Ch24NativeNormalResidualDual
open Ch22OrbitStabilizer Ch30ActualSliceLevelAtlas

variable {C D E H G M : Type}
  [NormedAddCommGroup C] [NormedSpace ℝ C] [FiniteDimensional ℝ C]
  [NormedAddCommGroup D] [NormedSpace ℝ D] [FiniteDimensional ℝ D]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup H] [NormedSpace ℝ H] [FiniteDimensional ℝ H]
  [Group G] [TopologicalSpace G] [CompactSpace G] [ChartedSpace D G] [LieGroup 𝓘(ℝ,D) ∞ G]
  [TopologicalSpace M] [T2Space M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
  (ψ : SmoothAction D G E M) (w : SymplecticForm E M)
  (μ : M → D →L[ℝ] ℝ) (hm : IsMomentMap ψ w μ)
  (N : Subgroup G) [N.Normal] [ChartedSpace C N] [LieGroup 𝓘(ℝ,C) ∞ N]
  [ChartedSpace H (G ⧸ N)] [LieGroup 𝓘(ℝ,H) ∞ (G ⧸ N)]
  (e : NativeNormalExactDifferential N C D H)

local notation "hi" => e.smoothInclusion
local notation "A" => actualFirstWindowLevelAtlas ψ w μ hm N hi
local notation "K" => ActualStandardLevelCoordinates E (C →L[ℝ] ℝ)
local notation "L" => NativeFirstWindowLevel (C := C) ψ w μ hm N
local notation "α" => actualFirstLevelFullSmoothAction ψ w μ hm N e
local notation "β" => actualFirstLevelSubgroupSmoothAction ψ w μ hm N hi
local notation "Q" => NativeFirstLevelOrbitQuotient ψ w μ hm N hi
local notation "q" => actualFirstLevelOrbitProjection ψ w μ hm N hi

/-- Independent statement on the exact level and exact quotient
constructor, checking both the true point action and joint continuity. -/
theorem literalFirstWindowContinuousResidualAction :
    letI := A
    let a : SmoothAction C N K L := β
    letI : MulAction N L := asMulAction a
    let Y := Quotient (MulAction.orbitRel N L)
    let q₀ : L → Y := Quotient.mk (MulAction.orbitRel N L)
    letI : MulAction (G ⧸ N) Y := actualFirstWindowResidualOrbitAction ψ w μ hm N e
    (∀ (g : G) (x : L), (QuotientGroup.mk g : G ⧸ N) • q₀ x = q₀ ((α).action g x)) ∧
      Continuous (fun z : (G ⧸ N) × Y ↦ z.1 • z.2) :=
  ⟨actual_firstWindowResidualOrbitAction_mk ψ w μ hm N e,
    actual_firstWindowResidualOrbitAction_continuous ψ w μ hm N e⟩

#print axioms literalFirstWindowContinuousResidualAction
end CannasHarness.Smooth.Ch24ActualFirstOrbitResidualContinuousRaw
