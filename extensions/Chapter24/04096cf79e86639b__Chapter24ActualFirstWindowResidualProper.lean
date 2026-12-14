import CannasHarness.Chapter24ActualFirstOrbitResidualContinuous
import CannasHarness.Chapter24ActualFirstOrbitHausdorff

/-! Properness of the same continuous residual action on the
same original first-window quotient. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3500000
noncomputable section
open Set Function Topology Manifold TopologicalSpace ChartedSpace
open scoped ContDiff Manifold

namespace CannasHarness.Smooth.Ch24ActualFirstWindowResidualProper

open Ch24ActualFirstOrbitResidualContinuous Ch24ActualFirstOrbitHausdorff Ch24ActualEmbeddedAction

open Ch24ActualFirstOrbitResidualAction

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

local notation "act" => actualFirstWindowResidualOrbitAction ψ w μ hm N e

variable (hN : IsClosed (N : Set G))
include hN

/-- The residual group's graph is actually proper, without
compactness of the first-window phase space. Its compact group is
the actual quotient of the actual compact group G. -/
theorem actual_firstWindowResidualOrbitAction_proper :
    letI : MulAction (G ⧸ N) Q := act
    IsProperMap (fun z : (G ⧸ N) × Q ↦ (z.1 • z.2,z.2)) := by
  letI : MulAction (G ⧸ N) Q := act
  letI : T2Space Q := actual_firstWindowOrbitQuotient_t2 ψ w μ hm N hi hN
  letI : CompactSpace (G ⧸ N) := inferInstance
  exact compact_parameter_actionGraph_proper (fun z : (G ⧸ N) × Q ↦ z.1 • z.2)
    (actual_firstWindowResidualOrbitAction_continuous ψ w μ hm N e)

#print axioms actual_firstWindowResidualOrbitAction_proper
end CannasHarness.Smooth.Ch24ActualFirstWindowResidualProper
