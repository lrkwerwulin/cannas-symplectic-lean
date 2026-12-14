import CannasHarness.Chapter24ActualFirstReducedTwoFormLocal

/-! Nondegeneracy of the same recovered first quotient tensor,
using the true vertical tangent and the true tangent lift. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3500000
noncomputable section
open Set Function Topology Manifold TopologicalSpace ChartedSpace
open scoped ContDiff Manifold

namespace CannasHarness.Smooth.Ch24ActualFirstReducedTwoFormNondegenerate

open Ch24ActualFirstOrbitVerticalKernel

open Ch24ActualFirstOrbitProjectionSmooth Ch24ActualFirstOrbitBasicComparisons
open Ch24ActualFirstReducedTwoForm Ch24ActualFirstOrbitLocalSection

open Ch24ActualFirstLevel Ch24ActualFirstLevelSubgroup Ch24ActualFirstLevelForm
open Ch24ActualSliceComplement Ch24ActualFreeActionSlice Ch24ActualFirstLevelOrbitChart
open Ch24ActualFirstOrbitSmoothAtlas Ch24ActualOrbitProjectionCoordinates Ch30ActualSliceLevelAtlas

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
local notation "F" => NativeFirstOrbitModel C E
local notation "IF" => 𝓘(ℝ,F)
local notation "c" => actualFirstOrbitCommonChart ψ w μ hm N hi hN
local notation "AP" => actualFirstOrbitAtlasPatch ψ w μ hm N hi hN
local notation "Euc" => actualFirstOrbitEuclideanEquiv ψ w μ hm N hi
local notation "AQ" => actualFirstOrbitChartedSpace ψ w μ hm N hi hN

local notation "Ω" => actualFirstLevelForm ψ w μ hm N hi
local notation "dp" => actualFirstOrbitDifferential ψ w μ hm N hi hN
local notation "r" => actualFirstOrbitRepresentative ψ w μ hm N hi
local notation "T" => actualFirstOrbitTangentLift ψ w μ hm N hi hN
local notation "ω₁" => actualFirstReducedTwoForm ψ w μ hm N hi hN

/-- The radical of the tensor on the original quotient is zero:
lift a quotient tangent and use the actual previously computed
vertical radical of the same original level form. -/
theorem actual_firstReducedTwoForm_nondegenerate (hψ : ψ.IsSymplectic w) :
    letI := AQ
    Form.IsNondegenerate ω₁ := by
  letI := A
  letI := AQ
  intro y U hU
  let p : L := r y
  let u : K := T p U
  have hp : π₀ p = y := actual_firstOrbitRepresentative_projection ψ w μ hm N hi y
  have hu : dp p u = U := actual_firstOrbitTangentLift_rightInverse ψ w μ hm N hi hN p U
  have hvanish (v : K) : Ω p ![u,v] = 0 := by
    have hv := actual_firstReducedTwoForm_value_onRepresentative ψ w μ hm N hi hN hψ
      y p hp U (dp p v) u v hu rfl
    exact hv.symm.trans (hU (dp p v))
  have hrad : {x : K | ∀ v : K, Ω p ![x,v] = 0} = (dp p).ker :=
    actual_firstOrbitProjection_actual_form_radical ψ w μ hm N hi hN p
  have h₀ : u ∈ {x : K | ∀ v : K, Ω p ![x,v] = 0} := hvanish
  have hk : u ∈ ((dp p).ker : Set K) := hrad ▸ h₀
  exact hu.symm.trans (show dp p u = 0 from hk)

#print axioms actual_firstReducedTwoForm_nondegenerate
end CannasHarness.Smooth.Ch24ActualFirstReducedTwoFormNondegenerate
