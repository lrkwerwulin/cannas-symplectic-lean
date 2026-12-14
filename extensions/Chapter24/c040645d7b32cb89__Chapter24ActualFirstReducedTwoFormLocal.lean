import CannasHarness.Chapter24ActualFirstReducedTwoForm
import CannasHarness.Chapter24ActualFirstOrbitLocalSection

/-! On the actual quotient chart sources, the recovered two-tensor
is exactly the pullback by each of the true smooth sections. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3500000
noncomputable section
open Set Function Topology Manifold TopologicalSpace ChartedSpace
open scoped ContDiff Manifold

namespace CannasHarness.Smooth.Ch24ActualFirstReducedTwoFormLocal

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
local notation "ω₁" => actualFirstReducedTwoForm ψ w μ hm N hi hN
local notation "O" => actualFirstOrbitSectionDomain ψ w μ hm N hi hN
local notation "σ" => actualFirstOrbitChartSection ψ w μ hm N hi hN

/-- The equality on each genuine full chart source uses the exact
section already constructed from the same saturated product. -/
theorem actual_firstReducedTwoForm_pullback_chartSection (hψ : ψ.IsSymplectic w)
    (p : L) (g : N) :
    letI := A
    letI := AQ
    Form.pullback (E := F) (σ p g) Ω = Form.pullback (E := F) (Subtype.val : O p → Q) ω₁ := by
  letI := A
  letI := AQ
  let τ : O p → L := σ p g
  let i : O p → Q := Subtype.val
  have hs : ContMDiff IF IK ∞ τ := actual_firstOrbitChartSection_smooth ψ w μ hm N hi hN p g
  have hπ := actual_firstOrbitProjection_smooth ψ w μ hm N hi hN
  have hR := actual_firstOrbitChartSection_rightInverse ψ w μ hm N hi hN p g
  have hcomp : π₀ ∘ τ = i := funext hR
  have hpull := actual_firstReducedTwoForm_pullback ψ w μ hm N hi hN hψ
  funext y
  apply ContinuousAlternatingMap.ext
  intro vs
  let ds : F →L[ℝ] K := mfderiv IF IK τ y
  let di : F →L[ℝ] F := mfderiv IF IF i y
  have hh := mfderiv_comp (I := IF) (I' := IK) (I'' := IF) y
    (hπ.mdifferentiableAt (by simp)) (hs.mdifferentiableAt (by simp))
  rw [hcomp] at hh
  have hD : di = (dp (τ y)).comp ds := hh
  have hvs : (fun k ↦ dp (τ y) (ds (vs k))) = fun k ↦ di (vs k) :=
    funext (fun k ↦ (DFunLike.congr_fun hD (vs k)).symm)
  have hv := congrArg (fun η : Form K L 2 ↦ η (τ y) (fun k ↦ ds (vs k))) hpull
  change ω₁ (π₀ (τ y)) (fun k ↦ dp (τ y) (ds (vs k))) = Ω (τ y) (fun k ↦ ds (vs k)) at hv
  rw [hvs,hR y] at hv
  exact hv.symm

#print axioms actual_firstReducedTwoForm_pullback_chartSection
end CannasHarness.Smooth.Ch24ActualFirstReducedTwoFormLocal
