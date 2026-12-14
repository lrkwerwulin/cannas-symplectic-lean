import CannasHarness.Chapter24ActualFirstOrbitInverseChartLift

/-! The exact inverse-chart coefficients are the pullback along
the true coordinate-local lift on its original open neighborhood. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3500000
noncomputable section
open Set Function Topology Manifold TopologicalSpace ChartedSpace
open scoped ContDiff Manifold

namespace CannasHarness.Smooth.Ch24ActualFirstReducedTwoFormInChart

open Ch24ActualFirstOrbitInverseChartLift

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

/-- On the original open chart neighborhood, the coefficient
family is literally the native pullback of Ω along the lift.
The chain rule is proved only on that open neighborhood. -/
theorem actual_firstReducedTwoForm_inChart_eq_pullbackLocal (hψ : ψ.IsSymplectic w)
    (q : Q) (U : Opens F) (f : F → L) :
    letI := A
    letI := AQ
    ContMDiffOn IF IK ∞ f (U : Set F) →
    EqOn (π₀ ∘ f) (chartAt F q).symm (U : Set F) →
      EqOn (Form.inChart ω₁ q) (Form.pullback (E := F) f Ω) (U : Set F) := by
  letI := A
  letI := AQ
  intro hU he z hz
  let e := chartAt F q
  let φ := (e.symm : F → Q)
  have hloc : π₀ ∘ f =ᶠ[𝓝 z] φ := Filter.eventuallyEq_of_mem (U.isOpen.mem_nhds hz) he
  have hπ := actual_firstOrbitProjection_smooth ψ w μ hm N hi hN
  have hf := (hU z hz).contMDiffAt (U.isOpen.mem_nhds hz)
  have hd := mfderiv_comp (I := IF) (I' := IK) (I'' := IF) z
    (hπ.mdifferentiableAt (by simp)) (hf.mdifferentiableAt (by simp))
  rw [hloc.mfderiv_eq] at hd
  let dφ : F →L[ℝ] F := mfderiv IF IF φ z
  let df : F →L[ℝ] K := mfderiv IF IK f z
  have hd₀ : dφ = (dp (f z)).comp df := hd
  have hpull := actual_firstReducedTwoForm_pullback ψ w μ hm N hi hN hψ
  apply ContinuousAlternatingMap.ext
  intro vs
  have h := congrArg (fun η : Form K L 2 ↦ η (f z) (fun i ↦ df (vs i))) hpull
  change ω₁ (π₀ (f z)) (fun i ↦ dp (f z) (df (vs i))) = Ω (f z) (fun i ↦ df (vs i)) at h
  have hv : (fun i ↦ dp (f z) (df (vs i))) = fun i ↦ dφ (vs i) :=
    funext (fun i ↦ (DFunLike.congr_fun hd₀ (vs i)).symm)
  have he₀ : π₀ (f z) = φ z := he hz
  rw [hv,he₀] at h
  exact h

#print axioms actual_firstReducedTwoForm_inChart_eq_pullbackLocal
end CannasHarness.Smooth.Ch24ActualFirstReducedTwoFormInChart
