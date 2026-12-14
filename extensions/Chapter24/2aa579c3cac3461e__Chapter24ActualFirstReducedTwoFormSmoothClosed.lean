import CannasHarness.Chapter24ActualFirstReducedTwoFormInChart
import CannasHarness.Chapter24ActualFirstLevelFormClosed

/-! The already recovered original quotient two-form is smooth
and closed in every existing canonical inverse chart. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3500000
noncomputable section
open Set Function Topology Manifold TopologicalSpace ChartedSpace
open scoped ContDiff Manifold

namespace CannasHarness.Smooth.Ch24ActualFirstReducedTwoFormSmoothClosed

open Ch24ActualFirstOrbitInverseChartLift Ch24ActualFirstReducedTwoFormInChart
open Ch16LocalExteriorCalculus Ch27ActualPullback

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
local notation "ω₁" => actualFirstReducedTwoForm ψ w μ hm N hi hN

/-- The actual descended tensor is smooth and closed in the actual
quotient atlas. Inverse-chart local pullbacks along the same true
sections invoke the established smoothness and exterior naturality. -/
theorem actual_firstReducedTwoForm_smooth_closed (hψ : ψ.IsSymplectic w) :
    letI := AQ
    Form.IsSmooth ω₁ ∧ Form.IsClosed ω₁ := by
  letI := A
  letI := AQ
  letI : IsManifold IK ∞ L := (actual_firstWindowLevel_geometry ψ w μ hm N hi).1
  letI : IsManifold IF ∞ Q := actualFirstOrbitIsManifold ψ w μ hm N hi hN
  have hΩ := actual_firstLevel_form_smooth_closed ψ w μ hm N hi
  have hzero (p : L) : Form.exteriorDerivative Ω p = 0 := by
    let e := chartAt K p
    let d : K →L[ℝ] K := mfderiv IK IK (e : L → K) p
    have hz : extDerivWithin (Form.inChart Ω p) e.target (e p) = 0 :=
      hΩ.2 p _ (e.map_source (mem_chart_source K p))
    change (extDerivWithin (Form.inChart Ω p) e.target (e p)).compContinuousLinearMap d = 0
    rw [hz]
    apply ContinuousAlternatingMap.ext
    intro vs
    rfl
  constructor
  · intro q z hz
    obtain ⟨U,f,hzU,_,hf,hproj⟩ := actual_firstOrbit_inverseChart_nativeLift ψ w μ hm N hi hN q z hz
    have hd := actual_firstReducedTwoForm_inChart_eq_pullbackLocal ψ w μ hm N hi hN hψ q U f hf hproj
    have he : Form.inChart ω₁ q =ᶠ[𝓝 z] Form.pullback (E := F) f Ω :=
      Filter.eventuallyEq_of_mem (U.isOpen.mem_nhds hzU) hd
    have hAt := actual_local_pullback_contDiffAt Ω hΩ.1 f U.isOpen hf z hzU
    exact (hAt.congr_of_eventuallyEq he).contDiffWithinAt
  · intro q z hz
    obtain ⟨U,f,hzU,_,hf,hproj⟩ := actual_firstOrbit_inverseChart_nativeLift ψ w μ hm N hi hN q z hz
    have hd := actual_firstReducedTwoForm_inChart_eq_pullbackLocal ψ w μ hm N hi hN hψ q U f hf hproj
    have he : Form.inChart ω₁ q =ᶠ[𝓝 z] Form.pullback (E := F) f Ω :=
      Filter.eventuallyEq_of_mem (U.isOpen.mem_nhds hzU) hd
    have hn := exteriorDerivative_pullback_onOpen f U.isOpen hf Ω hΩ.1 z hzU
    rw [exteriorDerivative_model,hzero] at hn
    change extDerivWithin (Form.inChart ω₁ q) (chartAt F q).target z = 0
    have hzOpen := (chartAt F q).open_target.mem_nhds hz
    unfold extDerivWithin
    rw [fderivWithin_of_mem_nhds hzOpen]
    change extDeriv (Form.inChart ω₁ q) z = 0
    rw [he.extDeriv_eq,hn]
    apply ContinuousAlternatingMap.ext
    intro vs
    rfl

#print axioms actual_firstReducedTwoForm_smooth_closed
end CannasHarness.Smooth.Ch24ActualFirstReducedTwoFormSmoothClosed
