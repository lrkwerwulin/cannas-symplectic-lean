import CannasHarness.Chapter24ActualResidualZeroRegular
import CannasHarness.Chapter30ActualSliceLevelNativeTangentKernel

/-! The actual original moment zero level, not a window restriction
or replacement. Original freeness implies regularity and hence the
native level atlas and its genuine tangent inclusion. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3500000
noncomputable section
open Set Function Topology Manifold ChartedSpace
open scoped ContDiff Manifold

namespace CannasHarness.Smooth.Ch24ActualDirectZeroLevel
open Ch24ActualResidualRegular Ch30ActualSliceLevelAtlas

/-- The unmodified original zero fiber. -/
abbrev NativeDirectZeroLevel {D M : Type} [NormedAddCommGroup D] [NormedSpace ℝ D]
    (μ : M → D →L[ℝ] ℝ) : Type :=
  {x : M // μ x = 0}

abbrev NativeDirectZeroLevelModel (D E : Type)
    [NormedAddCommGroup D] [NormedSpace ℝ D]
    [NormedAddCommGroup E] [NormedSpace ℝ E] :=
  ActualStandardLevelCoordinates E (D →L[ℝ] ℝ)

variable {D E G M : Type}
  [NormedAddCommGroup D] [NormedSpace ℝ D] [FiniteDimensional ℝ D]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [Group G] [TopologicalSpace G] [ChartedSpace D G] [LieGroup 𝓘(ℝ,D) ∞ G]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
  (ψ : SmoothAction D G E M) (w : SymplecticForm E M)
  (μ : M → D →L[ℝ] ℝ) (hm : IsMomentMap ψ w μ)
  (hFree : ∀ x : M, μ x = 0 → ∀ g : G, ψ.action g x = x → g = 1)

local notation "P" => NativeDirectZeroLevel μ
local notation "R" => (D →L[ℝ] ℝ)
local notation "K" => NativeDirectZeroLevelModel D E
local notation "IE" => 𝓘(ℝ,E)
local notation "IR" => 𝓘(ℝ,R)
local notation "IK" => 𝓘(ℝ,K)
local notation "j" => (Subtype.val : P → M)

include hm hFree in
/-- This is the original G-freeness hypothesis at the literal
zero points, not freeness of an intermediate group or window. -/
theorem actual_directZeroLevel_rank (p : P) :
    Surjective (mfderiv IE IR μ p.val) :=
  actualMomentDerivative_surjective_of_free ψ w μ hm p.val (hFree p.val p.property)

local notation "hR" => actual_directZeroLevel_rank ψ w μ hm hFree
local notation "hDim" => actual_native_fixed_level_standard_finrank μ (0 : R) hR

/-- The inherited literal level gets the canonical native split
atlas, without any auxiliary window, compactness, or nonemptiness. -/
@[reducible]
def actualDirectZeroLevelAtlas : ChartedSpace K P :=
  actualNativeFixedLevelChartedSpace μ hm.smooth (0 : R) hR hDim

local notation "A" => actualDirectZeroLevelAtlas ψ w μ hm hFree

theorem actual_directZeroLevel_isManifold :
    letI := A
    IsManifold IK ∞ P :=
  actual_native_fixed_level_isManifold μ hm.smooth (0 : R) hR hDim

theorem actual_directZeroLevel_local_split (p : P) :
    letI := A
    ∃ a : PartialDiffeomorph IE 𝓘(ℝ,R × K) M (R × K) ∞,
      p.val ∈ a.source ∧ (∀ x ∈ a.source, (a x).1 = μ x) ∧
      (chartAt K p).source = j ⁻¹' a.source ∧
      (chartAt K p).target = (fun v ↦ (0,v)) ⁻¹' a.target ∧
      (∀ p' ∈ (chartAt K p).source, chartAt K p p' = (a p'.val).2) ∧
      ∀ v ∈ (chartAt K p).target, j ((chartAt K p).symm v) = a.symm (0,v) := by
  letI := A
  let a := actualNativeFixedLevelAmbientSplit μ hm.smooth (0 : R) hR hDim p
  have ha := actual_native_fixed_level_ambient_split_spec μ hm.smooth (0 : R) hR hDim p
  exact ⟨a,ha.1,ha.2,rfl,rfl,fun _ _ ↦ rfl,
    actual_fixed_level_chart_inverse_coe μ (0 : R) a.toOpenPartialHomeomorph ha.2 p⟩

theorem actual_directZeroLevel_inclusion_geometry :
    letI := A
    IsEmbedding j ∧ ContMDiff IK IE ∞ j ∧ range j = μ ⁻¹' {0} ∧
      ∀ p : P, let J : K →L[ℝ] E := mfderiv IK IE j p
        Injective J ∧ J.toLinearMap.range =
          (mfderiv IE IR μ p.val : E →L[ℝ] R).toLinearMap.ker := by
  letI := A
  refine ⟨IsEmbedding.subtypeVal,actual_native_fixed_level_inclusion_smooth μ hm.smooth (0 : R) hR hDim,
    ?_,actual_native_fixed_level_inclusion_jet_range μ hm.smooth (0 : R) hR hDim⟩
  ext x
  constructor
  · rintro ⟨p,rfl⟩
    exact p.property
  · intro hx
    exact ⟨⟨x,hx⟩,rfl⟩

/-- This identification of tangents is implemented literally by
the derivative of the original value inclusion into M. -/
def actualDirectZeroLevelTangentKernelEquiv (p : P) :
    K ≃L[ℝ] (mfderiv IE IR μ p.val : E →L[ℝ] R).toLinearMap.ker :=
  actualNativeFixedLevelInclusionJetKernelEquiv μ hm.smooth (0 : R) hR hDim p

theorem actual_directZeroLevel_tangentKernelEquiv_apply (p : P) (v : K) :
    letI := A
    (actualDirectZeroLevelTangentKernelEquiv ψ w μ hm hFree p v).val =
      (mfderiv IK IE j p : K →L[ℝ] E) v := rfl

#print axioms actual_directZeroLevel_rank
#print axioms actualDirectZeroLevelAtlas
#print axioms actual_directZeroLevel_isManifold
#print axioms actual_directZeroLevel_local_split
#print axioms actual_directZeroLevel_inclusion_geometry
#print axioms actualDirectZeroLevelTangentKernelEquiv
#print axioms actual_directZeroLevel_tangentKernelEquiv_apply
end CannasHarness.Smooth.Ch24ActualDirectZeroLevel

