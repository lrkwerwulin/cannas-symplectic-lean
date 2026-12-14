import CannasHarness.Chapter24ActualFirstWindowResidualFreeRegular
import CannasHarness.Chapter30ActualSliceLevelNativeTangentKernel

/-! The real second zero level of the actual residual moment on the
fixed first quotient. Its original subtype topology is preserved.
The full split atlas, genuine inclusion and its native tangent kernel
are obtained without imparting any second orbit quotient structure. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3500000
noncomputable section
open Set Function Topology Manifold ChartedSpace
open scoped ContDiff Manifold

namespace CannasHarness.Smooth.Ch24ActualSecondWindowLevel
open Ch24ActualFirstLevelOrbitChart Ch24ActualFirstOrbitSmoothAtlas Ch24NativeNormalResidualDual
open Ch24ActualFirstWindowResidualMomentFactor Ch24ActualFirstWindowResidualMomentSmooth
open Ch24ActualFirstWindowResidualFreeRegular Ch30ActualSliceLevelAtlas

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

local notation "Q" => NativeFirstLevelOrbitQuotient ψ w μ hm N e.smoothInclusion
local notation "ν" => actualFirstWindowResidualMoment ψ w μ hm N e
local notation "F" => NativeFirstOrbitModel C E
local notation "R" => (H →L[ℝ] ℝ)
local notation "IF" => 𝓘(ℝ,F)
local notation "IR" => 𝓘(ℝ,R)

/-- Literally the level subtype of the actual first-window moment. -/
abbrev NativeSecondWindowLevel : Type := {y : Q // ν y = 0}

abbrev NativeSecondWindowLevelModel (C E H : Type)
    [NormedAddCommGroup C] [NormedSpace ℝ C] [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup H] [NormedSpace ℝ H] :=
  ActualStandardLevelCoordinates (NativeFirstOrbitModel C E) (H →L[ℝ] ℝ)

local notation "P" => NativeSecondWindowLevel ψ w μ hm N e
local notation "K₂" => NativeSecondWindowLevelModel C E H
local notation "IK₂" => 𝓘(ℝ,K₂)
local notation "i" => (Subtype.val : P → Q)

variable (hN : IsClosed (N : Set G)) (hψ : ψ.IsSymplectic w)

local notation "AQ" => actualFirstOrbitChartedSpace ψ w μ hm N e.smoothInclusion hN
local notation "AM" => actualFirstOrbitIsManifold ψ w μ hm N e.smoothInclusion hN
local notation "hS" => actual_firstWindowResidualMoment_smooth ψ w μ hm N e hN

include hψ in
theorem actual_secondWindowLevel_rank (p : P) :
    letI := AQ
    Surjective (mfderiv IF IR ν p.val) :=
  actual_firstWindowResidualMoment_mfderiv_surjective ψ w μ hm N e hN hψ p.val

local notation "hR" => actual_secondWindowLevel_rank ψ w μ hm N e hN hψ
local notation "hDim" => actual_native_fixed_level_standard_finrank ν (0 : R) hR

/-- Canonical slice atlas using the native derivative of ν on AQ,
not a separately supplied regular-level model. -/
@[reducible]
def actualSecondWindowLevelAtlas : ChartedSpace K₂ P := by
  letI := AQ
  letI : IsManifold IF ∞ Q := AM
  exact actualNativeFixedLevelChartedSpace ν hS (0 : R) hR hDim

local notation "A₂" => actualSecondWindowLevelAtlas ψ w μ hm N e hN hψ

theorem actual_secondWindowLevel_isManifold :
    letI := A₂
    IsManifold IK₂ ∞ P := by
  letI := AQ
  letI : IsManifold IF ∞ Q := AM
  exact actual_native_fixed_level_isManifold ν hS (0 : R) hR hDim

/-- The ambient chart uses ν itself in its first coordinate; the
inherited level chart and inverse are on the actual zero axis. -/
theorem actual_secondWindowLevel_local_split (p : P) :
    letI := AQ
    letI := A₂
    ∃ a : PartialDiffeomorph IF 𝓘(ℝ,R × K₂) Q (R × K₂) ∞,
      p.val ∈ a.source ∧ (∀ y ∈ a.source, (a y).1 = ν y) ∧
      (chartAt K₂ p).source = i ⁻¹' a.source ∧
      (chartAt K₂ p).target = (fun v ↦ (0,v)) ⁻¹' a.target ∧
      (∀ p' ∈ (chartAt K₂ p).source, chartAt K₂ p p' = (a p'.val).2) ∧
      ∀ v ∈ (chartAt K₂ p).target, i ((chartAt K₂ p).symm v) = a.symm (0,v) := by
  letI := AQ
  letI : IsManifold IF ∞ Q := AM
  letI := A₂
  let a := actualNativeFixedLevelAmbientSplit ν hS (0 : R) hR hDim p
  have ha := actual_native_fixed_level_ambient_split_spec ν hS (0 : R) hR hDim p
  exact ⟨a,ha.1,ha.2,rfl,rfl,fun _ _ ↦ rfl,
    actual_fixed_level_chart_inverse_coe ν (0 : R) a.toOpenPartialHomeomorph ha.2 p⟩

/-- Genuine inherited inclusion, specializing the native kernel
theorem on the same fixed first atlas. -/
theorem actual_secondWindowLevel_inclusion_geometry :
    letI := AQ
    letI := A₂
    IsEmbedding i ∧ ContMDiff IK₂ IF ∞ i ∧ range i = ν ⁻¹' {0} ∧
      ∀ p : P, let J : K₂ →L[ℝ] F := mfderiv IK₂ IF i p
        Injective J ∧ J.toLinearMap.range =
          (mfderiv IF IR ν p.val : F →L[ℝ] R).toLinearMap.ker := by
  letI := AQ
  letI : IsManifold IF ∞ Q := AM
  letI := A₂
  refine ⟨IsEmbedding.subtypeVal,actual_native_fixed_level_inclusion_smooth ν hS (0 : R) hR hDim,
    ?_,actual_native_fixed_level_inclusion_jet_range ν hS (0 : R) hR hDim⟩
  ext y
  constructor
  · rintro ⟨p,rfl⟩
    exact p.property
  · intro hy
    exact ⟨⟨y,hy⟩,rfl⟩

/-- The identification with ker dν is the actual inclusion
differential, as a continuous linear equivalence. -/
def actualSecondWindowLevelTangentKernelEquiv (p : P) :
    letI := AQ
    K₂ ≃L[ℝ] (mfderiv IF IR ν p.val : F →L[ℝ] R).toLinearMap.ker := by
  letI := AQ
  letI : IsManifold IF ∞ Q := AM
  exact actualNativeFixedLevelInclusionJetKernelEquiv ν hS (0 : R) hR hDim p

theorem actual_secondWindowLevel_tangentKernelEquiv_apply (p : P) (v : K₂) :
    letI := AQ
    letI := A₂
    (actualSecondWindowLevelTangentKernelEquiv ψ w μ hm N e hN hψ p v).val =
      (mfderiv IK₂ IF i p : K₂ →L[ℝ] F) v := rfl

#print axioms actualSecondWindowLevelAtlas
#print axioms actual_secondWindowLevel_isManifold
#print axioms actual_secondWindowLevel_local_split
#print axioms actual_secondWindowLevel_inclusion_geometry
#print axioms actualSecondWindowLevelTangentKernelEquiv
#print axioms actual_secondWindowLevel_tangentKernelEquiv_apply
end CannasHarness.Smooth.Ch24ActualSecondWindowLevel

