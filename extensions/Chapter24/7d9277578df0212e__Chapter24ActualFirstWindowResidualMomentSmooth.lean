import CannasHarness.Chapter24ActualFirstWindowResidualMomentFactor

/-! Prove smoothness of the actual residual moment factor on the
same window quotient by its previously verified actual sections. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3500000
noncomputable section
open Set Function Filter Topology Manifold TopologicalSpace ChartedSpace
open scoped ContDiff Manifold

namespace CannasHarness.Smooth.Ch24ActualFirstWindowResidualMomentSmooth

open Ch24ActualFirstWindowResidualMomentFactor

open Ch24ActualFirstWindowResidualSmoothAction Ch24NativeMomentRestriction Ch24ActualOpenLevel
open Ch25CompactAdjoint

open Ch24ActualFirstOrbitEventualSection Ch24ActualNormalGroupQuotientSection
open Ch24ActualFirstOrbitProjectionSmooth

open Ch24ActualFirstOrbitSmoothAtlas Ch24ActualFirstOrbitLocalSection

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

variable (hN : IsClosed (N : Set G))

local notation "F" => NativeFirstOrbitModel C E
local notation "IF" => 𝓘(ℝ,F)
local notation "IK" => 𝓘(ℝ,K)
local notation "AQ" => actualFirstOrbitChartedSpace ψ w μ hm N hi hN
local notation "O" => actualFirstOrbitSectionDomain ψ w μ hm N hi hN

local notation "ID" => 𝓘(ℝ,D)
local notation "IH" => 𝓘(ℝ,H)
local notation "QG" => G ⧸ N
local notation "pG" => (QuotientGroup.mk : G → QG)
local notation "act" => actualFirstWindowResidualOrbitAction ψ w μ hm N e

local notation "W" => actualFirstWindowOpen ψ w μ hm
local notation "μN" => restrictedMoment (C := C) N.subtype μ
local notation "j" => actualOpenLevelInclusion W μN 0
local notation "dπG" => (quotientIdentityDerivative N : D →L[ℝ] H)
local notation "λa" => ambientResidualFunctional N μ e.surjProjection

local notation "IE" => 𝓘(ℝ,E)
local notation "IHR" => 𝓘(ℝ,H →L[ℝ] ℝ)
local notation "ν" => actualFirstWindowResidualMoment ψ w μ hm N e

/-- Use the actual original inclusion into M and the true local
sections of the original quotient projection. -/
theorem actual_firstWindowResidualMoment_smooth :
    letI := AQ
    ContMDiff IF IHR ∞ ν := by
  letI := A
  letI := AQ
  have hj : ContMDiff IK IE ∞ j := (actual_firstWindowLevel_geometry ψ w μ hm N hi).2.2.1
  have hCov : ContMDiff IE IHR ∞ λa := ambientResidualFunctional_smooth N μ e.surjProjection hm.smooth
  have hEq : ν ∘ q = λa ∘ j := funext (actual_firstWindowResidualMoment_mk ψ w μ hm N e)
  have hcomp : ContMDiff IK IHR ∞ (ν ∘ q) := hEq.symm ▸ hCov.comp hj
  intro y
  obtain ⟨s,hs,hproj⟩ := actual_firstWindowOrbitProjection_eventualSection ψ w μ hm N hi hN y
  apply (hcomp.contMDiffAt.comp y hs).congr_of_eventuallyEq
  filter_upwards [hproj] with z hz
  exact (congrArg ν hz).symm

#print axioms actual_firstWindowResidualMoment_smooth
end CannasHarness.Smooth.Ch24ActualFirstWindowResidualMomentSmooth
