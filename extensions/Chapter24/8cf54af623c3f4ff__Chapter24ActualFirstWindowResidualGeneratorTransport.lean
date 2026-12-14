import CannasHarness.Chapter24ActualFirstWindowResidualMomentSmooth
import CannasHarness.Chapter24ActualFirstOrbitSymplecticForm

/-! The actual transport of the first-window full group generator
under the true quotient projection, with exact reduced pairing. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3500000
noncomputable section
open Set Function Filter Topology Manifold TopologicalSpace ChartedSpace
open scoped ContDiff Manifold

namespace CannasHarness.Smooth.Ch24ActualFirstWindowResidualGeneratorTransport

open Ch24ActualEquivariantGenerator Ch24ActualFirstReducedTwoForm Ch24ActualFirstOrbitBasicComparisons
open Ch24ActualFirstWindowResidualMomentFactor Ch24ActualFirstWindowResidualMomentSmooth
open Ch24ActualFirstOrbitSymplecticForm

open Ch24ActualFirstWindowResidualSmoothAction Ch24NativeMomentRestriction Ch24ActualOpenLevel
open Ch25CompactAdjoint

open Ch24ActualFirstOrbitEventualSection Ch24ActualNormalGroupQuotientSection
open Ch24ActualFirstOrbitProjectionSmooth

open Ch24ActualFirstOrbitSmoothAtlas Ch24ActualFirstOrbitLocalSection

open Ch24ActualFirstOrbitResidualAction

open Ch24ActualFirstLevel Ch24ActualFirstLevelSubgroup Ch24ActualFirstLevelNormal Ch24ActualFirstLevelForm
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
local notation "IR" => 𝓘(ℝ,ℝ)
local notation "IHR" => 𝓘(ℝ,H →L[ℝ] ℝ)
local notation "AM" => actualFirstOrbitIsManifold ψ w μ hm N hi hN
local notation "Ω" => actualFirstLevelForm ψ w μ hm N hi
local notation "λq" => actualFirstWindowResidualMoment ψ w μ hm N e
local notation "γ" => actualFirstWindowResidualSmoothAction ψ w μ hm N e hN
local notation "red" => actualFirstOrbitSymplecticForm ψ w μ hm N hi hN
local notation "dp" => actualFirstOrbitDifferential ψ w μ hm N hi hN

/-- Differentiate the actual representative equation at the original
group identity, not an assumed relation between fundamental fields. -/
theorem actual_firstWindowResidualGenerator_projection (X : D) (x : L) :
    letI := A
    letI := AQ
    dp x ((α).fundamental X x) = (γ).fundamental (dπG X) (q x) := by
  letI := A
  letI := AQ
  have hs := actual_firstOrbitProjection_smooth ψ w μ hm N hi hN
  exact generatorDerivativeAlongEquivariantHom (QuotientGroup.mk' N) e.smoothProjection α γ q hs
    (fun g p ↦ (actual_firstWindowResidualSmoothAction_mk ψ w μ hm N e hN g p).symm) X x

/-- Evaluate the actual original and reduced two-forms at the
genuine generator pair on this same restricted first window. -/
theorem actual_firstWindowResidualGenerator_pairing (hψ : ψ.IsSymplectic w)
    (X : D) (x : L) (v : K) :
    letI := A
    letI := AQ
    letI := AM
    let dj : K →L[ℝ] E := mfderiv IK IE j x
    (red hψ).form.eval₂ (q x) ((γ).fundamental (dπG X) (q x)) (dp x v) =
      w.form.eval₂ (j x) (ψ.fundamental X (j x)) (dj v) := by
  letI := A
  letI := AQ
  letI : IsManifold IF ∞ Q := AM
  let U : K := (α).fundamental X x
  have hx := actual_firstWindowResidualGenerator_projection ψ w μ hm N e hN X x
  have hPair : (red hψ).form.eval₂ (q x) (dp x U) (dp x v) =
      Form.eval₂ Ω x U v :=
    actual_firstReducedTwoForm_value_onRepresentative ψ w μ hm N hi hN hψ
      (q x) x rfl (dp x U) (dp x v) U v rfl rfl
  have hP := actual_firstLevel_form_eval ψ w μ hm N hi x U v
  have hJG : mfderiv IK IE j x U = ψ.fundamental X (j x) :=
    actual_firstLevel_full_generator ψ w μ hm N e X x
  change dp x U = (γ).fundamental (dπG X) (q x) at hx
  rw [hx] at hPair
  rw [hJG] at hP
  exact hPair.trans hP

#print axioms actual_firstWindowResidualGenerator_projection
#print axioms actual_firstWindowResidualGenerator_pairing
end CannasHarness.Smooth.Ch24ActualFirstWindowResidualGeneratorTransport
