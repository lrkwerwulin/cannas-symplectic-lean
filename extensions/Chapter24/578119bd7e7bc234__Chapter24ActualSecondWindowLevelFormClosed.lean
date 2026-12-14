import CannasHarness.Chapter24ActualSecondWindowLevelForm
import CannasHarness.Chapter24NativeGlobalPullbackSmoothClosed

/-! Smoothness and closedness of the very same actual restricted
first-reduced tensor. No second quotient is introduced. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2500000
noncomputable section
open Set Function Topology Manifold
open scoped ContDiff Manifold

namespace CannasHarness.Smooth.Ch24ActualSecondWindowLevelFormClosed
open Ch24ActualFirstLevelOrbitChart Ch24ActualFirstOrbitSmoothAtlas Ch24NativeNormalResidualDual
open Ch24ActualFirstOrbitSymplecticForm Ch24ActualSecondWindowLevel
open Ch24ActualSecondWindowLevelForm Ch24NativeGlobalPullback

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
  (e : NativeNormalExactDifferential N C D H) (hN : IsClosed (N : Set G))
  (hψ : ψ.IsSymplectic w)

local notation "Q" => NativeFirstLevelOrbitQuotient ψ w μ hm N e.smoothInclusion
local notation "P" => NativeSecondWindowLevel ψ w μ hm N e
local notation "F" => NativeFirstOrbitModel C E
local notation "K₂" => NativeSecondWindowLevelModel C E H
local notation "IF" => 𝓘(ℝ,F)
local notation "IK₂" => 𝓘(ℝ,K₂)
local notation "i" => (Subtype.val : P → Q)
local notation "AQ" => actualFirstOrbitChartedSpace ψ w μ hm N e.smoothInclusion hN
local notation "AM" => actualFirstOrbitIsManifold ψ w μ hm N e.smoothInclusion hN
local notation "A₂" => actualSecondWindowLevelAtlas ψ w μ hm N e hN hψ
local notation "M₂" => actual_secondWindowLevel_isManifold ψ w μ hm N e hN hψ
local notation "Ω" => actualSecondWindowLevelForm ψ w μ hm N e hN hψ
local notation "red" => actualFirstOrbitSymplecticForm ψ w μ hm N e.smoothInclusion hN hψ

/-- This exact zero-level tensor is smooth and closed on the
previous native atlas, before any form descent or quotient. -/
theorem actual_secondWindowLevel_form_smooth_closed :
    letI := A₂
    (Ω).IsSmooth ∧ (Ω).IsClosed := by
  letI := AQ
  letI : IsManifold IF ∞ Q := AM
  letI := A₂
  letI : IsManifold IK₂ ∞ P := M₂
  have hi := (actual_secondWindowLevel_inclusion_geometry ψ w μ hm N e hN hψ).2.1
  exact ⟨native_globalPullback_smooth i hi (red).form (red).isSymplectic.1,
    native_globalPullback_closed i hi (red).form (red).isSymplectic.1 (red).isSymplectic.2.1⟩

#print axioms actual_secondWindowLevel_form_smooth_closed
end CannasHarness.Smooth.Ch24ActualSecondWindowLevelFormClosed
