import CannasHarness.Chapter22ActualHW17KksNativeOrbitTangent
import CannasHarness.Chapter22ActualHW17CoadjointOrbitConstantRank

/-! Independent audit: produce a genuine interval in the original closed
subgroup, and relate the fixed native coadjoint rank at two arbitrary group
elements without supplying any stabilizer parametrization. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
noncomputable section
open scoped Manifold ContDiff Topology
open CannasHarness.Smooth.Ch22HW17.NativeGroup
namespace CannasHW17StabilizerRAW

variable {E H G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  [TopologicalSpace H] [TopologicalSpace G] [ChartedSpace H G] [Group G]
  (I : ModelWithCorners ℝ E H) [LieGroup I ∞ G] [I.Boundaryless]

local notation "D" => (E →L[ℝ] ℝ)
local notation "𝔤" => GroupLieAlgebra I G

theorem rawActualStabilizerInterval (ξ : D) (X : 𝔤)
    (h : ∀ Y : 𝔤, ξ (show E from (⁅X,Y⁆ : 𝔤)) = 0) :
    ∃ ε > (0 : ℝ), ∃ γ : ℝ → G, γ 0 = 1 ∧
      (∀ t : ℝ, |t| < ε → actualCoadjoint I (γ t) ξ = ξ) ∧
      HasMFDerivAt 𝓘(ℝ,ℝ) I γ 0 ((1 : ℝ →L[ℝ] ℝ).smulRight X) := by
  have hz : actualCoadjointOrbitDerivative (G := G) I ξ X = 0 := by
    apply ContinuousLinearMap.ext
    intro Y
    have he := actualCoadjointOrbitDerivative_apply I ξ X Y
    rw [homework17_1_actual_adjoint_generator I X Y,h Y,neg_zero] at he
    exact he
  obtain ⟨γ,hγ,hS,hD⟩ := (actualCoadjointStabilizer_velocity_iff I ξ X).mp hz
  obtain ⟨ε,hε,hs⟩ := Metric.mem_nhds_iff.mp hS
  refine ⟨ε,hε,γ,hγ,?_,hD⟩
  intro t ht
  apply (actualCoadjointStabilizer_mem I ξ (γ t)).mp
  apply hs
  simpa [Metric.mem_ball,Real.dist_eq] using ht

omit [CompleteSpace E] [I.Boundaryless] in
theorem rawActualOrbitRankBetweenArbitraryGroupPoints (ξ : D) (g h : G) :
    Module.finrank ℝ (ActualCoadjointRangeAt I ξ g) =
      Module.finrank ℝ (ActualCoadjointRangeAt I ξ h) :=
  ((actualCoadjointRangeEquiv I ξ g).symm.trans (actualCoadjointRangeEquiv I ξ h)).finrank_eq

theorem rawKksNonzeroTangentDetected (ξ : D)
    (u : NativeVelocitySubspace (G := G) I ξ) (hu : u ≠ 0) :
    ∃ v : NativeVelocitySubspace (G := G) I ξ, actualNativeVelocityKksForm I ξ u v ≠ 0 := by
  contrapose! hu
  exact actualNativeVelocityKksForm_nondegenerate I ξ hu

#print axioms rawActualStabilizerInterval
#print axioms rawActualOrbitRankBetweenArbitraryGroupPoints
#print axioms rawKksNonzeroTangentDetected
end CannasHW17StabilizerRAW
