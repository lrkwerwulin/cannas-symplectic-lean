import CannasHarness.Chapter30MarkedNativeEndpointDiffeomorphC2
import CannasHarness.Chapter30MarkedActualClosedClockGammaC2
import CannasHarness.Chapter30MarkedActualSignedEndpointC1

/-! Upgrade the literal signed endpoint pair from its actual W and
Wb, at one fixed terminal time on each side. The existing opens,
inverse, phase identities, and marked first jets are unchanged. -/

set_option autoImplicit false
set_option warningAsError true
set_option synthInstance.maxSize 512
set_option synthInstance.maxHeartbeats 3000
set_option maxHeartbeats 430000

noncomputable section
namespace Cannas.ActualCoisotropicAffine
open Set
open scoped ContDiff Manifold Topology

variable {G : Type} [Group G] {E N : Type}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  [NormedAddCommGroup N] [NormedSpace ℝ N] [CompleteSpace N]
local notation "V" => (E × N)
local notation "I" => (Icc (0 : ℝ) 1)

structure MarkedSignedTimeOneNativeC2 (R : G →* V ≃L[ℝ] V)
    (F Fb : V × ℝ → V) (S : Set V) (c : V) (e : OpenPartialHomeomorph V V) : Prop where
  originalEndpoint : MarkedSignedTimeOneNativeC1 R F Fb S c e
  forwardC2 : ContDiffOn ℝ 2 e e.source
  reverseC2 : ContDiffOn ℝ 2 e.symm e.target
  nativeOpenDiffeomorph : ∃ φ : Diffeomorph 𝓘(ℝ,V) 𝓘(ℝ,V)
      (markedEndpointSourceOpens e) (markedEndpointTargetOpens e) 2,
    (∀ p : markedEndpointSourceOpens e, ((φ p : markedEndpointTargetOpens e) : V) = e p) ∧
    (∀ q : markedEndpointTargetOpens e, ((φ.symm q : markedEndpointSourceOpens e) : V) = e.symm q)
  forwardSecondDerivative : ∀ p ∈ e.source,
    HasFDerivAt (fderiv ℝ (e : V → V)) (markedSelectedSecondVariationalOperator F p 1) p
  reverseSecondDerivative : ∀ q ∈ e.target,
    HasFDerivAt (fderiv ℝ (e.symm : V → V)) (markedSelectedSecondVariationalOperator Fb q 1) q

theorem MarkedSignedTimeOneNativeC1.upgrade_to_native_C2
    {R : G →* V ≃L[ℝ] V} {F Fb : V × ℝ → V} {D Db : Set (V × ℝ)} {S : Set V}
    {c : V} {r : ℝ} {e : OpenPartialHomeomorph V V}
    (H : MarkedSignedTimeOneNativeC1 R F Fb S c e)
    (W : MarkedSpatialSmallWindow F D c r) (Wb : MarkedSpatialSmallWindow Fb Db c r)
    (hBall : S ⊆ Metric.ball c (r/2)) :
    MarkedSignedTimeOneNativeC2 R F Fb S c e := by
  have hS : e.source ⊆ S := by
    rw [H.matching.source_eq]
    exact inter_subset_left
  have hT : e.target ⊆ S := by
    rw [H.matching.target_eq]
    exact inter_subset_left
  have hB := hBall.trans Metric.ball_subset_closedBall
  have h1 : (1:ℝ) ∈ I := by norm_num
  have hF : ContDiffOn ℝ 2 e e.source := by
    rw [H.matching.forward_eq]
    exact (W.selected_fixed_clock_contDiffOn_two h1).mono (hS.trans hB)
  have hG : ContDiffOn ℝ 2 e.symm e.target := by
    rw [H.matching.reverse_eq]
    exact (Wb.selected_fixed_clock_contDiffOn_two h1).mono (hT.trans hB)
  refine ⟨H,hF,hG,⟨markedEndpointNativeC2Diffeomorph e hF hG,
    markedEndpointNativeC2Diffeomorph_forward e hF hG,
    markedEndpointNativeC2Diffeomorph_reverse e hF hG⟩,?_,?_⟩
  · intro p hp
    rw [H.matching.forward_eq]
    exact W.selected_fderiv_hasFDerivAt (hBall (hS hp)) h1
  · intro q hq
    rw [H.matching.reverse_eq]
    exact Wb.selected_fderiv_hasFDerivAt (hBall (hT hq)) h1

end Cannas.ActualCoisotropicAffine
