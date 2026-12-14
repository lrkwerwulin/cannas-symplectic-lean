import CannasHarness.Chapter30MarkedNativeOpenSmoothDiffeomorph
import CannasHarness.Chapter30MarkedSelectedClockSmooth

/-! At the fixed original terminal time, apply nonlinear selected-clock
smoothness separately to the real forward W and reflected Wb on the
literal two matching open sets. The old inverse and all its marked and
group data are retained. No open time extension is needed. -/

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 570000

noncomputable section
namespace Cannas.ActualCoisotropicAffine
open Set
open scoped ContDiff Manifold Topology

variable {G : Type} [Group G] {E N : Type}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  [NormedAddCommGroup N] [NormedSpace ℝ N] [CompleteSpace N]
local notation "V" => (E × N)
local notation "I" => (Icc (0 : ℝ) 1)
local notation "K" => (Icc (-1 : ℝ) 2)
local notation "Two" => (V [⋀^Fin 2]→L[ℝ] ℝ)
local notation "Cov" => (V →L[ℝ] ℝ)

structure MarkedSignedTimeOneNativeSmooth (R : G →* V ≃L[ℝ] V)
    (F Fb : V × ℝ → V) (S : Set V) (c : V) (e : OpenPartialHomeomorph V V) : Prop where
  originalEndpoint : MarkedSignedTimeOneNativeC1 R F Fb S c e
  forwardSmooth : ContDiffOn ℝ ∞ e e.source
  reverseSmooth : ContDiffOn ℝ ∞ e.symm e.target
  nativeOpenDiffeomorph : ∃ φ : Diffeomorph 𝓘(ℝ,V) 𝓘(ℝ,V)
      (markedEndpointSourceOpens e) (markedEndpointTargetOpens e) ∞,
    φ.toEquiv = e.toHomeomorphSourceTarget.toEquiv ∧
    (∀ p : markedEndpointSourceOpens e, ((φ p : markedEndpointTargetOpens e) : V) = e p) ∧
    (∀ q : markedEndpointTargetOpens e, ((φ.symm q : markedEndpointSourceOpens e) : V) = e.symm q)

theorem MarkedSignedTimeOneNativeC1.upgrade_to_native_smooth
    {R : G →* V ≃L[ℝ] V} {F Fb : V × ℝ → V} {D Db : Set (V × ℝ)} {S : Set V}
    {c : V} {r : ℝ} {e : OpenPartialHomeomorph V V}
    (H : MarkedSignedTimeOneNativeC1 R F Fb S c e)
    (W : MarkedSpatialSmallWindow F D c r) (Wb : MarkedSpatialSmallWindow Fb Db c r)
    (hBall : S ⊆ Metric.closedBall c (r/2)) :
    MarkedSignedTimeOneNativeSmooth R F Fb S c e := by
  have hS : e.source ⊆ S := by
    rw [H.matching.source_eq]
    exact inter_subset_left
  have hT : e.target ⊆ S := by
    rw [H.matching.target_eq]
    exact inter_subset_left
  have h1 : (1:ℝ) ∈ I := by norm_num
  have hF : ContDiffOn ℝ ∞ e e.source := by
    rw [H.matching.forward_eq]
    exact W.selected_fixed_clock_contDiffOn_infty e.open_source (hS.trans hBall) h1
  have hB : ContDiffOn ℝ ∞ e.symm e.target := by
    rw [H.matching.reverse_eq]
    exact Wb.selected_fixed_clock_contDiffOn_infty e.open_target (hT.trans hBall) h1
  exact ⟨H,hF,hB,⟨markedOpenNativeSmoothDiffeomorph e hF hB,
    markedOpenNativeSmoothDiffeomorph_toEquiv e hF hB,
    markedOpenNativeSmoothDiffeomorph_forward e hF hB,markedOpenNativeSmoothDiffeomorph_reverse e hF hB⟩⟩

variable [TopologicalSpace G] [CompactSpace G]
  (ρ : G →* E ≃L[ℝ] E) (η : G →* N ≃L[ℝ] N)
local notation "RR" => (splitLinearRepresentation ρ η)

theorem exists_actual_marked_signed_time_one_native_smooth_diffeomorph
    (hρ : Continuous (fun q : G × E => ρ q.1 q.2))
    (hη : Continuous (fun q : G × N => η q.1 q.2))
    {O : Set V} {B δ : V → Two} {α : V → Cov}
    (h : MarkedActualMoserPencilData ρ η O B δ α)
    {x : E} (hx : (x,(0:N)) ∈ O) (hFix : ∀ g : G, ρ g x = x) :
    let c : V := (x,0)
    let F := markedRelativeMoserVector B δ α
    let D := markedPencilLocus B δ (markedRadialCore O)
    let Fb := markedRelativeMoserVector (markedReversePencilBase B δ) (-δ) (-α)
    let Db := markedPencilLocus (markedReversePencilBase B δ) (-δ) (markedRadialCore O)
    ∃ r : ℝ, MarkedSpatialSmallWindow F D c r ∧ MarkedSpatialSmallWindow Fb Db c r ∧
      Metric.closedBall c r ×ˢ K ⊆ D ∧ Metric.closedBall c r ×ˢ K ⊆ Db ∧
      ∃ Φ : OpenPartialHomeomorph V V,
        MarkedSignedTimeOneNativeSmooth RR F Fb (markedInvariantCurveEntry RR c r) c Φ := by
  let c : V := (x,0)
  obtain ⟨r,W,Wb,hD,hDb,Φ,H⟩ :=
    exists_actual_marked_signed_time_one_native_C1_diffeomorph ρ η hρ hη h hx hFix
  let S := markedInvariantCurveEntry RR c r
  have hBall : S ⊆ Metric.ball c (r/2) := compactLinearInvariantCore_subset RR _
  exact ⟨r,W,Wb,hD,hDb,Φ,H.upgrade_to_native_smooth W Wb (hBall.trans Metric.ball_subset_closedBall)⟩

end Cannas.ActualCoisotropicAffine
