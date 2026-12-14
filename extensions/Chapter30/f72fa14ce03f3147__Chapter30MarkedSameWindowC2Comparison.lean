import CannasHarness.Chapter30MarkedCrossModelEndpointC2
import CannasHarness.Chapter30MarkedSameWindowC1Comparison
import CannasHarness.Chapter30MarkedActualSignedEndpointC2

/-! The already proved signed pullback applies to the same exact forward
endpoint and common small window used by the actual C² inverse pair.
Only the new degree-two comparison is assembled here. -/

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 600000

noncomputable section
namespace Cannas.ActualCoisotropicAffine
open Set Function
open scoped ContDiff Manifold Topology

variable {G : Type} [Group G] {E N N' : Type}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  [NormedAddCommGroup N] [NormedSpace ℝ N] [CompleteSpace N]
  [NormedAddCommGroup N'] [NormedSpace ℝ N']
local notation "X" => (E × N)
local notation "Y" => (E × N')
local notation "Two" => (X [⋀^Fin 2]→L[ℝ] ℝ)
local notation "Two'" => (Y [⋀^Fin 2]→L[ℝ] ℝ)
local notation "Cov" => (X →L[ℝ] ℝ)

structure MarkedC2AffineSymplecticComparison
    (R : G →* X ≃L[ℝ] X) (R' : G →* Y ≃L[ℝ] Y)
    (A : E → X ≃L[ℝ] Y) (B₀ : X → Two) (B₁ : Y → Two')
    (e : OpenPartialHomeomorph X Y) (Φ : OpenPartialHomeomorph X X) (x : E)
    (d : OpenPartialHomeomorph X Y) : Prop where
  sameComparison : d = markedAffineEndpointComposition e Φ
  originalComparison : MarkedC1AffineSymplecticComparison R R' A B₀ B₁ e Φ x d
  forwardC2 : ContDiffOn ℝ 2 d d.source
  inverseC2 : ContDiffOn ℝ 2 d.symm d.target
  nativeOpenDiffeomorph : ∃ ψ : Diffeomorph 𝓘(ℝ,X) 𝓘(ℝ,Y)
      (markedComparisonSourceOpens d) (markedComparisonTargetOpens d) 2,
    (∀ p : markedComparisonSourceOpens d, ((ψ p : markedComparisonTargetOpens d) : Y) = d p) ∧
    (∀ q : markedComparisonTargetOpens d, ((ψ.symm q : markedComparisonSourceOpens d) : X) = d.symm q)

variable (ρ : G →* E ≃L[ℝ] E) (η : G →* N ≃L[ℝ] N) (η' : G →* N' ≃L[ℝ] N')
local notation "RR" => (splitLinearRepresentation ρ η)
local notation "RR'" => (splitLinearRepresentation ρ η')

theorem actual_marked_signed_same_window_C2_comparison
    (A : E → X ≃L[ℝ] Y) (e : OpenPartialHomeomorph X Y)
    (he : (e : X → Y) = markedAffineJet A)
    (heC : ContDiffOn ℝ ∞ e e.source) (heI : ContDiffOn ℝ ∞ e.symm e.target)
    (heq : ∀ g : G, ∀ p ∈ e.source, e (RR g p) = RR' g (e p))
    (hMark : ∀ y : E, (y,(0:N)) ∈ e.source →
      ContDiffAt ℝ ∞ (fun z => (A z : X →L[ℝ] Y)) y ∧
        ∀ u : E, A y (u,0) = (u,0))
    {B₀ δ : X → Two} {B₁ : Y → Two'} {α : X → Cov}
    (hδ : δ = markedTwoDifference e B₀ B₁)
    (hM : MarkedActualMoserPencilData ρ η e.source B₀ δ α)
    (hα : ∀ p ∈ markedRadialCore e.source, DifferentiableAt ℝ α p)
    (hExt : ∀ p ∈ markedRadialCore e.source, markedExteriorOne α p = δ p)
    {x : E} {r : ℝ}
    (W : MarkedSpatialSmallWindow (markedRelativeMoserVector B₀ δ α)
      (markedPencilLocus B₀ δ (markedRadialCore e.source)) (x,0) r)
    (Φ : OpenPartialHomeomorph X X)
    (H : MarkedSignedTimeOneNativeC2 RR
      (markedRelativeMoserVector B₀ δ α)
      (markedRelativeMoserVector (markedReversePencilBase B₀ δ) (-δ) (-α))
      (markedInvariantCurveEntry RR (x,0) r) (x,0) Φ) :
    MarkedC2AffineSymplecticComparison RR RR' A B₀ B₁ e Φ x (markedAffineEndpointComposition e Φ) := by
  let d := markedAffineEndpointComposition e Φ
  let S := markedInvariantCurveEntry RR (x,(0:N)) r
  have hB : S ⊆ Metric.ball ((x,0):X) (r/2) := compactLinearInvariantCore_subset RR _
  have hTar : Φ.target ⊆ S := by
    rw [H.originalEndpoint.matching.target_eq]
    exact inter_subset_left
  have hT : Φ.target ⊆ e.source := fun p hp =>
    markedRadialCore_subset _
      (W.initial_in_literal_radial_core (Metric.ball_subset_closedBall (hB (hTar hp))))
  have hOld := actual_marked_signed_same_window_C1_comparison ρ η η' A e he heC heI heq
    hMark hδ hM hα hExt W Φ H.originalEndpoint
  obtain ⟨hNew,hNewI⟩ := marked_affine_endpoint_C2 e Φ hT heC heI H.forwardC2 H.reverseC2
  exact ⟨rfl,hOld,hNew,hNewI,⟨markedComparisonNativeC2 d hNew hNewI,
    markedComparisonNativeC2_forward d hNew hNewI,markedComparisonNativeC2_inverse d hNew hNewI⟩⟩

end Cannas.ActualCoisotropicAffine
