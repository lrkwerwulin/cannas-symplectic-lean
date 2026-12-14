import CannasHarness.Chapter30MarkedSignedEndpointSmooth
import CannasHarness.Chapter30MarkedSameWindowC1Comparison

/-! The same genuine signed transport is now a native smooth
symplectic comparison. The endpoint trajectory, opposite signed
clock, affine map, opens, marks, and phases are not reselected. -/

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 640000

noncomputable section
namespace Cannas.ActualCoisotropicAffine
open Set Filter Function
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

omit [CompleteSpace E] [CompleteSpace N] in
/-- Pullback by the actual old inverse, and its nondegenerate form,
not a separate choice of an inverse continuous linear map. -/
theorem marked_smooth_comparison_inverse_form
    (d : OpenPartialHomeomorph X Y) (B₀ : X → Two) (B₁ : Y → Two')
    (hD : ContDiffOn ℝ ∞ d d.source) (hI : ContDiffOn ℝ ∞ d.symm d.target)
    (hΩ : EqOn (markedTwoPullback d B₁) B₀ d.source)
    (hN : ∀ p ∈ d.source, markedTwoLeftNondegenerate (B₀ p)) :
    EqOn (markedTwoPullback d.symm B₀) B₁ d.target ∧
      ∀ q ∈ d.target, markedTwoLeftNondegenerate (B₁ q) := by
  have hAt (q : Y) (hq : q ∈ d.target) :
      ∀ v : Y, fderiv ℝ d (d.symm q) (fderiv ℝ d.symm q v) = v := by
    have hp := d.map_target hq
    have hDf := ((hD (d.symm q) hp).contDiffAt (d.open_source.mem_nhds hp)).differentiableAt (by simp)
    have hDi := ((hI q hq).contDiffAt (d.open_target.mem_nhds hq)).differentiableAt (by simp)
    have hEq : ∀ᶠ s in 𝓝 q, d (d.symm s) = s := by
      filter_upwards [d.open_target.mem_nhds hq] with s hs
      exact d.right_inv hs
    have hL := (hDf.hasFDerivAt.comp q hDi.hasFDerivAt).unique
      ((hasFDerivAt_id q).congr_of_eventuallyEq hEq)
    exact fun v => congrArg (fun K : Y →L[ℝ] Y => K v) hL
  constructor
  · intro q hq
    let p := d.symm q
    have hp : p ∈ d.source := d.map_target hq
    have hd : d p = q := d.right_inv hq
    ext w
    let I : Y →L[ℝ] X := fderiv ℝ d.symm q
    have hw : (fderiv ℝ d p : X → Y) ∘ ((I : Y → X) ∘ w) = w := by
      funext i
      exact hAt q hq (w i)
    have h := congrArg (fun B : Two => B ((I : Y → X) ∘ w)) (hΩ hp)
    change B₁ (d p) ((fderiv ℝ d p : X → Y) ∘ ((I : Y → X) ∘ w)) =
      B₀ p ((I : Y → X) ∘ w) at h
    rw [hd,hw] at h
    exact h.symm
  · intro q hq u hu
    let p := d.symm q
    have hp : p ∈ d.source := d.map_target hq
    have hd : d p = q := d.right_inv hq
    let I : Y →L[ℝ] X := fderiv ℝ d.symm q
    have hu0 : I u = 0 := by
      apply hN p hp
      intro v
      rw [← hΩ hp,markedTwoPullback_slots,hd,show fderiv ℝ d p (I u) = u from hAt q hq u]
      exact hu _
    calc
      u = fderiv ℝ d p (I u) := (hAt q hq u).symm
      _ = 0 := by rw [hu0,map_zero]

structure MarkedSmoothAffineSymplecticComparison
    (R : G →* X ≃L[ℝ] X) (R' : G →* Y ≃L[ℝ] Y)
    (A : E → X ≃L[ℝ] Y) (B₀ : X → Two) (B₁ : Y → Two')
    (e : OpenPartialHomeomorph X Y) (Φ : OpenPartialHomeomorph X X) (x : E)
    (d : OpenPartialHomeomorph X Y) : Prop where
  sameComparison : d = markedAffineEndpointComposition e Φ
  originalComparison : MarkedC1AffineSymplecticComparison R R' A B₀ B₁ e Φ x d
  forwardSmooth : ContDiffOn ℝ ∞ d d.source
  inverseSmooth : ContDiffOn ℝ ∞ d.symm d.target
  actualInversePullback : EqOn (markedTwoPullback d.symm B₀) B₁ d.target
  sourceNondegenerate : ∀ p ∈ d.source, markedTwoLeftNondegenerate (B₀ p)
  targetNondegenerate : ∀ q ∈ d.target, markedTwoLeftNondegenerate (B₁ q)
  nativeOpenDiffeomorph : ∃ ψ : Diffeomorph 𝓘(ℝ,X) 𝓘(ℝ,Y)
      (markedComparisonSourceOpens d) (markedComparisonTargetOpens d) ∞,
    ψ.toEquiv = d.toHomeomorphSourceTarget.toEquiv ∧
    (∀ p : markedComparisonSourceOpens d, ((ψ p : markedComparisonTargetOpens d) : Y) = d p) ∧
    (∀ q : markedComparisonTargetOpens d, ((ψ.symm q : markedComparisonSourceOpens d) : X) = d.symm q)

variable (ρ : G →* E ≃L[ℝ] E) (η : G →* N ≃L[ℝ] N) (η' : G →* N' ≃L[ℝ] N')
local notation "RR" => (splitLinearRepresentation ρ η)
local notation "RR'" => (splitLinearRepresentation ρ η')

theorem actual_marked_signed_same_window_smooth_comparison
    (A : E → X ≃L[ℝ] Y) (e : OpenPartialHomeomorph X Y)
    (he : (e : X → Y) = markedAffineJet A)
    (heC : ContDiffOn ℝ ∞ e e.source) (heI : ContDiffOn ℝ ∞ e.symm e.target)
    (heq : ∀ g : G, ∀ p ∈ e.source, e (RR g p) = RR' g (e p))
    (hMark : ∀ y : E, (y,(0:N)) ∈ e.source →
      ContDiffAt ℝ ∞ (fun z => (A z : X →L[ℝ] Y)) y ∧ ∀ u : E, A y (u,0) = (u,0))
    {B₀ δ : X → Two} {B₁ : Y → Two'} {α : X → Cov}
    (hδ : δ = markedTwoDifference e B₀ B₁)
    (hM : MarkedActualMoserPencilData ρ η e.source B₀ δ α)
    (hα : ∀ p ∈ markedRadialCore e.source, DifferentiableAt ℝ α p)
    (hExt : ∀ p ∈ markedRadialCore e.source, markedExteriorOne α p = δ p)
    {x : E} {r : ℝ}
    (W : MarkedSpatialSmallWindow (markedRelativeMoserVector B₀ δ α)
      (markedPencilLocus B₀ δ (markedRadialCore e.source)) (x,0) r)
    (Φ : OpenPartialHomeomorph X X)
    (H : MarkedSignedTimeOneNativeSmooth RR
      (markedRelativeMoserVector B₀ δ α)
      (markedRelativeMoserVector (markedReversePencilBase B₀ δ) (-δ) (-α))
      (markedInvariantCurveEntry RR (x,0) r) (x,0) Φ) :
    MarkedSmoothAffineSymplecticComparison RR RR' A B₀ B₁ e Φ x (markedAffineEndpointComposition e Φ) := by
  let d := markedAffineEndpointComposition e Φ
  let S := markedInvariantCurveEntry RR (x,(0:N)) r
  have hB : S ⊆ Metric.ball ((x,0):X) (r/2) := compactLinearInvariantCore_subset RR _
  have hSrc : Φ.source ⊆ S := by
    rw [H.originalEndpoint.matching.source_eq]
    exact inter_subset_left
  have hTar : Φ.target ⊆ S := by
    rw [H.originalEndpoint.matching.target_eq]
    exact inter_subset_left
  have hT : Φ.target ⊆ e.source := fun p hp =>
    markedRadialCore_subset _
      (W.initial_in_literal_radial_core (Metric.ball_subset_closedBall (hB (hTar hp))))
  have hOld := actual_marked_signed_same_window_C1_comparison ρ η η' A e he heC heI heq
    hMark hδ hM hα hExt W Φ H.originalEndpoint
  obtain ⟨hNew,hNewI⟩ := marked_affine_endpoint_smooth e Φ hT heC heI H.forwardSmooth H.reverseSmooth
  have hN (p : X) (hp : p ∈ d.source) : markedTwoLeftNondegenerate (B₀ p) := by
    have hpS : p ∈ S := hSrc (hOld.source_eq ▸ hp)
    have hpB : p ∈ Metric.closedBall (x,(0:N)) r :=
      Metric.closedBall_subset_closedBall (by linarith only [W.picard.radiusPos])
        (Metric.ball_subset_closedBall (hB hpS))
    have hp0 : (p,(0:ℝ)) ∈ markedPencilLocus B₀ δ (markedRadialCore e.source) :=
      W.picard.domain ⟨hpB,show (0:ℝ) ∈ Icc 0 1 by norm_num⟩
    have hFlat : (markedTwoContract (B₀ p)).IsInvertible := by
      have hi : (markedTwoContract (markedAffinePencil B₀ δ (p,0))).IsInvertible := hp0.2
      rwa [markedAffinePencil_zero] at hi
    intro u hu
    apply hFlat.injective
    rw [map_zero]
    apply ContinuousLinearMap.ext
    intro v
    rw [markedTwoContract_apply,zero_apply]
    exact hu v
  obtain ⟨hBack,hNT⟩ := marked_smooth_comparison_inverse_form d B₀ B₁ hNew hNewI hOld.actualPullback hN
  exact ⟨rfl,hOld,hNew,hNewI,hBack,hN,hNT,⟨markedOpenNativeSmoothDiffeomorph d hNew hNewI,
    markedOpenNativeSmoothDiffeomorph_toEquiv d hNew hNewI,
    markedOpenNativeSmoothDiffeomorph_forward d hNew hNewI,markedOpenNativeSmoothDiffeomorph_reverse d hNew hNewI⟩⟩

end Cannas.ActualCoisotropicAffine
