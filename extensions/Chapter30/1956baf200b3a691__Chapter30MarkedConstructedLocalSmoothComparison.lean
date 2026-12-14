import CannasHarness.Chapter30MarkedSameWindowSmoothComparison

/-! Construct the original affine germ, signed radial primitive and
one matched forward/reverse endpoint pair. Their exact same-window
composition is a native smooth symplectic comparison. -/

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 660000

noncomputable section
namespace Cannas.ActualCoisotropicAffine
open Set
open scoped ContDiff Manifold Topology

variable {G : Type} [Group G] [TopologicalSpace G] [CompactSpace G]
  {E N N' : Type}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup N] [NormedSpace ℝ N] [FiniteDimensional ℝ N]
  [NormedAddCommGroup N'] [NormedSpace ℝ N']
  (ρ : G →* E ≃L[ℝ] E) (η : G →* N ≃L[ℝ] N) (η' : G →* N' ≃L[ℝ] N')
local notation "X" => (E × N)
local notation "Y" => (E × N')
local notation "Two" => (X [⋀^Fin 2]→L[ℝ] ℝ)
local notation "Two'" => (Y [⋀^Fin 2]→L[ℝ] ℝ)
local notation "RR" => (splitLinearRepresentation ρ η)
local notation "RR'" => (splitLinearRepresentation ρ η')

/-- Actual local smooth affine symplectic comparison, with no supplied open
comparison, primitive, trajectory, or inverse. The same literal
forward and reflected windows and the same endpoint are retained;
there is no comparison of independently chosen existence witnesses.
The smooth marked affine first-jet family and original closed forms
are inputs. This is not a smooth tube or a general footnote result. -/
theorem exists_constructed_marked_local_smooth_symplectic_comparison
    (A : E → X ≃L[ℝ] Y) {U : Set E} (hU : IsOpen U)
    (hA : ContDiffOn ℝ ∞ (fun y => (A y : X →L[ℝ] Y)) U)
    (hTang : ∀ y ∈ U, ∀ u : E, A y (u,0) = (u,0))
    (hρ : Continuous (fun q : G × E => ρ q.1 q.2))
    (hη : Continuous (fun q : G × N => η q.1 q.2))
    (hCov : ∀ (g : G) (y : E), y ∈ U → ρ g y ∈ U →
      ∀ w : X, A (ρ g y) (RR g w) = RR' g (A y w))
    {x : E} (hx : x ∈ U) (hFix : ∀ g : G, ρ g x = x)
    {O₀ : Set X} {O₁ : Set Y} (hO₀ : IsOpen O₀) (hO₁ : IsOpen O₁)
    (hx₀ : (x,(0:N)) ∈ O₀) (hx₁ : (x,(0:N')) ∈ O₁)
    (B₀ : X → Two) (B₁ : Y → Two')
    (h₀ : ContDiffOn ℝ ∞ B₀ O₀) (h₁ : ContDiffOn ℝ ∞ B₁ O₁)
    (hc₀ : ∀ p ∈ O₀, markedExteriorTwo B₀ p = 0)
    (hc₁ : ∀ p ∈ O₁, markedExteriorTwo B₁ p = 0)
    (hi₀ : ∀ (g : G) (p : X), p ∈ O₀ → ∀ u v : X, B₀ (RR g p) ![RR g u,RR g v] = B₀ p ![u,v])
    (hi₁ : ∀ (g : G) (p : Y), p ∈ O₁ → ∀ u v : Y, B₁ (RR' g p) ![RR' g u,RR' g v] = B₁ p ![u,v])
    (hPair : ∀ y : E, y ∈ U → (y,(0:N)) ∈ O₀ → (y,(0:N')) ∈ O₁ →
      (B₁ (y,0)).compContinuousLinearMap (A y : X →L[ℝ] Y) = B₀ (y,0))
    (hnd : ∀ y : E, (y,(0:N)) ∈ O₀ → markedTwoLeftNondegenerate (B₀ (y,0))) :
    ∃ e : OpenPartialHomeomorph X Y,
      let δ := markedTwoDifference e B₀ B₁
      let α := markedRadialPrimitive δ
      let F := markedRelativeMoserVector B₀ δ α
      let Fb := markedRelativeMoserVector (markedReversePencilBase B₀ δ) (-δ) (-α)
      ∃ r : ℝ,
        MarkedSpatialSmallWindow F (markedPencilLocus B₀ δ (markedRadialCore e.source)) (x,0) r ∧
        MarkedSpatialSmallWindow Fb
          (markedPencilLocus (markedReversePencilBase B₀ δ) (-δ) (markedRadialCore e.source))
          (x,0) r ∧
        ∃ (Φ : OpenPartialHomeomorph X X) (d : OpenPartialHomeomorph X Y),
          (e : X → Y) = markedAffineJet A ∧ d.source ⊆ O₀ ∧ d.target ⊆ O₁ ∧
          MarkedSignedTimeOneNativeSmooth RR F Fb (markedInvariantCurveEntry RR (x,0) r) (x,0) Φ ∧
          MarkedSmoothAffineSymplecticComparison RR RR' A B₀ B₁ e Φ x d := by
  obtain ⟨e,hxe,_,he,hES,hET,heC,heCi,hI,_,heq,_⟩ :=
    exists_markedAffine_equivariant_open_realization ρ η η' A hU hA hTang
      hρ hη hCov hx hFix hO₀ hO₁ hx₀ hx₁
  have hS₀ : e.source ⊆ O₀ := fun _ h => (hES h).2
  have hB₀ := h₀.mono hS₀
  have hB₁ := h₁.mono hET
  have hclose₀ (p : X) (hp : p ∈ e.source) := hc₀ p (hS₀ hp)
  have hclose₁ (p : Y) (hp : p ∈ e.target) := hc₁ p (hET hp)
  have hInv₀ (g : G) (p : X) (hp : p ∈ e.source) := hi₀ g p (hS₀ hp)
  have hInv₁ (g : G) (p : Y) (hp : p ∈ e.target) := hi₁ g p (hET hp)
  have hMark (y : E) (hy : (y,(0:N)) ∈ e.source) :
      ContDiffAt ℝ ∞ (fun z => (A z : X →L[ℝ] Y)) y ∧
      (∀ u : E, A y (u,0) = (u,0)) ∧
      (B₁ (y,0)).compContinuousLinearMap (A y : X →L[ℝ] Y) = B₀ (y,0) := by
    have hyU : y ∈ U := (hES hy).1
    have hy₁ := e.map_source hy
    rw [he,markedAffineJet_onZero] at hy₁
    exact ⟨(hA y hyU).contDiffAt (hU.mem_nhds hyU),hTang y hyU,
      hPair y hyU (hS₀ hy) (hET hy₁)⟩
  let δ := markedTwoDifference e B₀ B₁
  let α := markedRadialPrimitive δ
  have hM : MarkedActualMoserPencilData ρ η e.source B₀ δ α :=
    actual_affine_window_smooth_relative_moser_pencil ρ η η' A e he heC hI heq B₀ B₁
      hB₀ hB₁ hclose₀ hclose₁ hInv₀ hInv₁ hMark (fun y hy => hnd y (hS₀ hy))
  obtain ⟨hOpen,_,hα,hExact,_⟩ :=
    actual_affine_window_invariant_relative_primitive ρ η η' A e he heC hI heq B₀ B₁
      hB₀ hB₁ hclose₀ hclose₁ hInv₀ hInv₁ hMark
  have hαAt (q : X) (hq : q ∈ markedRadialCore e.source) : DifferentiableAt ℝ α q :=
    ((hα q hq).contDiffAt (hOpen.mem_nhds hq)).differentiableAt (by simp)
  obtain ⟨r,W,Wb,_,_,Φ,H⟩ :=
    exists_actual_marked_signed_time_one_native_smooth_diffeomorph ρ η hρ hη hM hxe hFix
  let d := markedAffineEndpointComposition e Φ
  have Hd := actual_marked_signed_same_window_smooth_comparison ρ η η' A e he heC heCi heq
    (fun y hy => ⟨(hMark y hy).1,(hMark y hy).2.1⟩) (B₁ := B₁) rfl hM hαAt hExact W Φ H
  have hB : markedInvariantCurveEntry RR (x,(0:N)) r ⊆ Metric.ball ((x,0):X) (r/2) :=
    compactLinearInvariantCore_subset RR _
  have hS (p : X) (hp : p ∈ markedInvariantCurveEntry RR (x,(0:N)) r) : p ∈ e.source :=
    markedRadialCore_subset _ (W.initial_in_literal_radial_core (Metric.ball_subset_closedBall (hB hp)))
  have hS' : d.source ⊆ O₀ := by
    rw [Hd.originalComparison.source_eq,H.originalEndpoint.matching.source_eq]
    exact fun p hp => hS₀ (hS p hp.1)
  have hT' : d.target ⊆ O₁ := by
    rw [Hd.originalComparison.target_eq]
    rintro _ ⟨p,hp,rfl⟩
    rw [H.originalEndpoint.matching.target_eq] at hp
    exact hET (e.map_source (hS p hp.1))
  exact ⟨e,r,W,Wb,Φ,d,he,hS',hT',H,Hd⟩

end Cannas.ActualCoisotropicAffine
