import CannasHarness.Chapter30MarkedNonfixedOrbitTimeOne
import CannasHarness.Chapter30MarkedSameWindowSmoothComparison

/-! Transport the signed pencil along the actual nonfixed-orbit
terminal map. Each initial point is treated in its own genuine
window. No existence assertion or invariance of the clock's
initial open set is used as a transport premise. -/

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 600000

noncomputable section
namespace Cannas.ActualCoisotropicAffine
open Set
open scoped ContDiff Manifold Topology

variable {G : Type} [Group G] {E N : Type}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup N] [NormedSpace ℝ N]
  (ρ : G →* E ≃L[ℝ] E) (η : G →* N ≃L[ℝ] N)
local notation "X" => (E × N)
local notation "Two" => (X [⋀^Fin 2]→L[ℝ] ℝ)
local notation "Cov" => (X →L[ℝ] ℝ)
local notation "I" => (Icc (0 : ℝ) 1)
local notation "K" => (Icc (-1 : ℝ) 2)

def markedSignedOrbitEndpointForm (B δ : X → Two) (p : X) : Two :=
  markedAffinePencil B δ (p,1)

theorem marked_signed_orbit_endpoint_form_add (B δ : X → Two) (p : X) :
    markedSignedOrbitEndpointForm B δ p = B p + δ p := by
  simp [markedSignedOrbitEndpointForm,markedAffinePencil]

structure MarkedNonfixedOrbitEndpointSignedTransport
    (O : Set X) (B δ : X → Two) (α : X → Cov) (Φ : OpenPartialHomeomorph X X) : Prop where
  endpoint : MarkedActualSignedOrbitTimeOneData ρ η O B δ α Φ
  sourceInRadialCore : Φ.source ⊆ markedRadialCore O
  targetInRadialCore : Φ.target ⊆ markedRadialCore O
  sourceFormSmooth : ContDiffOn ℝ ∞ B Φ.source
  targetFormSmooth : ContDiffOn ℝ ∞ (markedSignedOrbitEndpointForm B δ) Φ.target
  sourceFormClosed : ∀ p ∈ Φ.source, markedExteriorTwo B p = 0
  targetFormClosed : ∀ q ∈ Φ.target, markedExteriorTwo (markedSignedOrbitEndpointForm B δ) q = 0
  sourceFormNondegenerate : ∀ p ∈ Φ.source, markedTwoLeftNondegenerate (B p)
  targetFormNondegenerate : ∀ q ∈ Φ.target, markedTwoLeftNondegenerate (markedSignedOrbitEndpointForm B δ q)
  forwardPullback : EqOn (markedTwoPullback Φ (markedSignedOrbitEndpointForm B δ)) B Φ.source
  reversePullback : EqOn (markedTwoPullback Φ.symm B) (markedSignedOrbitEndpointForm B δ) Φ.target

variable [CompleteSpace E] [CompleteSpace N]

/-- The corrected Moser pullback uses the actual chosen path and
its exact native spatial derivative in the window belonging to
this particular source point. Only the matching endpoint domains
are used to obtain the smooth inverse and its pullback. -/
theorem actual_marked_nonfixed_orbit_signed_endpoint_transport
    {O : Set X} {B δ : X → Two} {α : X → Cov}
    (H : MarkedActualSignedOrbitClockAssembly ρ η O B δ α)
    (hM : MarkedActualMoserPencilData ρ η O B δ α)
    (hα : ∀ p ∈ markedRadialCore O, DifferentiableAt ℝ α p)
    (hExt : ∀ p ∈ markedRadialCore O, markedExteriorOne α p = δ p) :
    MarkedNonfixedOrbitEndpointSignedTransport ρ η O B δ α (markedActualSignedOrbitTimeOne ρ η H) := by
  let Φ := markedActualSignedOrbitTimeOne ρ η H
  let S := markedActualSignedOrbitCore ρ η O B δ α
  let D := markedPencilLocus B δ (markedRadialCore O)
  let Ω := markedSignedOrbitEndpointForm B δ
  have T := marked_actual_signed_orbit_time_one_data ρ η H
  have hSrc : Φ.source ⊆ S := by rw [T.source_eq]; exact inter_subset_left
  have hTar : Φ.target ⊆ S := by rw [T.target_eq]; exact inter_subset_left
  have hSrcD (p : X) (hp : p ∈ Φ.source) : (p,(0:ℝ)) ∈ D :=
    H.coreInOriginalBuffer (hSrc hp) 0 (by norm_num)
  have hTarD (q : X) (hq : q ∈ Φ.target) : (q,(1:ℝ)) ∈ D :=
    H.coreInOriginalBuffer (hTar hq) 1 (by norm_num)
  have hS₀ : Φ.source ⊆ markedRadialCore O := fun p hp => (hSrcD p hp).1.1
  have hS₁ : Φ.target ⊆ markedRadialCore O := fun q hq => (hTarD q hq).1.1
  have hzero : (fun p : X => markedAffinePencil B δ (p,0)) = B :=
    funext (markedAffinePencil_zero B δ)
  have hSmoothB : ContDiffOn ℝ ∞ B Φ.source := by
    rw [← hzero]
    have hC : ContDiff ℝ ∞ (fun p : X => (p,(0:ℝ))) := contDiff_id.prodMk contDiff_const
    exact hM.pencilSmooth.comp hC.contDiffOn hSrcD
  have hSmoothΩ : ContDiffOn ℝ ∞ Ω Φ.target := by
    have hC : ContDiff ℝ ∞ (fun q : X => (q,(1:ℝ))) := contDiff_id.prodMk contDiff_const
    exact hM.pencilSmooth.comp hC.contDiffOn hTarD
  have hClosedB (p : X) (hp : p ∈ Φ.source) : markedExteriorTwo B p = 0 := by
    have h := hM.pencilClosed p 0 (hSrcD p hp)
    rwa [hzero] at h
  have hClosedΩ (q : X) (hq : q ∈ Φ.target) : markedExteriorTwo Ω q = 0 :=
    hM.pencilClosed q 1 (hTarD q hq)
  have hN (p : X) (hp : p ∈ Φ.source) : markedTwoLeftNondegenerate (B p) := by
    have hInv : (markedTwoContract (markedAffinePencil B δ (p,0))).IsInvertible := (hSrcD p hp).2
    rw [markedAffinePencil_zero] at hInv
    intro u hu
    apply hInv.injective
    rw [map_zero]
    apply ContinuousLinearMap.ext
    intro v
    rw [markedTwoContract_apply,zero_apply]
    exact hu v
  have hF : EqOn (markedTwoPullback Φ Ω) B Φ.source := by
    intro p hp
    obtain ⟨_,_,_,_,W,_,hpW,_,_⟩ := T.forwardWindows p hp
    have h1 : (1:ℝ) ∈ I := by norm_num
    rw [T.forward_eq]
    exact marked_selected_pencil_actual_pullback ρ η hM W.forward hpW hα hExt h1
  obtain ⟨hBack,hNT⟩ := marked_smooth_comparison_inverse_form Φ B Ω T.forwardSmooth T.reverseSmooth hF hN
  exact ⟨T,hS₀,hS₁,hSmoothB,hSmoothΩ,hClosedB,hClosedΩ,hN,hNT,hF,hBack⟩

end Cannas.ActualCoisotropicAffine
