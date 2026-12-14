import CannasHarness.Chapter30MarkedActualAssembledOrbitReversal
import CannasHarness.Chapter30MarkedNativeOpenSmoothDiffeomorph

/-! The original nonfixed-orbit closed-clock construction supplies
one specific spatially smooth inverse pair on the exact matching
open parts of its actual invariant core. No trajectory is claimed
to stay in the core at intermediate times. -/

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 650000

noncomputable section
namespace Cannas.ActualCoisotropicAffine
open Set
open scoped ContDiff Manifold Topology

variable {G : Type} [Group G] {E N : Type}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup N] [NormedSpace ℝ N]
  (ρ : G →* E ≃L[ℝ] E) (η : G →* N ≃L[ℝ] N)
local notation "V" => (E × N)
local notation "Two" => (V [⋀^Fin 2]→L[ℝ] ℝ)
local notation "Cov" => (V →L[ℝ] ℝ)
local notation "I" => (Icc (0 : ℝ) 1)
local notation "R" => (splitLinearRepresentation ρ η)
local notation "F(" B "," δ "," α ")" => (markedRelativeMoserVector B δ α)
local notation "Fb(" B "," δ "," α ")" =>
  (markedRelativeMoserVector (markedReversePencilBase B δ) (-δ) (-α))
local notation "S(" O "," B "," δ "," α ")" => (markedActualSignedOrbitCore ρ η O B δ α)

def markedActualSignedOrbitTimeOne
    {O : Set V} {B δ : V → Two} {α : V → Cov}
    (H : MarkedActualSignedOrbitClockAssembly ρ η O B δ α) : OpenPartialHomeomorph V V := by
  have h1 : (1:ℝ) ∈ I := by norm_num
  have hf := H.fixed_clock_smooth ρ η h1
  exact markedAssembledSignedTimeOneHomeomorph (marked_reverse_relative_field_eq B δ α)
    H.coreOpen hf.1.continuousOn hf.2.continuousOn H.actual

structure MarkedActualSignedOrbitTimeOneData
    (O : Set V) (B δ : V → Two) (α : V → Cov) (e : OpenPartialHomeomorph V V) : Prop where
  source_eq : e.source = S(O,B,δ,α) ∩ markedPicardTimeOne F(B,δ,α) ⁻¹' S(O,B,δ,α)
  target_eq : e.target = S(O,B,δ,α) ∩ markedPicardTimeOne Fb(B,δ,α) ⁻¹' S(O,B,δ,α)
  forward_eq : (e : V → V) = markedPicardTimeOne F(B,δ,α)
  inverse_eq : (e.symm : V → V) = markedPicardTimeOne Fb(B,δ,α)
  forwardSmooth : ContDiffOn ℝ ∞ e e.source
  reverseSmooth : ContDiffOn ℝ ∞ e.symm e.target
  forwardWindows : ∀ p ∈ e.source, ∃ (y z : E) (r s : ℝ),
    MarkedActualCenteredSignedWindow O B δ α y r ∧ MarkedActualCenteredSignedWindow O B δ α z s ∧
    p ∈ Metric.ball (y,(0:N)) (r/2) ∧ e p ∈ Metric.ball (z,(0:N)) (s/2) ∧
    EqOn (markedPicardLimit Fb(B,δ,α) (e p)) (markedReverseCurve (markedPicardLimit F(B,δ,α) p)) I
  reverseWindows : ∀ q ∈ e.target, ∃ (y z : E) (r s : ℝ),
    MarkedActualCenteredSignedWindow O B δ α y r ∧ MarkedActualCenteredSignedWindow O B δ α z s ∧
    q ∈ Metric.ball (y,(0:N)) (r/2) ∧ e.symm q ∈ Metric.ball (z,(0:N)) (s/2) ∧
    EqOn (markedPicardLimit F(B,δ,α) (e.symm q)) (markedReverseCurve (markedPicardLimit Fb(B,δ,α) q)) I
  phase : ∀ g : G, MapsTo (R g) e.source e.source ∧ MapsTo (R g) e.target e.target ∧
    (∀ p ∈ e.source, e (R g p) = R g (e p)) ∧
    (∀ q ∈ e.target, e.symm (R g q) = R g (e.symm q))
  marked : ∀ y : E,
    ((y,(0:N)) ∈ e.source ↔ (y,(0:N)) ∈ O) ∧ ((y,(0:N)) ∈ e.target ↔ (y,(0:N)) ∈ O) ∧
    ((y,(0:N)) ∈ O → e (y,0) = (y,0) ∧ e.symm (y,0) = (y,0))
  nativeOpenDiffeomorph : ∃ φ : Diffeomorph 𝓘(ℝ,V) 𝓘(ℝ,V)
      (markedEndpointSourceOpens e) (markedEndpointTargetOpens e) ∞,
    φ.toEquiv = e.toHomeomorphSourceTarget.toEquiv ∧
    (∀ p : markedEndpointSourceOpens e, ((φ p : markedEndpointTargetOpens e) : V) = e p) ∧
    (∀ q : markedEndpointTargetOpens e, ((φ.symm q : markedEndpointSourceOpens e) : V) = e.symm q)

theorem marked_actual_signed_orbit_time_one_data [CompleteSpace E] [CompleteSpace N]
    {O : Set V} {B δ : V → Two} {α : V → Cov}
    (H : MarkedActualSignedOrbitClockAssembly ρ η O B δ α) :
    MarkedActualSignedOrbitTimeOneData ρ η O B δ α (markedActualSignedOrbitTimeOne ρ η H) := by
  let e := markedActualSignedOrbitTimeOne ρ η H
  let S := S(O,B,δ,α)
  let f := markedPicardTimeOne F(B,δ,α)
  let b := markedPicardTimeOne Fb(B,δ,α)
  have h1 : (1:ℝ) ∈ I := by norm_num
  have hRev := marked_reverse_relative_field_eq B δ α
  have hSrc : e.source = S ∩ f ⁻¹' S := rfl
  have hTar : e.target = S ∩ b ⁻¹' S := rfl
  have hF : (e : V → V) = f := rfl
  have hB : (e.symm : V → V) = b := rfl
  have hSubS : e.source ⊆ S := by rw [hSrc]; exact inter_subset_left
  have hSubT : e.target ⊆ S := by rw [hTar]; exact inter_subset_left
  have hFIn (p : V) (hp : p ∈ e.source) : e p ∈ S := hSubT (e.map_source hp)
  have hBIn (q : V) (hq : q ∈ e.target) : e.symm q ∈ S := hSubS (e.map_target hq)
  obtain ⟨hFS,hBS⟩ := H.fixed_clock_smooth ρ η h1
  have hs : ContDiffOn ℝ ∞ e e.source := hFS.mono hSubS
  have ht : ContDiffOn ℝ ∞ e.symm e.target := hBS.mono hSubT
  have hPf (g : G) (p : V) (hp : p ∈ S) : e (R g p) = R g (e p) :=
    (H.equivariant p hp g).1 h1
  have hPb (g : G) (q : V) (hq : q ∈ S) : e.symm (R g q) = R g (e.symm q) :=
    (H.equivariant q hq g).2 h1
  have hPhase (g : G) : MapsTo (R g) e.source e.source ∧ MapsTo (R g) e.target e.target ∧
      (∀ p ∈ e.source, e (R g p) = R g (e p)) ∧
      (∀ q ∈ e.target, e.symm (R g q) = R g (e.symm q)) := by
    refine ⟨?_,?_,fun p hp => hPf g p (hSubS hp),fun q hq => hPb g q (hSubT hq)⟩
    · intro p hp
      rw [hSrc]
      refine ⟨H.coreInvariant g (hSubS hp),?_⟩
      change e (R g p) ∈ S
      rw [hPf g p (hSubS hp)]
      exact H.coreInvariant g (hFIn p hp)
    · intro q hq
      rw [hTar]
      refine ⟨H.coreInvariant g (hSubT hq),?_⟩
      change e.symm (R g q) ∈ S
      rw [hPb g q (hSubT hq)]
      exact H.coreInvariant g (hBIn q hq)
  refine ⟨hSrc,hTar,hF,hB,hs,ht,?_,?_,hPhase,?_,⟨markedOpenNativeSmoothDiffeomorph e hs ht,
    markedOpenNativeSmoothDiffeomorph_toEquiv e hs ht,
    markedOpenNativeSmoothDiffeomorph_forward e hs ht,markedOpenNativeSmoothDiffeomorph_reverse e hs ht⟩⟩
  · intro p hp
    obtain ⟨y,r,W,hpB⟩ := markedActualSignedOrbitCore_subset_union ρ η O B δ α (hSubS hp)
    obtain ⟨z,s,W',hqB⟩ := markedActualSignedOrbitCore_subset_union ρ η O B δ α (hFIn p hp)
    exact ⟨y,z,r,s,W,W',hpB,hqB,marked_orbit_assembled_forward_reversal hRev
      (W.forward.orbit_selected_curve hpB) (W'.reflected.orbit_selected_curve hqB)⟩
  · intro q hq
    obtain ⟨y,r,W,hqB⟩ := markedActualSignedOrbitCore_subset_union ρ η O B δ α (hSubT hq)
    obtain ⟨z,s,W',hpB⟩ := markedActualSignedOrbitCore_subset_union ρ η O B δ α (hBIn q hq)
    exact ⟨y,z,r,s,W,W',hqB,hpB,marked_orbit_assembled_backwards_reversal hRev
      (W.reflected.orbit_selected_curve hqB) (W'.forward.orbit_selected_curve hpB)⟩
  · intro y
    let p : V := (y,0)
    have hF₀ (hp : p ∈ O) : e p = p ∧ e.symm p = p := H.markedStationary y hp 1 h1
    have hS₀ (hp : p ∈ O) : p ∈ e.source := by
      have hin := (H.markIff y).2 hp
      rw [hSrc]
      refine ⟨hin,?_⟩
      change e p ∈ S
      rw [(hF₀ hp).1]
      exact hin
    have hT₀ (hp : p ∈ O) : p ∈ e.target := by
      have hin := (H.markIff y).2 hp
      rw [hTar]
      refine ⟨hin,?_⟩
      change e.symm p ∈ S
      rw [(hF₀ hp).2]
      exact hin
    exact ⟨⟨fun hp => (H.markIff y).1 (hSubS hp),hS₀⟩,
      ⟨fun hp => (H.markIff y).1 (hSubT hp),hT₀⟩,hF₀⟩

variable [TopologicalSpace G] [CompactSpace G] [CompleteSpace E] [CompleteSpace N]

/-- No fixed-center, common radius, intermediate-time preservation
of the core, new form transport, or general neighborhood theorem. -/
theorem actual_marked_nonfixed_orbit_native_time_one
    (hρ : Continuous (fun q : G × E => ρ q.1 q.2))
    (hη : Continuous (fun q : G × N => η q.1 q.2))
    {O : Set V} {B δ : V → Two} {α : V → Cov}
    (h : MarkedActualMoserPencilData ρ η O B δ α) :
    let H := actual_marked_signed_orbit_clock_assembly ρ η hρ hη h
    MarkedActualSignedOrbitTimeOneData ρ η O B δ α (markedActualSignedOrbitTimeOne ρ η H) :=
  marked_actual_signed_orbit_time_one_data ρ η _

end Cannas.ActualCoisotropicAffine
