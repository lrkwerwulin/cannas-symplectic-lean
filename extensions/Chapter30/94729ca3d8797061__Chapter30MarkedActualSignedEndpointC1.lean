import CannasHarness.Chapter30MarkedEndpointFixedMarkJet

/-! Same-radius actual signed local time-one C¹ diffeomorphism.
Both endpoint maps of the literal forward/reverse Picard curves,
on the true matching source and target, have the proven native
regularity. The full marked slice in this original entry is fixed
to first order. Symplectic transport is not part of this statement. -/

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 530000

noncomputable section
namespace Cannas.ActualCoisotropicAffine
open Set
open scoped ContDiff Manifold Topology

variable {G : Type} [Group G] {E N : Type}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  [NormedAddCommGroup N] [NormedSpace ℝ N] [CompleteSpace N]
local notation "V" => (E × N)
local notation "Two" => (V [⋀^Fin 2]→L[ℝ] ℝ)
local notation "Cov" => (V →L[ℝ] ℝ)
local notation "I" => (Icc (0 : ℝ) 1)
local notation "K" => (Icc (-1 : ℝ) 2)
local notation "IdV" => (ContinuousLinearMap.id ℝ V)

structure MarkedSignedTimeOneNativeC1 (R : G →* V ≃L[ℝ] V)
    (F Fback : V × ℝ → V) (S : Set V) (c : V) (e : OpenPartialHomeomorph V V) : Prop where
  matching : MarkedSignedTimeOneHomeomorph R F Fback S c e
  forwardC1 : ContDiffOn ℝ 1 e e.source
  reverseC1 : ContDiffOn ℝ 1 e.symm e.target
  nativeOpenDiffeomorph : ∃ φ : Diffeomorph 𝓘(ℝ,V) 𝓘(ℝ,V)
      (markedEndpointSourceOpens e) (markedEndpointTargetOpens e) 1,
    (∀ p : markedEndpointSourceOpens e, ((φ p : markedEndpointTargetOpens e) : V) = e p) ∧
    (∀ q : markedEndpointTargetOpens e, ((φ.symm q : markedEndpointSourceOpens e) : V) = e.symm q)
  forwardDerivative : ∀ p ∈ e.source,
    HasFDerivAt e (markedSelectedVariationalOperator F p 1) p
  reverseDerivative : ∀ q ∈ e.target,
    HasFDerivAt e.symm (markedSelectedVariationalOperator Fback q 1) q
  pairedInverseDerivative : ∀ p ∈ e.source,
    let L := markedSelectedVariationalOperator F p 1
    let J := markedSelectedVariationalOperator Fback (e p) 1
    J.comp L = IdV ∧ L.comp J = IdV
  markedInEntry : ∀ y : E, (y,(0:N)) ∈ S →
    let p : V := (y,0)
    p ∈ e.source ∧ p ∈ e.target ∧ e p = p ∧ e.symm p = p ∧
      HasFDerivAt e IdV p ∧ HasFDerivAt e.symm IdV p

variable [TopologicalSpace G] [CompactSpace G]
  (ρ : G →* E ≃L[ℝ] E) (η : G →* N ≃L[ℝ] N)
local notation "RR" => (splitLinearRepresentation ρ η)

/-- Actual local time-one C¹ diffeomorphism, with the exact signed
reverse pencil and one common small radius and spatial-derivative
cap on both fields. Both marked derivatives and the paired
off-mark inverse derivatives are actual native identities. -/
theorem exists_actual_marked_signed_time_one_native_C1_diffeomorph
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
      ∃ e : OpenPartialHomeomorph V V,
        MarkedSignedTimeOneNativeC1 RR F Fb (markedInvariantCurveEntry RR c r) c e := by
  let c : V := (x,0)
  let F := markedRelativeMoserVector B δ α
  let D := markedPencilLocus B δ (markedRadialCore O)
  let Fb := markedRelativeMoserVector (markedReversePencilBase B δ) (-δ) (-α)
  let Db := markedPencilLocus (markedReversePencilBase B δ) (-δ) (markedRadialCore O)
  obtain ⟨r,W,hBuffer,hOpen,hCenter,hJoint,hPhase⟩ :=
    exists_actual_marked_closed_clock_joint_C1 ρ η hρ hη h hx hFix
  let S := markedInvariantCurveEntry RR c r
  have hBall : S ⊆ Metric.ball c (r/2) := compactLinearInvariantCore_subset RR _
  have hBound := hBall.trans Metric.ball_subset_closedBall
  have Wb : MarkedSpatialSmallWindow Fb Db c r := marked_actual_reflected_spatial_window W
  have hbBuffer : Metric.closedBall c r ×ˢ K ⊆ Db := marked_actual_reverse_picard_buffer hBuffer
  let e := markedPicardEndpointHomeomorph W.picard hOpen hBall
  have hRev : Fb = markedReverseClockField F := marked_reverse_relative_field_eq B δ α
  have hFa : (e : V → V) = markedPicardTimeOne F := rfl
  have hBa : (e.symm : V → V) = markedPicardTimeOne Fb :=
    (show (e.symm : V → V) = markedPicardTimeOne (markedReverseClockField F) from rfl).trans
      (congrArg markedPicardTimeOne hRev.symm)
  have hSrc : e.source = S ∩ markedPicardTimeOne F ⁻¹' S := rfl
  have hTar : e.target = S ∩ markedPicardTimeOne Fb ⁻¹' S :=
    (show e.target = S ∩ markedPicardTimeOne (markedReverseClockField F) ⁻¹' S from rfl).trans
      (congrArg (fun f : V × ℝ → V => S ∩ markedPicardTimeOne f ⁻¹' S) hRev.symm)
  have hSub : e.source ⊆ S := by rw [hSrc]; exact inter_subset_left
  have hSubb : e.target ⊆ S := by rw [hTar]; exact inter_subset_left
  have hF1 : ContDiffOn ℝ 1 e e.source := by
    rw [hFa]
    exact hJoint.time_one_contDiffOn.mono hSub
  have hB1 : ContDiffOn ℝ 1 e.symm e.target := by
    rw [hBa]
    exact (Wb.selected_joint_C1_on_open_entry hOpen hBound).time_one_contDiffOn.mono hSubb
  have h1 : (1:ℝ) ∈ I := by norm_num
  have hFD (p : V) (hp : p ∈ e.source) : HasFDerivAt e (markedSelectedVariationalOperator F p 1) p := by
    rw [hFa]
    exact W.selected_hasFDerivAt (hBall (hSub hp)) h1
  have hBD (q : V) (hq : q ∈ e.target) :
      HasFDerivAt e.symm (markedSelectedVariationalOperator Fb q 1) q := by
    rw [hBa]
    exact Wb.selected_hasFDerivAt (hBall (hSubb hq)) h1
  have hMarks (y : E) (hy : (y,(0:N)) ∈ S) :
      let p : V := (y,0)
      p ∈ e.source ∧ p ∈ e.target ∧ e p = p ∧ e.symm p = p ∧
        HasFDerivAt e IdV p ∧ HasFDerivAt e.symm IdV p := by
    let p : V := (y,0)
    have hFull : p ∈ Metric.closedBall c r :=
      Metric.closedBall_subset_closedBall (by linarith only [W.picard.radiusPos]) (hBound hy)
    have hDom (t : ℝ) (ht : t ∈ I) : (p,t) ∈ D := W.picard.domain ⟨hFull,ht⟩
    have hO : p ∈ O := markedRadialCore_subset O (hDom 1 h1).1.1
    have hF0 (t : ℝ) (_ : t ∈ I) : F (p,t) = 0 := (h.markJet y t hO).1
    have hA (t : ℝ) (_ : t ∈ I) : markedSpatialVariation F (p,t) = 0 := by
      have hA0 : HasFDerivAt F (0 : V × ℝ →L[ℝ] V) (p,t) := (h.markJet y t hO).2
      rw [markedSpatialVariation,hA0.fderiv,ContinuousLinearMap.zero_comp]
    have hb0 (t : ℝ) (ht : t ∈ I) : Fb (p,t) = 0 := by
      rw [hRev]
      change -F (p,1-t) = 0
      rw [hF0 (1-t) (markedClockReverse_mem ht),neg_zero]
    have hAb (t : ℝ) (ht : t ∈ I) : markedSpatialVariation Fb (p,t) = 0 := by
      rw [hRev,marked_reverse_spatial_variation_at W.domainOpen W.fieldSmooth (z := (p,t))
        (hDom (1-t) (markedClockReverse_mem ht)),hA (1-t) (markedClockReverse_mem ht),neg_zero]
    have hf := W.fixed_time_one_first_jet (hBall hy) hF0 hA
    have hb := Wb.fixed_time_one_first_jet (hBall hy) hb0 hAb
    have hfEq : markedPicardTimeOne F p = p := hf.1
    have hbEq : markedPicardTimeOne Fb p = p := hb.1
    have hpS : p ∈ e.source := by
      rw [hSrc]
      refine ⟨hy,?_⟩
      change markedPicardTimeOne F p ∈ S
      rw [hfEq]
      exact hy
    have hpT : p ∈ e.target := by
      rw [hTar]
      refine ⟨hy,?_⟩
      change markedPicardTimeOne Fb p ∈ S
      rw [hbEq]
      exact hy
    refine ⟨hpS,hpT,?_,?_,?_,?_⟩
    · rw [hFa]
      exact hfEq
    · rw [hBa]
      exact hbEq
    · rw [hFa]
      exact hf.2
    · rw [hBa]
      exact hb.2
  have hm := hMarks x hCenter
  have hGr : ∀ g : G, MapsTo (RR g) S S := fun g => compactLinearInvariantCore_mapsTo RR _ g
  have hPF (p : V) (hp : p ∈ S) (g : G) :
      markedPicardTimeOne F (RR g p) = RR g (markedPicardTimeOne F p) := hPhase p hp g 1 h1
  have hT : MarkedSignedTimeOneHomeomorph RR F Fb S c e :=
    ⟨hSrc,hTar,hFa,hBa,hm.1,hm.2.1,hm.2.2.1,hm.2.2.2.1,
      marked_picard_endpoint_homeomorph_phase W.picard hOpen hBall RR hGr hPF,
      marked_picard_endpoint_homeomorph_two_sided W.picard hOpen hBall⟩
  exact ⟨r,W,Wb,hBuffer,hbBuffer,e,⟨hT,hF1,hB1,
    ⟨markedEndpointNativeC1Diffeomorph e hF1 hB1,
      markedEndpointNativeC1Diffeomorph_forward e hF1 hB1,
      markedEndpointNativeC1Diffeomorph_reverse e hF1 hB1⟩,
    hFD,hBD,fun p hp => marked_endpoint_inverse_derivative_at e hp
      (hFD p hp) (hBD (e p) (e.map_source hp)),hMarks⟩⟩

end Cannas.ActualCoisotropicAffine
