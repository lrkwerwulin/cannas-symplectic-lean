import CannasHarness.Chapter30MarkedNonfixedOrbitEndpointTransport
import CannasHarness.Chapter30MarkedEndpointFixedMarkJet

/-! At any actual original marked point, use a real local W/Wb for
the orbit-assembled endpoint. The field and its spatial derivative
vanish there throughout the exact closed clock in both signs. -/

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 520000

noncomputable section
namespace Cannas.ActualCoisotropicAffine
open Set

variable {G : Type} [Group G] {E N : Type}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup N] [NormedSpace ℝ N]
  (ρ : G →* E ≃L[ℝ] E) (η : G →* N ≃L[ℝ] N)
local notation "X" => (E × N)
local notation "Two" => (X [⋀^Fin 2]→L[ℝ] ℝ)
local notation "Cov" => (X →L[ℝ] ℝ)
local notation "I" => (Icc (0 : ℝ) 1)
local notation "K" => (Icc (-1 : ℝ) 2)
local notation "IdX" => (ContinuousLinearMap.id ℝ X)

theorem MarkedNonfixedOrbitEndpointSignedTransport.normal_zero_iff
    {O : Set X} {B δ : X → Two} {α : X → Cov} {Φ : OpenPartialHomeomorph X X}
    (T : MarkedNonfixedOrbitEndpointSignedTransport ρ η O B δ α Φ) {p : X} (hp : p ∈ Φ.source) :
    (Φ p).2 = 0 ↔ p.2 = 0 := by
  constructor
  · intro h
    have he : ((Φ p).1,(0:N)) = Φ p := Prod.ext rfl h.symm
    have hM : ((Φ p).1,(0:N)) ∈ O := by
      rw [he]
      exact markedRadialCore_subset O (T.targetInRadialCore (Φ.map_source hp))
    have hBack := ((T.endpoint.marked (Φ p).1).2.2 hM).2
    rw [he,Φ.left_inv hp] at hBack
    exact (congrArg Prod.snd hBack).trans h
  · intro h
    have he : (p.1,(0:N)) = p := Prod.ext rfl h.symm
    have hM : (p.1,(0:N)) ∈ O := by
      rw [he]
      exact markedRadialCore_subset O (T.sourceInRadialCore hp)
    have hF := ((T.endpoint.marked p.1).2.2 hM).1
    rw [he] at hF
    rwa [hF]

theorem MarkedNonfixedOrbitEndpointSignedTransport.marked_endpoint_identity_jets
    [CompleteSpace E] [CompleteSpace N]
    {O : Set X} {B δ : X → Two} {α : X → Cov} {Φ : OpenPartialHomeomorph X X}
    (T : MarkedNonfixedOrbitEndpointSignedTransport ρ η O B δ α Φ)
    (hM : MarkedActualMoserPencilData ρ η O B δ α) {y : E} (hy : (y,(0:N)) ∈ O) :
    HasFDerivAt Φ IdX (y,0) ∧ HasFDerivAt Φ.symm IdX (y,0) := by
  let p : X := (y,0)
  let F := markedRelativeMoserVector B δ α
  let Fb := markedRelativeMoserVector (markedReversePencilBase B δ) (-δ) (-α)
  have hp : p ∈ Φ.source := (T.endpoint.marked y).1.2 hy
  obtain ⟨_,_,_,_,W,_,hpB,_,_⟩ := T.endpoint.forwardWindows p hp
  have hSub : I ⊆ K := Icc_subset_Icc (by norm_num) (by norm_num)
  have hF₀ (t : ℝ) (_ : t ∈ I) : F (p,t) = 0 := (hM.markJet y t hy).1
  have hD₀ (t : ℝ) (_ : t ∈ I) : markedSpatialVariation F (p,t) = 0 := by
    have hD : HasFDerivAt F (0 : X × ℝ →L[ℝ] X) (p,t) := (hM.markJet y t hy).2
    rw [markedSpatialVariation,hD.fderiv,ContinuousLinearMap.zero_comp]
  have hFb₀ (t : ℝ) (_ : t ∈ I) : Fb (p,t) = 0 := by
    change markedRelativeMoserVector (markedReversePencilBase B δ) (-δ) (-α) (p,t) = 0
    have hf : markedRelativeMoserVector B δ α (p,1-t) = 0 := (hM.markJet y (1-t) hy).1
    rw [marked_reverse_relative_field_at_clock,hf,neg_zero]
  have hDb₀ (t : ℝ) (ht : t ∈ I) : markedSpatialVariation Fb (p,t) = 0 := by
    have htt := markedClockReverse_mem ht
    have hDom : (p,1-t) ∈ markedPencilLocus B δ (markedRadialCore O) :=
      hM.commonClock ⟨(hM.commonMark y).2 hy,hSub htt⟩
    change markedSpatialVariation
      (markedRelativeMoserVector (markedReversePencilBase B δ) (-δ) (-α)) (p,t) = 0
    have hf : markedSpatialVariation (markedRelativeMoserVector B δ α) (p,1-t) = 0 := hD₀ (1-t) htt
    rw [marked_reverse_relative_field_eq,
      marked_reverse_spatial_variation_at hM.jointOpen hM.fieldSmooth (z := (p,t)) hDom,hf,neg_zero]
  constructor
  · rw [T.endpoint.forward_eq]
    exact (W.forward.fixed_time_one_first_jet hpB hF₀ hD₀).2
  · rw [T.endpoint.inverse_eq]
    exact (W.reflected.fixed_time_one_first_jet hpB hFb₀ hDb₀).2

end Cannas.ActualCoisotropicAffine
