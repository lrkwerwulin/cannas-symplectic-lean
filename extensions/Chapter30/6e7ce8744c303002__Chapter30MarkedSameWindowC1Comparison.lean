import CannasHarness.Chapter30MarkedComparisonPhaseAndZero
import CannasHarness.Chapter30MarkedActualAffineSignedTransport

/-! Join the actual C¹ signed endpoint and actual form transport
on the identical small window. The composed local comparison
keeps precisely the true matching opens, phase action, zero
locus in both directions, and the prescribed marked first jet. -/

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 650000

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

structure MarkedC1AffineSymplecticComparison
    (R : G →* X ≃L[ℝ] X) (R' : G →* Y ≃L[ℝ] Y)
    (A : E → X ≃L[ℝ] Y) (B₀ : X → Two) (B₁ : Y → Two')
    (e : OpenPartialHomeomorph X Y) (Φ : OpenPartialHomeomorph X X) (x : E)
    (d : OpenPartialHomeomorph X Y) : Prop where
  source_eq : d.source = Φ.source
  target_eq : d.target = e '' Φ.target
  forward_eq : (d : X → Y) = e ∘ Φ
  inverse_eq : (d.symm : Y → X) = Φ.symm ∘ e.symm
  centerSource : (x,(0:N)) ∈ d.source
  centerTarget : (x,(0:N')) ∈ d.target
  forwardC1 : ContDiffOn ℝ 1 d d.source
  inverseC1 : ContDiffOn ℝ 1 d.symm d.target
  nativeOpenDiffeomorph : ∃ ψ : Diffeomorph 𝓘(ℝ,X) 𝓘(ℝ,Y)
      (markedComparisonSourceOpens d) (markedComparisonTargetOpens d) 1,
    (∀ p : markedComparisonSourceOpens d, ((ψ p : markedComparisonTargetOpens d) : Y) = d p) ∧
    (∀ q : markedComparisonTargetOpens d, ((ψ.symm q : markedComparisonSourceOpens d) : X) = d.symm q)
  actualPullback : EqOn (markedTwoPullback d B₁) B₀ d.source
  phase : ∀ g : G, MapsTo (R g) d.source d.source ∧ MapsTo (R' g) d.target d.target ∧
    (∀ p ∈ d.source, d (R g p) = R' g (d p)) ∧
    (∀ q ∈ d.target, d.symm (R' g q) = R g (d.symm q))
  markIff : ∀ p ∈ d.source, (d p).2 = 0 ↔ p.2 = 0
  markedForward : ∀ y : E, (y,(0:N)) ∈ d.source →
    d (y,0) = (y,0) ∧ HasFDerivAt d (A y : X →L[ℝ] Y) (y,0)
  markedReverse : ∀ y : E, (y,(0:N')) ∈ d.target → d.symm (y,0) = (y,0)

variable (ρ : G →* E ≃L[ℝ] E) (η : G →* N ≃L[ℝ] N) (η' : G →* N' ≃L[ℝ] N')
local notation "RR" => (splitLinearRepresentation ρ η)
local notation "RR'" => (splitLinearRepresentation ρ η')

/-- There is a single small W throughout. The Φ witness is the
exact forward/reverse signed endpoint with that radius, and the
genuine selected-pullback theorem is applied to this particular W. -/
theorem actual_marked_signed_same_window_C1_comparison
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
    (H : MarkedSignedTimeOneNativeC1 RR
      (markedRelativeMoserVector B₀ δ α)
      (markedRelativeMoserVector (markedReversePencilBase B₀ δ) (-δ) (-α))
      (markedInvariantCurveEntry RR (x,0) r) (x,0) Φ) :
    MarkedC1AffineSymplecticComparison RR RR' A B₀ B₁ e Φ x (markedAffineEndpointComposition e Φ) := by
  let F := markedRelativeMoserVector B₀ δ α
  let S := markedInvariantCurveEntry RR (x,(0:N)) r
  let d := markedAffineEndpointComposition e Φ
  have hB : S ⊆ Metric.ball ((x,0):X) (r/2) := compactLinearInvariantCore_subset RR _
  have hU : Φ.source ⊆ S := by rw [H.matching.source_eq]; exact inter_subset_left
  have hV : Φ.target ⊆ S := by rw [H.matching.target_eq]; exact inter_subset_left
  have hCore (p : X) (hp : p ∈ S) : p ∈ markedRadialCore e.source :=
    W.initial_in_literal_radial_core (Metric.ball_subset_closedBall (hB hp))
  have hT : Φ.target ⊆ e.source := fun p hp => markedRadialCore_subset _ (hCore p (hV hp))
  obtain ⟨hSrc,hTar⟩ := marked_affine_endpoint_domains e Φ hT
  have hD : (d : X → Y) = e ∘ Φ := marked_affine_endpoint_forward_value e Φ
  have hI : (d.symm : Y → X) = Φ.symm ∘ e.symm := marked_affine_endpoint_inverse_value e Φ
  obtain ⟨hC,hCi⟩ := marked_affine_endpoint_C1 e Φ hT
    (heC.of_le (by simp)) (heI.of_le (by simp)) H.forwardC1 H.reverseC1
  have hPhase := marked_affine_endpoint_phase RR RR' e Φ hT
    (fun g => (H.matching.phase g).1) (fun g => (H.matching.phase g).2.2.1) heq
  have hPull : EqOn (markedTwoPullback d B₁) B₀ d.source := by
    intro p hp
    have hp' : p ∈ Φ.source := hSrc ▸ hp
    have h1 : (1:ℝ) ∈ Icc (0:ℝ) 1 := by norm_num
    have h0 := marked_selected_pencil_actual_pullback ρ η hM W (hB (hU hp')) hα hExt h1
    have he1 : (fun q => markedAffinePencil B₀ δ (q,1)) = markedTwoPullback e B₁ := by
      funext q
      rw [hδ]
      exact markedAffinePencil_one_pullback e B₀ B₁ q
    change markedTwoPullback (markedPicardTimeOne F) (fun q => markedAffinePencil B₀ δ (q,1)) p =
      B₀ p at h0
    rw [← H.matching.forward_eq,he1] at h0
    have hΦd : DifferentiableAt ℝ Φ p := (H.forwardDerivative p hp').differentiableAt
    have hq : Φ p ∈ e.source := hT (Φ.map_source hp')
    have hed : DifferentiableAt ℝ e (Φ p) :=
      ((heC (Φ p) hq).contDiffAt (e.open_source.mem_nhds hq)).differentiableAt (by simp)
    rw [hD]
    exact (marked_two_pullback_comp_at hΦd hed B₁).trans h0
  have hΦzero (p : X) (hp : p ∈ Φ.source) : (Φ p).2 = 0 ↔ p.2 = 0 := by
    constructor
    · intro h
      have hh : ((Φ p).1,(0:N)) = Φ p := Prod.ext rfl h.symm
      have hm : ((Φ p).1,(0:N)) ∈ S := hh.symm ▸ (hV (Φ.map_source hp))
      have hQi := (H.markedInEntry (Φ p).1 hm).2.2.2.1
      rw [hh,Φ.left_inv hp] at hQi
      exact (congrArg Prod.snd hQi).trans h
    · intro h
      have hh : (p.1,(0:N)) = p := Prod.ext rfl h.symm
      have hm : (p.1,(0:N)) ∈ S := hh.symm ▸ (hU hp)
      have hQ := (H.markedInEntry p.1 hm).2.2.1
      rw [hh] at hQ
      rwa [hQ]
  have hZero (p : X) (hp : p ∈ d.source) : (d p).2 = 0 ↔ p.2 = 0 := by
    have hp' : p ∈ Φ.source := hSrc ▸ hp
    have hq := marked_radial_core_contains_marked_base (hCore (Φ p) (hV (Φ.map_source hp')))
    change (e (Φ p)).2 = 0 ↔ p.2 = 0
    rw [he]
    exact (marked_affine_jet_normal_zero_iff A (Φ p) (hMark (Φ p).1 hq).2).trans (hΦzero p hp')
  have hMarkF (y : E) (hy : (y,(0:N)) ∈ d.source) :
      d (y,0) = (y,0) ∧ HasFDerivAt d (A y : X →L[ℝ] Y) (y,0) := by
    let p : X := (y,0)
    have hp : p ∈ Φ.source := hSrc ▸ hy
    have hS : p ∈ S := hU hp
    have hyO : p ∈ e.source := markedRadialCore_subset _ (hCore p hS)
    obtain ⟨_,_,hf,_,hfD,_⟩ := H.markedInEntry y hS
    have hef : e p = (y,(0:N')) := by rw [he]; exact markedAffineJet_onZero A y
    have heD : HasFDerivAt e (A y : X →L[ℝ] Y) p := by
      rw [he]
      exact markedAffineJet_hasFDerivAt_zero A y (hMark y hyO).1 (hMark y hyO).2
    have hf' : Φ p = p := hf
    have hed : HasFDerivAt e (A y : X →L[ℝ] Y) (Φ p) := by
      rw [hf']
      exact heD
    refine ⟨?_,?_⟩
    · change e (Φ p) = (y,(0:N'))
      rw [hf']
      exact hef
    · rw [hD]
      simpa only [ContinuousLinearMap.comp_id] using hed.comp p hfD
  have hMarkI (y : E) (hy : (y,(0:N')) ∈ d.target) : d.symm (y,0) = (y,0) := by
    let q : Y := (y,0)
    let p := d.symm q
    have hp : p ∈ d.source := d.map_target hy
    have hq : d p = q := d.right_inv hy
    have hz : p.2 = 0 := (hZero p hp).1 (by rw [hq])
    have heq₀ : (p.1,(0:N)) = p := Prod.ext rfl hz.symm
    have hY := (hMarkF p.1 (heq₀.symm ▸ hp)).1
    rw [heq₀,hq] at hY
    change p = (y,(0:N))
    exact Prod.ext (congrArg Prod.fst hY).symm hz
  have hc : (x,(0:N)) ∈ d.source := hSrc.symm ▸ H.matching.centerSource
  have hct := d.map_source hc
  rw [(hMarkF x hc).1] at hct
  exact ⟨hSrc,hTar,hD,hI,hc,hct,hC,hCi,
    ⟨markedComparisonNativeC1 d hC hCi,markedComparisonNativeC1_forward d hC hCi,
      markedComparisonNativeC1_inverse d hC hCi⟩,hPull,hPhase,hZero,hMarkF,hMarkI⟩

end Cannas.ActualCoisotropicAffine
