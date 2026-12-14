import CannasHarness.Chapter30MarkedNonfixedOrbitEndpointJet
import CannasHarness.Chapter30MarkedNonfixedTransportClosedAffineInput

/-! Compose exactly the actual nonfixed signed endpoint with the
given smooth affine open realization, restricted to that endpoint's
true target. There is no construction of a common tube here. -/

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 690000

noncomputable section
namespace Cannas.ActualCoisotropicAffine
open Set Filter Function
open scoped ContDiff Manifold Topology

variable {G : Type} [Group G] {E N N' : Type}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup N] [NormedSpace ℝ N]
  [NormedAddCommGroup N'] [NormedSpace ℝ N']
  (ρ : G →* E ≃L[ℝ] E) (η : G →* N ≃L[ℝ] N) (η' : G →* N' ≃L[ℝ] N')
local notation "X" => (E × N)
local notation "Y" => (E × N')
local notation "Two" => (X [⋀^Fin 2]→L[ℝ] ℝ)
local notation "Two'" => (Y [⋀^Fin 2]→L[ℝ] ℝ)
local notation "Cov" => (X →L[ℝ] ℝ)
local notation "R" => (splitLinearRepresentation ρ η)
local notation "R'" => (splitLinearRepresentation ρ η')

structure MarkedNonfixedOrbitAffineSymplecticComparison
    (A : E → X ≃L[ℝ] Y) (B₀ : X → Two) (B₁ : Y → Two')
    (a : OpenPartialHomeomorph X Y) (Φ : OpenPartialHomeomorph X X)
    (d : OpenPartialHomeomorph X Y) : Prop where
  sameComparison : d = markedAffineEndpointComposition a Φ
  source_eq : d.source = Φ.source
  target_eq : d.target = a '' Φ.target
  forward_eq : (d : X → Y) = a ∘ Φ
  inverse_eq : (d.symm : Y → X) = Φ.symm ∘ a.symm
  sourceInAffine : d.source ⊆ a.source
  targetInAffine : d.target ⊆ a.target
  forwardSmooth : ContDiffOn ℝ ∞ d d.source
  reverseSmooth : ContDiffOn ℝ ∞ d.symm d.target
  forwardPullback : EqOn (markedTwoPullback d B₁) B₀ d.source
  reversePullback : EqOn (markedTwoPullback d.symm B₀) B₁ d.target
  sourceFormSmooth : ContDiffOn ℝ ∞ B₀ d.source
  targetFormSmooth : ContDiffOn ℝ ∞ B₁ d.target
  sourceFormClosed : ∀ p ∈ d.source, markedExteriorTwo B₀ p = 0
  targetFormClosed : ∀ q ∈ d.target, markedExteriorTwo B₁ q = 0
  sourceNondegenerate : ∀ p ∈ d.source, markedTwoLeftNondegenerate (B₀ p)
  targetNondegenerate : ∀ q ∈ d.target, markedTwoLeftNondegenerate (B₁ q)
  phase : ∀ g : G, MapsTo (R g) d.source d.source ∧ MapsTo (R' g) d.target d.target ∧
    (∀ p ∈ d.source, d (R g p) = R' g (d p)) ∧
    (∀ q ∈ d.target, d.symm (R' g q) = R g (d.symm q))
  markIff : ∀ p ∈ d.source, (d p).2 = 0 ↔ p.2 = 0
  sourceMark : ∀ y : E, (y,(0:N)) ∈ d.source ↔ (y,(0:N)) ∈ a.source
  targetMark : ∀ y : E, (y,(0:N')) ∈ d.target ↔ (y,(0:N)) ∈ a.source
  markedForward : ∀ y : E, (y,(0:N)) ∈ d.source →
    d (y,0) = (y,0) ∧ HasFDerivAt d (A y : X →L[ℝ] Y) (y,0)
  markedReverse : ∀ y : E, (y,(0:N')) ∈ d.target →
    d.symm (y,0) = (y,0) ∧ HasFDerivAt d.symm ((A y).symm : Y →L[ℝ] X) (y,0)
  nativeOpenDiffeomorph : ∃ ψ : Diffeomorph 𝓘(ℝ,X) 𝓘(ℝ,Y)
      (markedComparisonSourceOpens d) (markedComparisonTargetOpens d) ∞,
    ψ.toEquiv = d.toHomeomorphSourceTarget.toEquiv ∧
    (∀ p : markedComparisonSourceOpens d, ((ψ p : markedComparisonTargetOpens d) : Y) = d p) ∧
    (∀ q : markedComparisonTargetOpens d, ((ψ.symm q : markedComparisonSourceOpens d) : X) = d.symm q)

/-- The exact cross-model comparison at the same accepted endpoint.
Its marked first jets are derived from actual pointwise window
derivatives and the chain rule, not inserted as assumptions on Φ or d. -/
theorem actual_marked_nonfixed_orbit_affine_comparison [CompleteSpace E] [CompleteSpace N]
    (A : E → X ≃L[ℝ] Y) (a : OpenPartialHomeomorph X Y)
    (ha : (a : X → Y) = markedAffineJet A)
    (haC : ContDiffOn ℝ ∞ a a.source) (haI : ContDiffOn ℝ ∞ a.symm a.target)
    (haCov : ∀ g : G, ∀ q ∈ a.source, a (R g q) = R' g (a q))
    (hMark : ∀ y : E, (y,(0:N)) ∈ a.source →
      ContDiffAt ℝ ∞ (fun z => (A z : X →L[ℝ] Y)) y ∧ ∀ v : E, A y (v,0) = (v,0))
    {B₀ δ : X → Two} {B₁ : Y → Two'} {α : X → Cov}
    (hδ : δ = markedTwoDifference a B₀ B₁)
    (hB₁ : ContDiffOn ℝ ∞ B₁ a.target) (hc₁ : ∀ q ∈ a.target, markedExteriorTwo B₁ q = 0)
    (hM : MarkedActualMoserPencilData ρ η a.source B₀ δ α)
    (Φ : OpenPartialHomeomorph X X)
    (T : MarkedNonfixedOrbitEndpointSignedTransport ρ η a.source B₀ δ α Φ) :
    MarkedNonfixedOrbitAffineSymplecticComparison ρ η η' A B₀ B₁ a Φ (markedAffineEndpointComposition a Φ) := by
  let d := markedAffineEndpointComposition a Φ
  have hT : Φ.target ⊆ a.source := T.targetInRadialCore.trans (markedRadialCore_subset a.source)
  obtain ⟨hSrc,hTar⟩ := marked_affine_endpoint_domains a Φ hT
  have hD : (d : X → Y) = a ∘ Φ := marked_affine_endpoint_forward_value a Φ
  have hI : (d.symm : Y → X) = Φ.symm ∘ a.symm := marked_affine_endpoint_inverse_value a Φ
  have hSub₀ : d.source ⊆ a.source := by
    rw [hSrc]
    exact T.sourceInRadialCore.trans (markedRadialCore_subset a.source)
  have hSub₁ : d.target ⊆ a.target := by
    rw [hTar]
    rintro _ ⟨q,hq,rfl⟩
    exact a.map_source (hT hq)
  obtain ⟨hC,hCi⟩ := marked_affine_endpoint_smooth a Φ hT haC haI
    T.endpoint.forwardSmooth T.endpoint.reverseSmooth
  have hPhase := marked_affine_endpoint_phase R R' a Φ hT
    (fun g => (T.endpoint.phase g).1) (fun g => (T.endpoint.phase g).2.2.1) haCov
  have hPull : EqOn (markedTwoPullback d B₁) B₀ d.source := by
    intro p hp
    have hp' : p ∈ Φ.source := hSrc ▸ hp
    have hDΦ := ((T.endpoint.forwardSmooth p hp').contDiffAt (Φ.open_source.mem_nhds hp')).differentiableAt (by simp)
    have hq : Φ p ∈ a.source := hT (Φ.map_source hp')
    have hDa := ((haC (Φ p) hq).contDiffAt (a.open_source.mem_nhds hq)).differentiableAt (by simp)
    have hEnd := T.forwardPullback hp'
    rw [hδ,marked_signed_orbit_endpoint_form_of_actual_difference] at hEnd
    rw [hD]
    exact (marked_two_pullback_comp_at hDΦ hDa B₁).trans hEnd
  have hND (p : X) (hp : p ∈ d.source) : markedTwoLeftNondegenerate (B₀ p) :=
    T.sourceFormNondegenerate p (hSrc ▸ hp)
  obtain ⟨hIPull,hND'⟩ := marked_smooth_comparison_inverse_form d B₀ B₁ hC hCi hPull hND
  have hZero (p : X) (hp : p ∈ d.source) : (d p).2 = 0 ↔ p.2 = 0 := by
    have hp' : p ∈ Φ.source := hSrc ▸ hp
    have hq := marked_radial_core_contains_marked_base (T.targetInRadialCore (Φ.map_source hp'))
    change (a (Φ p)).2 = 0 ↔ p.2 = 0
    rw [ha]
    exact (marked_affine_jet_normal_zero_iff A (Φ p) (hMark (Φ p).1 hq).2).trans
      (MarkedNonfixedOrbitEndpointSignedTransport.normal_zero_iff ρ η T hp')
  have hSrcMark (y : E) : (y,(0:N)) ∈ d.source ↔ (y,(0:N)) ∈ a.source := by
    rw [hSrc]
    exact (T.endpoint.marked y).1
  have hFMark (y : E) (hy : (y,(0:N)) ∈ d.source) :
      d (y,0) = (y,0) ∧ HasFDerivAt d (A y : X →L[ℝ] Y) (y,0) := by
    let p : X := (y,0)
    have hyO := (hSrcMark y).1 hy
    have hpΦ := ((T.endpoint.marked y).2.2 hyO).1
    have hDΦ := (MarkedNonfixedOrbitEndpointSignedTransport.marked_endpoint_identity_jets ρ η T hM hyO).1
    have hY : a p = (y,(0:N')) := by rw [ha]; exact markedAffineJet_onZero A y
    have hDa : HasFDerivAt a (A y : X →L[ℝ] Y) (Φ p) := by
      rw [hpΦ,ha]
      exact markedAffineJet_hasFDerivAt_zero A y (hMark y hyO).1 (hMark y hyO).2
    refine ⟨?_,?_⟩
    · change a (Φ p) = (y,(0:N'))
      rw [hpΦ]
      exact hY
    · rw [hD]
      simpa only [ContinuousLinearMap.comp_id] using hDa.comp p hDΦ
  have hIMark (y : E) (hy : (y,(0:N')) ∈ d.target) : d.symm (y,0) = (y,0) := by
    let q : Y := (y,0)
    let p := d.symm q
    have hp : p ∈ d.source := d.map_target hy
    have hq : d p = q := d.right_inv hy
    have hz : p.2 = 0 := (hZero p hp).1 (by rw [hq])
    have he : (p.1,(0:N)) = p := Prod.ext rfl hz.symm
    have hv := (hFMark p.1 (he.symm ▸ hp)).1
    rw [he,hq] at hv
    exact Prod.ext (congrArg Prod.fst hv).symm hz
  have hTarMark (y : E) : (y,(0:N')) ∈ d.target ↔ (y,(0:N)) ∈ a.source := by
    constructor
    · intro hy
      have hp := d.map_target hy
      rw [hIMark y hy] at hp
      exact (hSrcMark y).1 hp
    · intro hy
      have hp := (hSrcMark y).2 hy
      have hq := d.map_source hp
      rwa [(hFMark y hp).1] at hq
  have hRMark (y : E) (hy : (y,(0:N')) ∈ d.target) :
      d.symm (y,0) = (y,0) ∧ HasFDerivAt d.symm ((A y).symm : Y →L[ℝ] X) (y,0) := by
    let q : Y := (y,0)
    have hp : (y,(0:N)) ∈ d.source := (hSrcMark y).2 ((hTarMark y).1 hy)
    have hv := hIMark y hy
    have hDi := ((hCi q hy).contDiffAt (d.open_target.mem_nhds hy)).differentiableAt (by simp)
    have hDf : HasFDerivAt d (A y : X →L[ℝ] Y) (d.symm q) := by
      rw [hv]
      exact (hFMark y hp).2
    have hEq : ∀ᶠ z in 𝓝 q, d (d.symm z) = z := by
      filter_upwards [d.open_target.mem_nhds hy] with z hz
      exact d.right_inv hz
    have hDeriv := (hDf.comp q hDi.hasFDerivAt).unique
      ((hasFDerivAt_id q).congr_of_eventuallyEq hEq)
    have hK : fderiv ℝ d.symm q = ((A y).symm : Y →L[ℝ] X) := by
      apply ContinuousLinearMap.ext
      intro v
      have hV := congrArg (fun L : Y →L[ℝ] Y => L v) hDeriv
      exact (A y).injective (hV.trans ((A y).apply_symm_apply v).symm)
    have hAt := hDi.hasFDerivAt
    rw [hK] at hAt
    exact ⟨hv,hAt⟩
  exact ⟨rfl,hSrc,hTar,hD,hI,hSub₀,hSub₁,hC,hCi,hPull,hIPull,
    T.sourceFormSmooth.mono (by rw [hSrc]),hB₁.mono hSub₁,
    fun p hp => T.sourceFormClosed p (hSrc ▸ hp),fun q hq => hc₁ q (hSub₁ hq),
    hND,hND',hPhase,hZero,hSrcMark,hTarMark,hFMark,hRMark,⟨markedOpenNativeSmoothDiffeomorph d hC hCi,
      markedOpenNativeSmoothDiffeomorph_toEquiv d hC hCi,
      markedOpenNativeSmoothDiffeomorph_forward d hC hCi,markedOpenNativeSmoothDiffeomorph_reverse d hC hCi⟩⟩

end Cannas.ActualCoisotropicAffine
