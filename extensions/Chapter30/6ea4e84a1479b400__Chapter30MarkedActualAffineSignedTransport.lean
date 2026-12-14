import CannasHarness.Chapter30MarkedSelectedSignedTransport

/-! The closedness and dα=δ inputs now come from the exact
original invariant affine comparison and its already-constructed
radial primitive. At time one the actual composed affine map
pulls back the other genuine form, with no supplied pullback
transport or extra flow regularity. -/

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 680000

noncomputable section
namespace Cannas.ActualCoisotropicAffine
open Set Function
open scoped ContDiff Topology

variable {E N N' : Type}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup N] [NormedSpace ℝ N]
  [NormedAddCommGroup N'] [NormedSpace ℝ N']
local notation "X" => (E × N)
local notation "Y" => (E × N')
local notation "Two" => (X [⋀^Fin 2]→L[ℝ] ℝ)
local notation "Two'" => (Y [⋀^Fin 2]→L[ℝ] ℝ)
local notation "I" => (Icc (0 : ℝ) 1)

/-- Genuine composition at the actual native Fréchet derivatives;
degree two, so only ordinary first differentiability is needed. -/
theorem marked_two_pullback_comp_at
    {f : X → X} {g : X → Y} {p : X} (hf : DifferentiableAt ℝ f p)
    (hg : DifferentiableAt ℝ g (f p)) (B : Y → Two') :
    markedTwoPullback (g ∘ f) B p = markedTwoPullback f (markedTwoPullback g B) p := by
  have hChain := (hg.hasFDerivAt.comp p hf.hasFDerivAt).fderiv
  ext w
  have hw : (![w 0,w 1] : Fin 2 → X) = w := by
    funext i
    fin_cases i <;> rfl
  rw [← hw]
  simp only [markedTwoPullback_slots,hChain,Function.comp_apply,ContinuousLinearMap.comp_apply]

variable {G : Type} [Group G] [TopologicalSpace G] [CompactSpace G]
  [FiniteDimensional ℝ E] [FiniteDimensional ℝ N]
  (ρ : G →* E ≃L[ℝ] E) (η : G →* N ≃L[ℝ] N) (η' : G →* N' ≃L[ℝ] N')
local notation "RR" => (splitLinearRepresentation ρ η)
local notation "RR'" => (splitLinearRepresentation ρ η')

/-- Transport for the original compared forms on one actual
invariant affine entry and for the exact literal signed field.
All clock maps stay inside the original affine source. At time one
the true composed map pulls back the actual second two-form to the
first. No smooth tube, new local diffeomorphism, or full footnote
claim is built into this transport result. -/
theorem exists_actual_marked_affine_signed_pencil_transport
    (hρ : Continuous (fun q : G × E => ρ q.1 q.2))
    (hη : Continuous (fun q : G × N => η q.1 q.2))
    (A : E → X ≃L[ℝ] Y) (e : OpenPartialHomeomorph X Y)
    (he : (e : X → Y) = markedAffineJet A)
    (hs : ContDiffOn ℝ ∞ e e.source)
    (hinv : ∀ g : G, MapsTo (RR g) e.source e.source)
    (heq : ∀ (g : G) (p : X), p ∈ e.source → e (RR g p) = RR' g (e p))
    (B₀ : X → Two) (B₁ : Y → Two')
    (h₀ : ContDiffOn ℝ ∞ B₀ e.source) (h₁ : ContDiffOn ℝ ∞ B₁ e.target)
    (hc₀ : ∀ p ∈ e.source, markedExteriorTwo B₀ p = 0)
    (hc₁ : ∀ p ∈ e.target, markedExteriorTwo B₁ p = 0)
    (h₀inv : ∀ (g : G) (p : X), p ∈ e.source → ∀ u v : X, B₀ (RR g p) ![RR g u,RR g v] = B₀ p ![u,v])
    (h₁inv : ∀ (g : G) (q : Y), q ∈ e.target → ∀ u v : Y, B₁ (RR' g q) ![RR' g u,RR' g v] = B₁ q ![u,v])
    (hMark : ∀ x : E, (x,(0:N)) ∈ e.source →
      ContDiffAt ℝ ∞ (fun y => (A y : X →L[ℝ] Y)) x ∧
      (∀ t : E, A x (t,0) = (t,0)) ∧
      (B₁ (x,0)).compContinuousLinearMap (A x : X →L[ℝ] Y) = B₀ (x,0))
    (hnd : ∀ x : E, (x,(0:N)) ∈ e.source → markedTwoLeftNondegenerate (B₀ (x,0)))
    {x : E} (hx : (x,(0:N)) ∈ e.source) (hFix : ∀ g : G, ρ g x = x) :
    let δ := markedTwoDifference e B₀ B₁
    let α := markedRadialPrimitive δ
    let F := markedRelativeMoserVector B₀ δ α
    ∃ r : ℝ, let S := markedInvariantCurveEntry RR (x,(0:N)) r
      IsOpen S ∧ (x,(0:N)) ∈ S ∧
      (∀ t ∈ I,
        MapsTo (fun p => markedPicardLimit F p t) S e.source ∧
        EqOn (markedTwoPullback (fun p => markedPicardLimit F p t)
          (fun q => markedAffinePencil B₀ δ (q,t))) B₀ S) ∧
      let f := (e : X → Y) ∘ (fun p => markedPicardLimit F p 1)
      MapsTo f S e.target ∧ EqOn (markedTwoPullback f B₁) B₀ S := by
  let δ := markedTwoDifference e B₀ B₁
  let α := markedRadialPrimitive δ
  let F := markedRelativeMoserVector B₀ δ α
  let U := markedRadialCore e.source
  let c : X := (x,0)
  have hP : MarkedActualMoserPencilData ρ η e.source B₀ δ α :=
    actual_affine_window_smooth_relative_moser_pencil ρ η η' A e
      he hs hinv heq B₀ B₁ h₀ h₁ hc₀ hc₁ h₀inv h₁inv hMark hnd
  obtain ⟨hU,hUS,hα,hExact,_⟩ := actual_affine_window_invariant_relative_primitive ρ η η' A e
    he hs hinv heq B₀ B₁ h₀ h₁ hc₀ hc₁ h₀inv h₁inv hMark
  have hαAt (q : X) (hq : q ∈ U) : DifferentiableAt ℝ α q :=
    ((hα q hq).contDiffAt (hU.mem_nhds hq)).differentiableAt (by simp)
  obtain ⟨r,W,_,hOpen,hC,_,_⟩ :=
    exists_actual_marked_closed_clock_joint_C1 ρ η hρ hη hP hx hFix
  let S := markedInvariantCurveEntry RR c r
  have hB : S ⊆ Metric.ball c (r/2) := compactLinearInvariantCore_subset RR _
  have hMaps (t : ℝ) (ht : t ∈ I) : MapsTo (fun p => markedPicardLimit F p t) S e.source := by
    intro p hp
    have hPath := W.picard.limit_path (Metric.ball_subset_closedBall (hB hp))
    have hIn : (markedPicardLimit F p t,t) ∈ markedPencilLocus B₀ δ U :=
      W.picard.path_in_domain hPath ht
    exact hUS hIn.1.1
  have hPull (t : ℝ) (ht : t ∈ I) :
      EqOn (markedTwoPullback (fun p => markedPicardLimit F p t)
        (fun q => markedAffinePencil B₀ δ (q,t))) B₀ S := by
    intro p hp
    exact marked_selected_pencil_actual_pullback ρ η hP W (hB hp) hαAt hExact ht
  have h1 : (1:ℝ) ∈ I := by norm_num
  let f : X → X := fun p => markedPicardLimit F p 1
  have hEnd : (fun q => markedAffinePencil B₀ δ (q,1)) = markedTwoPullback e B₁ := by
    funext q
    exact markedAffinePencil_one_pullback e B₀ B₁ q
  refine ⟨r,hOpen,hC,fun t ht => ⟨hMaps t ht,hPull t ht⟩,(fun _ hp => e.map_source (hMaps 1 h1 hp)),?_⟩
  intro p hp
  have hf : DifferentiableAt ℝ f p := (W.selected_hasFDerivAt (hB hp) h1).differentiableAt
  have hp' : f p ∈ e.source := hMaps 1 h1 hp
  have hg : DifferentiableAt ℝ e (f p) :=
    ((hs (f p) hp').contDiffAt (e.open_source.mem_nhds hp')).differentiableAt (by simp)
  have hh := hPull 1 h1 hp
  change markedTwoPullback f (fun q => markedAffinePencil B₀ δ (q,1)) p = B₀ p at hh
  rw [hEnd] at hh
  exact (marked_two_pullback_comp_at hf hg B₁).trans hh

end Cannas.ActualCoisotropicAffine
