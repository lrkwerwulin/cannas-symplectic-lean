import CannasHarness.Chapter30MarkedSignedEndpointHomeomorph

/-! The actual time-one open partial homeomorphism of the signed
marked pencil, with inverse endpoint from the genuinely reversed
pencil. Both neighborhoods contain the original mark. Phase
equivariance holds on the exact matching neighborhoods. This is
topological only: no diffeomorphism or symplectic transport. -/

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 490000

noncomputable section
namespace Cannas.ActualCoisotropicAffine
open Set
open scoped Topology

section ActualEndpointPhase
variable {G X : Type} [Group G] [NormedAddCommGroup X] [NormedSpace ℝ X]

structure MarkedSignedTimeOneHomeomorph (R : G →* X ≃L[ℝ] X)
    (F Fback : X × ℝ → X) (S : Set X) (c : X) (e : OpenPartialHomeomorph X X) : Prop where
  source_eq : e.source = S ∩ (markedPicardTimeOne F) ⁻¹' S
  target_eq : e.target = S ∩ (markedPicardTimeOne Fback) ⁻¹' S
  forward_eq : (e : X → X) = markedPicardTimeOne F
  reverse_eq : (e.symm : X → X) = markedPicardTimeOne Fback
  centerSource : c ∈ e.source
  centerTarget : c ∈ e.target
  fixedCenter : e c = c
  fixedInverseCenter : e.symm c = c
  phase : ∀ g : G, MapsTo (R g) e.source e.source ∧ MapsTo (R g) e.target e.target ∧
    (∀ p ∈ e.source, e (R g p) = R g (e p)) ∧
    (∀ p ∈ e.target, e.symm (R g p) = R g (e.symm p))
  twoSidedEstimate : ∀ p ∈ e.source, ∀ q ∈ e.source,
    ‖e p-e q‖ ≤ (4/3:ℝ)*‖p-q‖ ∧ ‖p-q‖ ≤ (4/3:ℝ)*‖e p-e q‖

variable [CompleteSpace X]

theorem marked_picard_endpoint_homeomorph_phase
    {F : X × ℝ → X} {D : Set (X × ℝ)} {c : X} {r : ℝ}
    (W : MarkedPicardBallWindow F D c r) {S : Set X} (hS : IsOpen S)
    (hB : S ⊆ Metric.ball c (r/2)) (R : G →* X ≃L[ℝ] X)
    (hR : ∀ g : G, MapsTo (R g) S S)
    (hF : ∀ p ∈ S, ∀ g : G, markedPicardTimeOne F (R g p) = R g (markedPicardTimeOne F p)) :
    let e := markedPicardEndpointHomeomorph W hS hB
    ∀ g : G, MapsTo (R g) e.source e.source ∧ MapsTo (R g) e.target e.target ∧
      (∀ p ∈ e.source, e (R g p) = R g (e p)) ∧
      (∀ p ∈ e.target, e.symm (R g p) = R g (e.symm p)) := by
  let e := markedPicardEndpointHomeomorph W hS hB
  change ∀ g : G, MapsTo (R g) e.source e.source ∧ MapsTo (R g) e.target e.target ∧
    (∀ p ∈ e.source, e (R g p) = R g (e p)) ∧
    (∀ p ∈ e.target, e.symm (R g p) = R g (e.symm p))
  intro g
  have hForward (p : X) (hp : p ∈ e.source) : e (R g p) = R g (e p) := hF p hp.1 g
  have hSource : MapsTo (R g) e.source e.source := by
    intro p hp
    refine ⟨hR g hp.1,?_⟩
    change e (R g p) ∈ S
    rw [hForward p hp]
    exact hR g hp.2
  have hTarget (q : X) (hq : q ∈ e.target) :
      R g q ∈ e.target ∧ e.symm (R g q) = R g (e.symm q) := by
    let p := e.symm q
    have hp : p ∈ e.source := e.map_target hq
    have hgp : R g p ∈ e.source := hSource hp
    have hEq : e (R g p) = R g q :=
      (hForward p hp).trans (congrArg (fun z => R g z) (e.right_inv hq))
    refine ⟨hEq ▸ e.map_source hgp,?_⟩
    calc
      e.symm (R g q) = e.symm (e (R g p)) := congrArg e.symm hEq.symm
      _ = R g p := e.left_inv hgp
  exact ⟨hSource,fun q hq => (hTarget q hq).1,hForward,fun q hq => (hTarget q hq).2⟩

theorem marked_picard_endpoint_homeomorph_two_sided
    {F : X × ℝ → X} {D : Set (X × ℝ)} {c : X} {r : ℝ}
    (W : MarkedPicardBallWindow F D c r) {S : Set X} (hS : IsOpen S)
    (hB : S ⊆ Metric.ball c (r/2)) :
    let e := markedPicardEndpointHomeomorph W hS hB
    ∀ p ∈ e.source, ∀ q ∈ e.source,
      ‖e p-e q‖ ≤ (4/3:ℝ)*‖p-q‖ ∧ ‖p-q‖ ≤ (4/3:ℝ)*‖e p-e q‖ := by
  let e := markedPicardEndpointHomeomorph W hS hB
  change ∀ p ∈ e.source, ∀ q ∈ e.source,
    ‖e p-e q‖ ≤ (4/3:ℝ)*‖p-q‖ ∧ ‖p-q‖ ≤ (4/3:ℝ)*‖e p-e q‖
  intro p hp q hq
  have hB' := hB.trans Metric.ball_subset_closedBall
  have h1 : (1:ℝ) ∈ Icc (0:ℝ) 1 := by norm_num
  have hF : ‖e p-e q‖ ≤ (4/3:ℝ)*‖p-q‖ :=
    W.limit_initial_comparison (hB' hp.1) (hB' hq.1) h1
  have hG : ‖e.symm (e p)-e.symm (e q)‖ ≤ (4/3:ℝ)*‖e p-e q‖ :=
    W.reverse_clock.limit_initial_comparison (hB' (e.map_source hp).1) (hB' (e.map_source hq).1) h1
  rw [e.left_inv hp,e.left_inv hq] at hG
  exact ⟨hF,hG⟩

end ActualEndpointPhase

section ActualSignedOutput
variable {G : Type} [Group G] [TopologicalSpace G] [CompactSpace G] {E N : Type}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  [NormedAddCommGroup N] [NormedSpace ℝ N] [CompleteSpace N]
  (ρ : G →* E ≃L[ℝ] E) (η : G →* N ≃L[ℝ] N)
local notation "V" => (E × N)
local notation "RR" => (splitLinearRepresentation ρ η)
local notation "Two" => (V [⋀^Fin 2]→L[ℝ] ℝ)
local notation "Cov" => (V →L[ℝ] ℝ)
local notation "K" => (Icc (-1 : ℝ) 2)

theorem exists_actual_marked_signed_time_one_homeomorph
    (hρ : Continuous (fun q : G × E => ρ q.1 q.2))
    (hη : Continuous (fun q : G × N => η q.1 q.2))
    {O : Set V} {B δ : V → Two} {α : V → Cov}
    (h : MarkedActualMoserPencilData ρ η O B δ α)
    {x : E} (hx : (x,(0:N)) ∈ O) (hFix : ∀ g : G, ρ g x = x) :
    let c : V := (x,0)
    let F := markedRelativeMoserVector B δ α
    let D := markedPencilLocus B δ (markedRadialCore O)
    let Fback := markedRelativeMoserVector (markedReversePencilBase B δ) (-δ) (-α)
    let Dback := markedPencilLocus (markedReversePencilBase B δ) (-δ) (markedRadialCore O)
    ∃ r : ℝ, MarkedSelectedClosedClockGerm RR F D c r ∧
      MarkedPicardBallWindow Fback Dback c r ∧ Metric.closedBall c r ×ˢ K ⊆ Dback ∧
      ∃ e : OpenPartialHomeomorph V V,
        MarkedSignedTimeOneHomeomorph RR F Fback (markedInvariantCurveEntry RR c r) c e := by
  let c : V := (x,0)
  let F := markedRelativeMoserVector B δ α
  let Fback := markedRelativeMoserVector (markedReversePencilBase B δ) (-δ) (-α)
  obtain ⟨r,H⟩ := exists_actual_marked_picard_closed_clock_germ ρ η hρ hη h hx hFix
  let S := markedInvariantCurveEntry RR c r
  let W := H.ballData
  have hB : S ⊆ Metric.ball c (r/2) := compactLinearInvariantCore_subset RR _
  let e := markedPicardEndpointHomeomorph W H.entryOpen hB
  have hRev : Fback = markedReverseClockField F := marked_reverse_relative_field_eq B δ α
  have hFc : e c = c := H.markedJet.fixedOnClock 1 (by norm_num)
  have hc : c ∈ e.source := by
    refine ⟨H.centerEntry,?_⟩
    change e c ∈ S
    rw [hFc]
    exact H.centerEntry
  have hct : c ∈ e.target := hFc ▸ e.map_source hc
  have hG : ∀ g : G, MapsTo (RR g) S S := fun g => compactLinearInvariantCore_mapsTo RR _ g
  have hF (p : V) (hp : p ∈ S) (g : G) :
      markedPicardTimeOne F (RR g p) = RR g (markedPicardTimeOne F p) :=
    H.phaseEquivariant p hp g 1 (by norm_num)
  refine ⟨r,H,marked_actual_reverse_picard_ball W,marked_actual_reverse_picard_buffer H.originalBuffer,
    e,⟨rfl,?_,rfl,?_,hc,hct,hFc,?_,?_,?_⟩⟩
  · change e.target = S ∩ markedPicardTimeOne Fback ⁻¹' S
    calc
      _ = S ∩ markedPicardTimeOne (markedReverseClockField F) ⁻¹' S := rfl
      _ = _ := congrArg (fun f : V × ℝ → V => S ∩ markedPicardTimeOne f ⁻¹' S) hRev.symm
  · change (e.symm : V → V) = markedPicardTimeOne Fback
    calc
      _ = markedPicardTimeOne (markedReverseClockField F) := rfl
      _ = _ := congrArg markedPicardTimeOne hRev.symm
  · have hh := e.left_inv hc
    rwa [hFc] at hh
  · exact marked_picard_endpoint_homeomorph_phase W H.entryOpen hB RR hG hF
  · exact marked_picard_endpoint_homeomorph_two_sided W H.entryOpen hB

end ActualSignedOutput
end Cannas.ActualCoisotropicAffine
