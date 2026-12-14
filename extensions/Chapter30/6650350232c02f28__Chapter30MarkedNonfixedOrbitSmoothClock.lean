import CannasHarness.Chapter30MarkedOrbitSignedWindowOverlap
import CannasHarness.Chapter30MarkedSelectedClockSmooth

/-! The actual closed-clock curves patch over a true invariant open
entry containing each original marked orbit, without a fixed-center
hypothesis. Each local proof retains its own W/Wb. Nothing here
asserts that the entry is preserved by the flow or extends the clock. -/

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 530000

noncomputable section
namespace Cannas.ActualCoisotropicAffine
open Set
open scoped ContDiff Topology

local notation "I" => (Icc (0 : ℝ) 1)
local notation "K" => (Icc (-1 : ℝ) 2)

section Locality
variable {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]

theorem marked_selected_clock_smooth_of_actual_local_windows
    {F : X × ℝ → X} {D : Set (X × ℝ)} {S : Set X}
    (hWin : ∀ p ∈ S, ∃ (c : X) (r : ℝ),
      MarkedSpatialSmallWindow F D c r ∧ p ∈ Metric.ball c (r/2)) :
    ContDiffOn ℝ ∞ (markedSelectedClockEvaluation F) (S ×ˢ I) := by
  apply contDiffOn_of_locally_contDiffOn
  rintro ⟨p,t⟩ hp
  obtain ⟨c,r,W,hpB⟩ := hWin p hp.1
  let U := Metric.ball c (r/2) ×ˢ (univ : Set ℝ)
  have hU : IsOpen U := Metric.isOpen_ball.prod isOpen_univ
  refine ⟨U,hU,⟨hpB,mem_univ _⟩,?_⟩
  exact (W.selected_clock_contDiffOn_infty_on_open_entry Metric.isOpen_ball
    Metric.ball_subset_closedBall).mono (fun _ hq => ⟨hq.2.1,hq.1.2⟩)

end Locality

variable {G : Type} [Group G] {E N : Type}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  [NormedAddCommGroup N] [NormedSpace ℝ N] [CompleteSpace N]
  (ρ : G →* E ≃L[ℝ] E) (η : G →* N ≃L[ℝ] N)
local notation "V" => (E × N)
local notation "Two" => (V [⋀^Fin 2]→L[ℝ] ℝ)
local notation "Cov" => (V →L[ℝ] ℝ)
local notation "R" => (splitLinearRepresentation ρ η)
local notation "F(" B "," δ "," α ")" => (markedRelativeMoserVector B δ α)
local notation "Fb(" B "," δ "," α ")" =>
  (markedRelativeMoserVector (markedReversePencilBase B δ) (-δ) (-α))
local notation "D(" O "," B "," δ ")" => (markedPencilLocus B δ (markedRadialCore O))
local notation "Db(" O "," B "," δ ")" =>
  (markedPencilLocus (markedReversePencilBase B δ) (-δ) (markedRadialCore O))
local notation "S(" O "," B "," δ "," α ")" => (markedActualSignedOrbitCore ρ η O B δ α)

structure MarkedActualSignedOrbitClockAssembly (O : Set V) (B δ : V → Two) (α : V → Cov) : Prop where
  coreOpen : IsOpen S(O,B,δ,α)
  coreInvariant : ∀ g : G, MapsTo (R g) S(O,B,δ,α) S(O,B,δ,α)
  coreInOriginalBuffer : S(O,B,δ,α) ⊆ markedCompactClockCore D(O,B,δ) K
  markIff : ∀ y : E, (y,(0:N)) ∈ S(O,B,δ,α) ↔ (y,(0:N)) ∈ O
  actual : ∀ p ∈ S(O,B,δ,α),
    MarkedOrbitSelectedCurve F(B,δ,α) D(O,B,δ) p ∧ MarkedOrbitSelectedCurve Fb(B,δ,α) Db(O,B,δ) p
  equivariant : ∀ p ∈ S(O,B,δ,α), ∀ g : G,
    EqOn (markedPicardLimit F(B,δ,α) (R g p)) (fun t => R g (markedPicardLimit F(B,δ,α) p t)) I ∧
    EqOn (markedPicardLimit Fb(B,δ,α) (R g p)) (fun t => R g (markedPicardLimit Fb(B,δ,α) p t)) I
  markedStationary : ∀ y : E, (y,(0:N)) ∈ O → ∀ t ∈ I,
    markedPicardLimit F(B,δ,α) (y,0) t = (y,0) ∧ markedPicardLimit Fb(B,δ,α) (y,0) t = (y,0)
  jointWithin : ContDiffOn ℝ ∞ (markedSelectedClockEvaluation F(B,δ,α)) (S(O,B,δ,α) ×ˢ I) ∧
    ContDiffOn ℝ ∞ (markedSelectedClockEvaluation Fb(B,δ,α)) (S(O,B,δ,α) ×ˢ I)

/-- Genuine orbitwise construction from the actual pencil data, with
no supplied curves, fixed point assumption or choice of one centered
window for the whole orbit. Both signed selections use the same core. -/
theorem actual_marked_signed_orbit_clock_assembly [TopologicalSpace G] [CompactSpace G]
    (hρ : Continuous (fun q : G × E => ρ q.1 q.2))
    (hη : Continuous (fun q : G × N => η q.1 q.2))
    {O : Set V} {B δ : V → Two} {α : V → Cov}
    (h : MarkedActualMoserPencilData ρ η O B δ α) :
    MarkedActualSignedOrbitClockAssembly ρ η O B δ α := by
  have hActual := fun p (hp : p ∈ S(O,B,δ,α)) => marked_signed_orbit_core_selected_curves ρ η hp
  refine ⟨markedActualSignedOrbitCore_isOpen ρ η hρ hη O B δ α,
    markedActualSignedOrbitCore_mapsTo ρ η O B δ α,
    (markedActualSignedOrbitCore_subset_union ρ η O B δ α).trans
      (markedActualSignedWindowUnion_subset_buffer O B δ α),
    MarkedActualMoserPencilData.signed_orbit_core_mark_iff ρ η h,hActual,
    fun _ hp => MarkedActualMoserPencilData.signed_orbit_core_curves_equivariant ρ η h hp,?_,?_⟩
  · intro y hy t ht
    let p : V := (y,0)
    have hp : p ∈ S(O,B,δ,α) := (MarkedActualMoserPencilData.signed_orbit_core_mark_iff ρ η h y).2 hy
    have hF : markedUnitCurveSolves F(B,δ,α) (fun _ => p) := by
      intro u _
      change HasDerivWithinAt (fun _ => p) (F(B,δ,α) (p,u)) I u
      rw [(h.markJet y u hy).1]
      exact hasDerivWithinAt_const u I p
    have hFb : markedUnitCurveSolves Fb(B,δ,α) (fun _ => p) := by
      intro u _
      change HasDerivWithinAt (fun _ => p) (Fb(B,δ,α) (p,u)) I u
      rw [marked_reverse_relative_field_at_clock,(h.markJet y (1-u) hy).1,neg_zero]
      exact hasDerivWithinAt_const u I p
    exact ⟨(hActual p hp).1.unique _ hF rfl ht,(hActual p hp).2.unique _ hFb rfl ht⟩
  · constructor <;> apply marked_selected_clock_smooth_of_actual_local_windows
    · intro p hp
      obtain ⟨y,r,W,hp'⟩ := markedActualSignedOrbitCore_subset_union ρ η O B δ α hp
      exact ⟨(y,0),r,W.forward,hp'⟩
    · intro p hp
      obtain ⟨y,r,W,hp'⟩ := markedActualSignedOrbitCore_subset_union ρ η O B δ α hp
      exact ⟨(y,0),r,W.reflected,hp'⟩

omit [CompleteSpace E] [CompleteSpace N] in
theorem MarkedActualSignedOrbitClockAssembly.marked_orbit_in_open_core
    {O : Set V} {B δ : V → Two} {α : V → Cov}
    (H : MarkedActualSignedOrbitClockAssembly ρ η O B δ α) {y : E} (hy : (y,(0:N)) ∈ O) :
    Set.range (fun g : G => R g (y,0)) ⊆ S(O,B,δ,α) := by
  rintro p ⟨g,rfl⟩
  exact H.coreInvariant g ((H.markIff y).2 hy)

omit [CompleteSpace E] [CompleteSpace N] in
theorem MarkedActualSignedOrbitClockAssembly.fixed_clock_smooth
    {O : Set V} {B δ : V → Two} {α : V → Cov}
    (H : MarkedActualSignedOrbitClockAssembly ρ η O B δ α) {t : ℝ} (ht : t ∈ I) :
    ContDiffOn ℝ ∞ (fun p => markedPicardLimit F(B,δ,α) p t) S(O,B,δ,α) ∧
    ContDiffOn ℝ ∞ (fun p => markedPicardLimit Fb(B,δ,α) p t) S(O,B,δ,α) := by
  have hJ : ContDiff ℝ ∞ (fun p : V => (p,t)) := contDiff_id.prodMk contDiff_const
  have hMap : MapsTo (fun p : V => (p,t)) S(O,B,δ,α) (S(O,B,δ,α) ×ˢ I) := fun _ hp => ⟨hp,ht⟩
  exact ⟨H.jointWithin.1.comp hJ.contDiffOn hMap,H.jointWithin.2.comp hJ.contDiffOn hMap⟩

end Cannas.ActualCoisotropicAffine
