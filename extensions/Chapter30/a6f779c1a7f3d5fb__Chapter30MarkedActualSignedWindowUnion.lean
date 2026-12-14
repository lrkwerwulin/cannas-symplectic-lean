import CannasHarness.Chapter30MarkedReflectedSmallSpatialWindow

/-! Actual local signed windows about every original marked point.
Take the full union of their half balls and its genuine compact-group
invariant core. No common radius, fixed center, or global tube is used. -/

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 430000

noncomputable section
namespace Cannas.ActualCoisotropicAffine
open Set
open scoped ContDiff Topology

variable {E N : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup N] [NormedSpace ℝ N]
local notation "V" => (E × N)
local notation "Two" => (V [⋀^Fin 2]→L[ℝ] ℝ)
local notation "Cov" => (V →L[ℝ] ℝ)
local notation "K" => (Icc (-1 : ℝ) 2)

structure MarkedActualCenteredSignedWindow (O : Set V) (B δ : V → Two) (α : V → Cov)
    (y : E) (r : ℝ) : Prop where
  centerIn : (y,(0:N)) ∈ O
  forward : MarkedSpatialSmallWindow (markedRelativeMoserVector B δ α)
    (markedPencilLocus B δ (markedRadialCore O)) (y,0) r
  reflected : MarkedSpatialSmallWindow
    (markedRelativeMoserVector (markedReversePencilBase B δ) (-δ) (-α))
    (markedPencilLocus (markedReversePencilBase B δ) (-δ) (markedRadialCore O)) (y,0) r
  buffer : Metric.closedBall (y,(0:N)) r ×ˢ K ⊆ markedPencilLocus B δ (markedRadialCore O)
  reflectedBuffer : Metric.closedBall (y,(0:N)) r ×ˢ K ⊆
    markedPencilLocus (markedReversePencilBase B δ) (-δ) (markedRadialCore O)

def markedActualSignedWindowUnion (O : Set V) (B δ : V → Two) (α : V → Cov) : Set V :=
  {p | ∃ (y : E) (r : ℝ), MarkedActualCenteredSignedWindow O B δ α y r ∧
    p ∈ Metric.ball (y,(0:N)) (r/2)}

theorem markedActualSignedWindowUnion_isOpen (O : Set V) (B δ : V → Two) (α : V → Cov) :
    IsOpen (markedActualSignedWindowUnion O B δ α) := by
  rw [Metric.isOpen_iff]
  rintro p ⟨y,r,W,hp⟩
  obtain ⟨ε,hε,hsub⟩ := Metric.isOpen_iff.mp Metric.isOpen_ball p hp
  exact ⟨ε,hε,fun _ hq => ⟨y,r,W,hsub hq⟩⟩

theorem markedActualSignedWindowUnion_subset_buffer (O : Set V) (B δ : V → Two) (α : V → Cov) :
    markedActualSignedWindowUnion O B δ α ⊆
      markedCompactClockCore (markedPencilLocus B δ (markedRadialCore O)) K := by
  rintro p ⟨y,r,W,hp⟩ t ht
  have hfull : p ∈ Metric.closedBall (y,(0:N)) r :=
    Metric.closedBall_subset_closedBall (by linarith only [W.forward.picard.radiusPos])
      (Metric.ball_subset_closedBall hp)
  exact W.buffer ⟨hfull,ht⟩

variable {G : Type} [Group G]
  (ρ : G →* E ≃L[ℝ] E) (η : G →* N ≃L[ℝ] N)
local notation "R" => (splitLinearRepresentation ρ η)

def markedActualSignedOrbitCore (O : Set V) (B δ : V → Two) (α : V → Cov) : Set V :=
  compactLinearInvariantCore R (markedActualSignedWindowUnion O B δ α)

theorem markedActualSignedOrbitCore_isOpen [TopologicalSpace G] [CompactSpace G]
    (hρ : Continuous (fun q : G × E => ρ q.1 q.2))
    (hη : Continuous (fun q : G × N => η q.1 q.2))
    (O : Set V) (B δ : V → Two) (α : V → Cov) :
    IsOpen (markedActualSignedOrbitCore ρ η O B δ α) :=
  compactLinearInvariantCore_isOpen R _ (splitLinearRepresentation_continuous ρ η hρ hη)
    (markedActualSignedWindowUnion_isOpen O B δ α)

theorem markedActualSignedOrbitCore_mapsTo (O : Set V) (B δ : V → Two) (α : V → Cov) (g : G) :
    MapsTo (R g) (markedActualSignedOrbitCore ρ η O B δ α) (markedActualSignedOrbitCore ρ η O B δ α) :=
  compactLinearInvariantCore_mapsTo R _ g

theorem markedActualSignedOrbitCore_subset_union (O : Set V) (B δ : V → Two) (α : V → Cov) :
    markedActualSignedOrbitCore ρ η O B δ α ⊆ markedActualSignedWindowUnion O B δ α :=
  compactLinearInvariantCore_subset R _

theorem MarkedActualMoserPencilData.centered_signed_window
    {O : Set V} {B δ : V → Two} {α : V → Cov}
    (h : MarkedActualMoserPencilData ρ η O B δ α) {y : E} (hy : (y,(0:N)) ∈ O) :
    ∃ r : ℝ, MarkedActualCenteredSignedWindow O B δ α y r := by
  obtain ⟨r,hBuffer,W⟩ := exists_actual_marked_small_variational_window ρ η h hy
  exact ⟨r,hy,W,marked_actual_reflected_spatial_window W,hBuffer,marked_actual_reverse_picard_buffer hBuffer⟩

theorem MarkedActualMoserPencilData.signed_orbit_core_mark_iff
    {O : Set V} {B δ : V → Two} {α : V → Cov}
    (h : MarkedActualMoserPencilData ρ η O B δ α) (y : E) :
    (y,(0:N)) ∈ markedActualSignedOrbitCore ρ η O B δ α ↔ (y,(0:N)) ∈ O := by
  constructor
  · intro hy
    exact h.commonSubset (markedActualSignedWindowUnion_subset_buffer O B δ α
      (markedActualSignedOrbitCore_subset_union ρ η O B δ α hy))
  · intro hy
    change ∀ g : G, R g (y,0) ∈ markedActualSignedWindowUnion O B δ α
    intro g
    have hg := h.commonSubset (h.commonInvariant g ((h.commonMark y).2 hy))
    rw [splitLinearRepresentation_apply,map_zero] at hg ⊢
    obtain ⟨r,W⟩ := h.centered_signed_window ρ η hg
    exact ⟨ρ g y,r,W,Metric.mem_ball_self (half_pos W.forward.picard.radiusPos)⟩

end Cannas.ActualCoisotropicAffine
