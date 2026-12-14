import CannasHarness.Chapter30MarkedActualPicardClosedClockJet
import CannasHarness.Chapter30MarkedActualReversePencil

/-! The literal reversed clock inherits the same true common
Banach ball and quarter estimates. On the actual signed Moser
pencil the reflected domain and field are the exact previously
verified reversed pencil, not newly postulated inverse dynamics. -/

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 400000

noncomputable section
namespace Cannas.ActualCoisotropicAffine
open Set
open scoped Topology

section ReflectedWindow
variable {X : Type} [NormedAddCommGroup X]
local notation "I" => (Icc (0 : ℝ) 1)
local notation "K" => (Icc (-1 : ℝ) 2)

def markedReverseClockDomain (D : Set (X × ℝ)) : Set (X × ℝ) :=
  (fun z : X × ℝ => (z.1,1-z.2)) ⁻¹' D

theorem MarkedPicardBallWindow.reverse_clock
    {F : X × ℝ → X} {D : Set (X × ℝ)} {c : X} {r : ℝ}
    (W : MarkedPicardBallWindow F D c r) :
    MarkedPicardBallWindow (markedReverseClockField F) (markedReverseClockDomain D) c r := by
  let ι : X × ℝ → X × ℝ := fun z => (z.1,1-z.2)
  have hι : Continuous ι := continuous_fst.prodMk (continuous_const.sub continuous_snd)
  have hMap : MapsTo ι (markedReverseClockDomain D) D := fun _ h => h
  have hCont : ContinuousOn (fun z : X × ℝ => F (ι z)) (markedReverseClockDomain D) :=
    W.continuous.comp hι.continuousOn hMap
  refine ⟨W.radiusPos,?_,hCont.neg,?_,?_⟩
  · intro z hz
    exact W.domain ⟨hz.1,markedClockReverse_mem hz.2⟩
  · intro p hp t ht
    rw [markedReverseClockField,norm_neg]
    exact W.speed p hp (1-t) (markedClockReverse_mem ht)
  · intro t ht p hp q hq
    let a := F (p,1-t)
    let b := F (q,1-t)
    change ‖-a - -b‖ ≤ (1/4:ℝ)*‖p-q‖
    have hE : -a - -b = -(a-b) := by abel
    rw [hE,norm_neg]
    exact W.spatialLip (1-t) (markedClockReverse_mem ht) p hp q hq

theorem marked_reverse_clock_preserves_actual_buffer {D : Set (X × ℝ)} {c : X} {r : ℝ}
    (h : Metric.closedBall c r ×ˢ K ⊆ D) :
    Metric.closedBall c r ×ˢ K ⊆ markedReverseClockDomain D := by
  intro z hz
  have ht : -1 ≤ z.2 ∧ z.2 ≤ 2 := hz.2
  exact h ⟨hz.1,⟨by linarith only [ht.2],by linarith only [ht.1]⟩⟩

end ReflectedWindow

section ExactSignedPencil
variable {E N : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup N] [NormedSpace ℝ N]
local notation "V" => (E × N)
local notation "Two" => (V [⋀^Fin 2]→L[ℝ] ℝ)
local notation "Cov" => (V →L[ℝ] ℝ)
local notation "K" => (Icc (-1 : ℝ) 2)

theorem marked_reverse_clock_domain_eq_actual_pencil (B δ : V → Two) (U : Set V) :
    markedReverseClockDomain (markedPencilLocus B δ U) =
      markedPencilLocus (markedReversePencilBase B δ) (-δ) U := by
  ext z
  change (z.1,1-z.2) ∈ markedPencilLocus B δ U ↔
    z ∈ markedPencilLocus (markedReversePencilBase B δ) (-δ) U
  exact (marked_reverse_pencil_locus_iff B δ U z.1 z.2).symm

theorem marked_actual_reverse_picard_ball {B δ : V → Two} {α : V → Cov} {U : Set V}
    {c : V} {r : ℝ} (W : MarkedPicardBallWindow (markedRelativeMoserVector B δ α)
      (markedPencilLocus B δ U) c r) :
    MarkedPicardBallWindow (markedRelativeMoserVector (markedReversePencilBase B δ) (-δ) (-α))
      (markedPencilLocus (markedReversePencilBase B δ) (-δ) U) c r := by
  rw [marked_reverse_relative_field_eq,← marked_reverse_clock_domain_eq_actual_pencil]
  exact W.reverse_clock

theorem marked_actual_reverse_picard_buffer {B δ : V → Two} {U : Set V} {c : V} {r : ℝ}
    (H : Metric.closedBall c r ×ˢ K ⊆ markedPencilLocus B δ U) :
    Metric.closedBall c r ×ˢ K ⊆ markedPencilLocus (markedReversePencilBase B δ) (-δ) U := by
  rw [← marked_reverse_clock_domain_eq_actual_pencil]
  exact marked_reverse_clock_preserves_actual_buffer H

end ExactSignedPencil
end Cannas.ActualCoisotropicAffine
