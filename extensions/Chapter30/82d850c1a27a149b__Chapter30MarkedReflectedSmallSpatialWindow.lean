import CannasHarness.Chapter30MarkedActualJointC1
import CannasHarness.Chapter30MarkedActualSignedTimeOneGerm

/-! Reflect the actual signed vector field and its same small
spatial-derivative window. The cap is preserved because the
actual spatial derivative is minus its reflected counterpart. -/

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 350000

noncomputable section
namespace Cannas.ActualCoisotropicAffine
open Set
open scoped ContDiff Topology

section Reflected
variable {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
local notation "I" => (Icc (0 : ℝ) 1)

omit [NormedSpace ℝ X] in
theorem marked_reverse_spatial_domain_open {D : Set (X × ℝ)} (hD : IsOpen D) :
    IsOpen (markedReverseClockDomain D) :=
  hD.preimage (continuous_fst.prodMk (continuous_const.sub continuous_snd))

theorem marked_reverse_spatial_field_smooth {F : X × ℝ → X} {D : Set (X × ℝ)}
    (hF : ContDiffOn ℝ ∞ F D) :
    ContDiffOn ℝ ∞ (markedReverseClockField F) (markedReverseClockDomain D) := by
  let ι : X × ℝ → X × ℝ := fun z => (z.1,1-z.2)
  have hι : ContDiff ℝ ∞ ι := contDiff_fst.prodMk (contDiff_const.sub contDiff_snd)
  have hM : MapsTo ι (markedReverseClockDomain D) D := fun _ hz => hz
  exact (hF.comp hι.contDiffOn hM).neg

theorem marked_reverse_spatial_variation_at {F : X × ℝ → X} {D : Set (X × ℝ)}
    (hD : IsOpen D) (hF : ContDiffOn ℝ ∞ F D) {z : X × ℝ} (hz : z ∈ markedReverseClockDomain D) :
    markedSpatialVariation (markedReverseClockField F) z =
      -markedSpatialVariation F (z.1,1-z.2) := by
  have h1 := marked_spatial_variation_is_actual
    (marked_reverse_spatial_domain_open hD) (marked_reverse_spatial_field_smooth hF) hz
  have hz' : (z.1,1-z.2) ∈ D := hz
  have h2 := (marked_spatial_variation_is_actual hD hF hz').neg
  exact h1.unique h2

theorem MarkedSpatialSmallWindow.reflected_clock
    {F : X × ℝ → X} {D : Set (X × ℝ)} {c : X} {r : ℝ}
    (W : MarkedSpatialSmallWindow F D c r) :
    MarkedSpatialSmallWindow (markedReverseClockField F) (markedReverseClockDomain D) c r := by
  refine ⟨marked_reverse_spatial_domain_open W.domainOpen,
    marked_reverse_spatial_field_smooth W.fieldSmooth,W.picard.reverse_clock,?_⟩
  intro z hz
  have hZ : (z.1,1-z.2) ∈ Metric.closedBall c r ×ˢ I := ⟨hz.1,markedClockReverse_mem hz.2⟩
  rw [marked_reverse_spatial_variation_at W.domainOpen W.fieldSmooth (W.picard.domain hZ),norm_neg]
  exact W.opSmall (z.1,1-z.2) hZ

end Reflected

section LiteralSigned
variable {E N : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup N] [NormedSpace ℝ N]
local notation "V" => (E × N)
local notation "Two" => (V [⋀^Fin 2]→L[ℝ] ℝ)
local notation "Cov" => (V →L[ℝ] ℝ)

/-- The actual reversed signed pencil uses the original identical
radius and cap, not a new, independently shrunk entrance. -/
theorem marked_actual_reflected_spatial_window
    {B δ : V → Two} {α : V → Cov} {U : Set V} {c : V} {r : ℝ}
    (W : MarkedSpatialSmallWindow (markedRelativeMoserVector B δ α)
      (markedPencilLocus B δ U) c r) :
    MarkedSpatialSmallWindow (markedRelativeMoserVector (markedReversePencilBase B δ) (-δ) (-α))
      (markedPencilLocus (markedReversePencilBase B δ) (-δ) U) c r := by
  rw [marked_reverse_relative_field_eq,← marked_reverse_clock_domain_eq_actual_pencil]
  exact W.reflected_clock

end LiteralSigned
end Cannas.ActualCoisotropicAffine
