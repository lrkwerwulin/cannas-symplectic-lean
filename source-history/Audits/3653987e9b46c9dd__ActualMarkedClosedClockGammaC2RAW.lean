import CannasHarness.Chapter30MarkedActualSignedClosedClockGammaC2

set_option autoImplicit false
set_option warningAsError true
set_option synthInstance.maxSize 512
set_option synthInstance.maxHeartbeats 3000
set_option maxHeartbeats 340000

noncomputable section
namespace Cannas.ActualCoisotropicAffine
open Set
open scoped ContDiff

local notation "I" => (Icc (0 : ℝ) 1)
local notation "J" => (Ioo (0 : ℝ) 1)
local notation "K" => (Icc (-1 : ℝ) 2)

section Explicit
variable {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
local notation "Box(" c "," r ")" => (Set.prod (Metric.closedBall c (r/2)) I)

/-- Both literal clock endpoints have genuine joint C² within the
same closed box, never an unrestricted clock assertion here. -/
example {F : X × ℝ → X} {D : Set (X × ℝ)} {c p : X} {r : ℝ}
    (W : MarkedSpatialSmallWindow F D c r) (hp : p ∈ Metric.closedBall c (r/2)) :
    ContDiffWithinAt ℝ 2 (fun z : X × ℝ => markedPicardLimit F z.1 z.2) Box(c,r) (p,0) ∧
      ContDiffWithinAt ℝ 2 (fun z : X × ℝ => markedPicardLimit F z.1 z.2) Box(c,r) (p,1) :=
  ⟨W.selected_clock_contDiffOn_two (p,0) ⟨hp,by norm_num⟩,
   W.selected_clock_contDiffOn_two (p,1) ⟨hp,by norm_num⟩⟩

/-- The literal final-clock slice is C² as a spatial map on the
actual closed half-ball. -/
example {F : X × ℝ → X} {D : Set (X × ℝ)} {c : X} {r : ℝ}
    (W : MarkedSpatialSmallWindow F D c r) :
    ContDiffOn ℝ 2 (fun p => markedPicardLimit F p 1) (Metric.closedBall c (r/2)) :=
  W.selected_fixed_clock_contDiffOn_two (by norm_num)

end Explicit

section OriginalSigned
variable {G : Type} [Group G] [TopologicalSpace G] [CompactSpace G] {E N : Type}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  [NormedAddCommGroup N] [NormedSpace ℝ N] [CompleteSpace N]
  (ρ : G →* E ≃L[ℝ] E) (η : G →* N ≃L[ℝ] N)
local notation "V" => (E × N)
local notation "RR" => (splitLinearRepresentation ρ η)
local notation "Two" => (V [⋀^Fin 2]→L[ℝ] ℝ)
local notation "Cov" => (V →L[ℝ] ℝ)

/-- No C² or smoother endpoint is supplied. Test the genuine two
unrestricted statements separately: on the interior joint clock
and at the fixed terminal time as an initial-point map. -/
example (hρ : Continuous (fun q : G × E => ρ q.1 q.2))
    (hη : Continuous (fun q : G × N => η q.1 q.2))
    {O : Set V} {B δ : V → Two} {α : V → Cov}
    (h : MarkedActualMoserPencilData ρ η O B δ α)
    {x : E} (hx : (x,(0:N)) ∈ O) (hFix : ∀ g : G, ρ g x = x) :
    let c : V := (x,0)
    let F := markedRelativeMoserVector B δ α
    let D := markedPencilLocus B δ (markedRadialCore O)
    ∃ r : ℝ, MarkedSpatialSmallWindow F D c r ∧ Metric.closedBall c r ×ˢ K ⊆ D ∧
      IsOpen (markedInvariantCurveEntry RR c r) ∧ c ∈ markedInvariantCurveEntry RR c r ∧
      ContDiffOn ℝ 2 (fun z : V × ℝ => markedPicardLimit F z.1 z.2)
        (markedInvariantCurveEntry RR c r ×ˢ I) ∧
      (∀ z ∈ markedInvariantCurveEntry RR c r ×ˢ J,
        ContDiffAt ℝ 2 (fun w : V × ℝ => markedPicardLimit F w.1 w.2) z) ∧
      ∀ p ∈ markedInvariantCurveEntry RR c r,
        ContDiffAt ℝ 2 (fun q => markedPicardLimit F q 1) p := by
  dsimp only
  obtain ⟨r,W,hD,hOpen,hMem,hC⟩ :=
    exists_actual_marked_closed_clock_gamma_C2 ρ η hρ hη h hx hFix
  exact ⟨r,W,hD,hOpen,hMem,hC.withinClosedClock,hC.openClock,hC.fixedClock 1 (by norm_num)⟩

end OriginalSigned

#print axioms MarkedSpatialSmallWindow.selected_operator_clock_contDiffOn_one
#print axioms MarkedSpatialSmallWindow.selected_clock_velocity_contDiffOn_one
#print axioms MarkedSpatialSmallWindow.selected_clock_differential_contDiffOn_one
#print axioms MarkedSpatialSmallWindow.selected_clock_contDiffOn_two
#print axioms MarkedSpatialSmallWindow.selected_fixed_clock_contDiffOn_two
#print axioms MarkedSpatialSmallWindow.selected_closed_clock_C2_on_open_entry
#print axioms exists_actual_marked_closed_clock_gamma_C2

end Cannas.ActualCoisotropicAffine
