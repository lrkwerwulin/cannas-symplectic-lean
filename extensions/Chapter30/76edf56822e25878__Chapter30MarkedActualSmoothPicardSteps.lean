import CannasHarness.Chapter30MarkedSmoothClosedClockIntegral

/-! Apply all-order clock integration to each actual finite Picard
step in its proven common path window. This does not pass derivatives
through the infinite Picard limit. -/

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 440000

noncomputable section
namespace Cannas.ActualCoisotropicAffine
open Set
open scoped ContDiff Topology

variable {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
local notation "I" => (Icc (0 : ℝ) 1)

theorem marked_picard_update_contDiffOn_infty
    {S : Set X} (hS : IsOpen S) {F : X × ℝ → X} {D : Set (X × ℝ)}
    (hF : ContDiffOn ℝ ∞ F D) {P : X × ℝ → X}
    (hP : ContDiffOn ℝ ∞ P (S ×ˢ I))
    (hMap : MapsTo (fun z : X × ℝ => (P z,z.2)) (S ×ˢ I) D) :
    ContDiffOn ℝ ∞ (fun z : X × ℝ => markedPicardUpdate F z.1 (fun t => P (z.1,t)) z.2) (S ×ˢ I) := by
  have hC := hF.comp (hP.prodMk contDiff_snd.contDiffOn) hMap
  have hJ := marked_clock_parameter_integral_contDiffOn_infty hS hC
  exact contDiff_fst.contDiffOn.add hJ

theorem MarkedSpatialSmallWindow.actual_finite_picard_steps_contDiffOn_infty
    {F : X × ℝ → X} {D : Set (X × ℝ)} {c : X} {r : ℝ}
    (W : MarkedSpatialSmallWindow F D c r) {S : Set X} (hS : IsOpen S)
    (hBall : S ⊆ Metric.closedBall c (r/2)) (n : ℕ) :
    ContDiffOn ℝ ∞ (fun z : X × ℝ => markedPicardSteps F z.1 n z.2) (S ×ˢ I) := by
  induction n with
  | zero => exact contDiff_fst.contDiffOn
  | succ n ih =>
    let P : X × ℝ → X := fun z => markedPicardSteps F z.1 n z.2
    have hM : MapsTo (fun z : X × ℝ => (P z,z.2)) (S ×ˢ I) D := fun z hz =>
      W.picard.path_in_domain (W.picard.steps_path (hBall hz.1) n) hz.2
    have hP : ContDiffOn ℝ ∞ P (S ×ˢ I) := ih
    have hNext : ContDiffOn ℝ ∞
        (fun z : X × ℝ => markedPicardUpdate F z.1 (fun t => P (z.1,t)) z.2) (S ×ˢ I) :=
      marked_picard_update_contDiffOn_infty (F := F) (D := D) (P := P) hS W.fieldSmooth hP hM
    have hEq : (fun z : X × ℝ => markedPicardSteps F z.1 (n+1) z.2) =
        fun z => markedPicardUpdate F z.1 (fun t => P (z.1,t)) z.2 := by
      funext z
      rw [marked_picard_steps_succ]
    change ContDiffOn ℝ ∞ (fun z : X × ℝ => markedPicardSteps F z.1 (n+1) z.2) (S ×ˢ I)
    rw [hEq]
    exact hNext

end Cannas.ActualCoisotropicAffine
