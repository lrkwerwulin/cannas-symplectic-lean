import CannasHarness.Chapter20ActualOpenHamiltonianCovariance

/- Literal transport of the same Hamiltonian on the two true open bases. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false

open Set
open scoped ContDiff

namespace CannasHarness.RAW.Chapter20ActualOpenHamiltonianCovariance

open CannasHarness.Chapter20ActualOpenLegendreOverlap
open CannasHarness.Chapter20ActualLocalHamiltonian
open CannasHarness.Chapter20ActualOpenHamiltonianCovariance

variable {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y]

theorem raw_hamilton_value_and_smooth_on_actual_open_overlap
    (c : Overlap X Y) (F : X × X → ℝ) (hf : ContDiffOn ℝ ∞ F (c.e.source ×ˢ (univ : Set X)))
    (hb : ∀ x ∈ c.e.source,
      Function.Bijective (fun v : X => fderiv ℝ (fun w : X => F (x,w)) v))
    (hnd : ∀ z : X × X, z.1 ∈ c.e.source → ∃ B : X ≃L[ℝ] (X →L[ℝ] ℝ),
      fderiv ℝ (fun v : X => fderiv ℝ (fun w : X => F (z.1,w)) v) z.2 =
        B.toContinuousLinearMap) :
    let HNew := hamiltonianOn c.e.target (recharted c F)
      (fibersBijective_recharted c F hf hb)
    (∀ p : X × (X →L[ℝ] ℝ), p.1 ∈ c.e.source →
      HNew (c.e p.1, p.2.comp (fderiv ℝ (c.e.symm : Y → X) (c.e p.1))) =
        hamiltonianOn c.e.source F hb p) ∧
      ContDiffOn ℝ ∞ HNew (c.e.target ×ˢ (univ : Set (Y →L[ℝ] ℝ))) := by
  exact ⟨fun _ hp => actual_restricted_hamiltonian_commutes c F hf hb hp,
    actual_restricted_hamiltonian_smooth_target c F hf hb hnd⟩

#print axioms raw_hamilton_value_and_smooth_on_actual_open_overlap

end CannasHarness.RAW.Chapter20ActualOpenHamiltonianCovariance
