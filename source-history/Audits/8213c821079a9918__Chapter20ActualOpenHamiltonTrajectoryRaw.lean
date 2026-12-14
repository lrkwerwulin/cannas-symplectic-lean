import CannasHarness.Chapter20ActualOpenHamiltonTrajectory

/- Literal audits of the same real-clock curve and its actual recharted lift. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false

open Set
open scoped ContDiff

namespace CannasHarness.RAW.Chapter20ActualOpenHamiltonTrajectory

open CannasHarness.Chapter20ActualOpenLegendreOverlap
open CannasHarness.Chapter20ActualLocalHamiltonian
open CannasHarness.Chapter20ActualOpenHamiltonianCovariance
open CannasHarness.Chapter20ActualOpenHamiltonVectorCovariance
open CannasHarness.Chapter20ActualOpenHamiltonTrajectory

variable {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y] [FiniteDimensional ℝ Y]

theorem raw_actual_phase_clock_both_directions
    (c : Overlap X Y) (F : X × X → ℝ)
    (hf : ContDiffOn ℝ ∞ F (c.e.source ×ˢ (univ : Set X)))
    (hb : FibersBijective c.e.source F) (hnd : FibersRegular c.e.source F)
    (S : Set ℝ) (p : ℝ → X × (X →L[ℝ] ℝ))
    (hS : ∀ t ∈ S, (p t).1 ∈ c.e.source) :
    let pNew : ℝ → Y × (Y →L[ℝ] ℝ) := fun t =>
      (c.e ((p t).1), (p t).2.comp (fderiv ℝ (c.e.symm : Y → X) (c.e ((p t).1))))
    (∀ t ∈ S, HasDerivWithinAt p
      (nativeHamiltonVector (fderiv ℝ (hamiltonianOn c.e.source F hb) (p t))) S t) ↔
    (∀ t ∈ S, HasDerivWithinAt pNew
      (nativeHamiltonVector (fderiv ℝ (newHamiltonian c F hf hb) (pNew t))) S t) :=
  actual_hamilton_trajectory_transport c F hf hb hnd S p (fun _ ht => ⟨hS _ ht,trivial⟩)

omit [FiniteDimensional ℝ X] [FiniteDimensional ℝ Y] in
theorem raw_actual_recharted_legendre_clock_velocity
    (c : Overlap X Y) (F : X × X → ℝ)
    (hf : ContDiffOn ℝ ∞ F (c.e.source ×ˢ (univ : Set X)))
    (S : Set ℝ) (q : ℝ → X) (hqU : MapsTo q S c.e.source)
    (hq : DifferentiableOn ℝ q S) (hS : UniqueDiffOn ℝ S)
    {t : ℝ} (ht : t ∈ S) :
    let y := c.e (q t)
    let w := derivWithin ((c.e : X → Y) ∘ q) S t
    let ξ := fderiv ℝ (fun v : X => F (q t,v)) (derivWithin q S t)
    fderiv ℝ (fun v : Y => F (c.e.symm y,fderiv ℝ (c.e.symm : Y → X) y v)) w =
      ξ.comp (fderiv ℝ (c.e.symm : Y → X) y) :=
  congrArg Prod.snd ((actual_recharted_legendre_clock_lift c F hf S q hqU hq hS) ht)

#print axioms raw_actual_phase_clock_both_directions
#print axioms raw_actual_recharted_legendre_clock_velocity

end CannasHarness.RAW.Chapter20ActualOpenHamiltonTrajectory
