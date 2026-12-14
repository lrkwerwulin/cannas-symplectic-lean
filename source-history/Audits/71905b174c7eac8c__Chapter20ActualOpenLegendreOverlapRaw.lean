import CannasHarness.Chapter20ActualOpenLegendreOverlap

/- Literal audits on the actual non-global coordinate overlap. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false

open Set
open scoped ContDiff

namespace CannasHarness.RAW.Chapter20ActualOpenLegendreOverlap

open CannasHarness.Chapter20ActualOpenLegendreOverlap

variable {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y]

theorem raw_inverse_derivative_on_chart_source
    (e : OpenPartialHomeomorph X Y)
    (hs : ContDiffOn ℝ ∞ (e : X → Y) e.source)
    (ht : ContDiffOn ℝ ∞ (e.symm : Y → X) e.target)
    {x : X} (hx : x ∈ e.source) (u : X) :
    fderiv ℝ (e.symm : Y → X) (e x) (fderiv ℝ (e : X → Y) x u) = u :=
  (Overlap.mk e hs ht).backward_forward_apply hx u

theorem raw_actual_local_momentum_covariance
    (e : OpenPartialHomeomorph X Y)
    (hs : ContDiffOn ℝ ∞ (e : X → Y) e.source)
    (ht : ContDiffOn ℝ ∞ (e.symm : Y → X) e.target)
    (F : X × X → ℝ) (hF : ContDiffOn ℝ ∞ F (e.source ×ˢ (univ : Set X)))
    {y : Y} (hy : y ∈ e.target) (w : Y) :
    fderiv ℝ (fun v : Y => F (e.symm y, fderiv ℝ (e.symm : Y → X) y v)) w =
      (fderiv ℝ (fun v : X => F (e.symm y,v)) (fderiv ℝ (e.symm : Y → X) y w)).comp
        (fderiv ℝ (e.symm : Y → X) y) :=
  (Overlap.mk e hs ht).actual_momentum_on_target F hF hy w

#print axioms raw_inverse_derivative_on_chart_source
#print axioms raw_actual_local_momentum_covariance

end CannasHarness.RAW.Chapter20ActualOpenLegendreOverlap
