import CannasHarness.Chapter20ActualLegendreCoordinateChange

/- Literal audits of the original coordinate formulas. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false

open scoped ContDiff

namespace CannasHarness.RAW.Chapter20ActualLegendreCoordinateChange

open CannasHarness.Chapter20ActualJointLegendre
open CannasHarness.Chapter20ActualLegendreCoordinateChange

variable {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y]

theorem raw_original_momentum_chart_change
    (e : X ≃ Y) (he : ContDiff ℝ ∞ (e : X → Y))
    (hi : ContDiff ℝ ∞ (e.symm : Y → X)) (F : X × X → ℝ)
    (hF : Differentiable ℝ F) (y w : Y) :
    fderiv ℝ (fun v : Y => F (e.symm y, fderiv ℝ (e.symm : Y → X) y v)) w =
      (fderiv ℝ (fun v : X => F (e.symm y,v))
        (fderiv ℝ (e.symm : Y → X) y w)).comp (fderiv ℝ (e.symm : Y → X) y) :=
  (Change.mk e he hi).momentum_new F hF (y,w)

theorem raw_original_cotangent_chart_canonical
    (e : X ≃ Y) (he : ContDiff ℝ ∞ (e : X → Y))
    (hi : ContDiff ℝ ∞ (e.symm : Y → X))
    (z u v : X × (X →L[ℝ] ℝ)) :
    let K : X × (X →L[ℝ] ℝ) → Y × (Y →L[ℝ] ℝ) := fun t =>
      (e t.1, t.2.comp (fderiv ℝ (e.symm : Y → X) (e t.1)))
    ((fderiv ℝ K z) v).2 (((fderiv ℝ K z) u).1) -
      ((fderiv ℝ K z) u).2 (((fderiv ℝ K z) v).1) =
        v.2 u.1 - u.2 v.1 :=
  (Change.mk e he hi).canonical_cotangent_actual_pullback z u v

#print axioms raw_original_momentum_chart_change
#print axioms raw_original_cotangent_chart_canonical

end CannasHarness.RAW.Chapter20ActualLegendreCoordinateChange
