import CannasHarness.Chapter20ActualLegendreHamiltonEquation

/- Literal original coordinate hypotheses and equations, without momentum abbreviations. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false

open scoped ContDiff

namespace CannasHarness.RAW.Chapter20ActualLegendreHamiltonEquation

open CannasHarness.Chapter20ActualJointLegendre
open CannasHarness.Chapter20ActualLegendreHamiltonEquation

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

theorem raw_original_cotangent_curve_iff
    (F : E × E → ℝ) (hf : ContDiff ℝ ∞ F)
    (hb : ∀ x : E, Function.Bijective (fun v : E => fderiv ℝ (fun w : E => F (x,w)) v))
    (hB : ∀ z : E × E, ∃ B : E ≃L[ℝ] (E →L[ℝ] ℝ),
      fderiv ℝ (fun v : E => fderiv ℝ (fun w : E => F (z.1,w)) v) z.2 =
        B.toContinuousLinearMap)
    (q : ℝ → E) (t : ℝ) (hq : DifferentiableAt ℝ q t) :
    (∃ u : E × (E →L[ℝ] ℝ),
      HasDerivAt
        (fun s => (q s, fderiv ℝ (fun w : E => F (q s,w)) (deriv q s))) u t ∧
      ∀ w : E × (E →L[ℝ] ℝ), w.2 u.1 - u.2 w.1 =
        fderiv ℝ (hamiltonian F hb)
          (q t, fderiv ℝ (fun v : E => F (q t,v)) (deriv q t)) w) ↔
    HasDerivAt (fun s => fderiv ℝ (fun v : E => F (q s,v)) (deriv q s))
      (fderiv ℝ (fun x : E => F (x,deriv q t)) (q t)) t :=
  actual_curve_hamilton_iff_euler_lagrange F hf hb hB q (deriv q) t hq.hasDerivAt

#print axioms raw_original_cotangent_curve_iff

end CannasHarness.RAW.Chapter20ActualLegendreHamiltonEquation
