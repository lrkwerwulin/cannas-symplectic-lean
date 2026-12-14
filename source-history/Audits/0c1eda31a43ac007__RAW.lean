import CannasHarness.Chapter19ActualConservativePotentialDerivative
import Mathlib.Analysis.InnerProductSpace.PiL2

set_option autoImplicit false
set_option warningAsError true
noncomputable section
open Set
open scoped ContDiff RealInnerProductSpace Interval
open CannasHarness.Smooth.Ch19ConservativePotential

namespace CannasRawCh19Potential

abbrev V := EuclideanSpace ℝ (Fin 3)

private def literalWork (F : V → V) (γ : ℝ → V) (a b : ℝ) : ℝ :=
  ∫ t in a..b, ⟪F (γ t), derivWithin γ (Icc a b) t⟫

private def literalConservative (F : V → V) : Prop :=
  ∀ (γ η : ℝ → V) (a b c d : ℝ), a < b → c < d →
    ContDiffOn ℝ ∞ γ (Icc a b) → ContDiffOn ℝ ∞ η (Icc c d) →
    γ a = η c → γ b = η d → literalWork F γ a b = literalWork F η c d

private def literalErratumPotential (F : V → V) (p x : V) : ℝ :=
  -literalWork F (fun t : ℝ => p + t • (x - p)) 0 1

theorem literal_smooth_work_increment (F : V → V) (hF : Continuous F)
    (hP : literalConservative F) (p x h : V) :
    literalWork F (fun t : ℝ => p + t • (x+h-p)) 0 1 =
      literalWork F (fun t : ℝ => p + t • (x-p)) 0 1 +
        ∫ s in (0 : ℝ)..1, ⟪F (x+s • h),h⟫ :=
  actual_reference_work_increment hF hP p x h

theorem literal_original_corrected_derivative (F : V → V) (hF : Continuous F)
    (hp : literalConservative F) (p x : V) :
    HasFDerivAt (literalErratumPotential F p) (-(innerSL ℝ (F x))) x :=
  actual_corrected_potential_hasFDerivAt hF hp p x

theorem literal_original_force_sign (F : V → V) (hF : Continuous F)
    (hp : literalConservative F) (p x u : V) :
    ⟪F x,u⟫ = -(fderiv ℝ (literalErratumPotential F p) x) u := by
  have hd := congrArg (fun T : V →L[ℝ] ℝ => T u) (actual_force_eq_neg_potential_differential hF hp p x)
  exact hd

#print axioms literal_smooth_work_increment
#print axioms literal_original_corrected_derivative
#print axioms literal_original_force_sign

end CannasRawCh19Potential
