import CannasHarness.CodexAIGCChapter19ForceWork

/-! # Erratum-corrected mechanical potential
Cannas da Silva §19.1, physical PDF 121:b010–b012. The author's
December 10, 2022 errata for the 2006 text (PDF page 2, printed book
page 113, line 16 from bottom) corrects the sign in b010:
https://people.math.ethz.ch/~acannas/Papers/lsg_errata_website.pdf
The sign and reference-path independence are verified below.
The general Fréchet-derivative assertion is statement-only. -/
set_option autoImplicit false
set_option warningAsError true

noncomputable section
open scoped ContDiff
open Set

namespace CannasHarness.Smooth.Ch19Work

/-- The corrected mechanical potential is minus the work from the
reference point, not the work itself. -/
def mechanicalPotential (F : Configuration → Configuration)
    (p₀ q : Configuration) : ℝ :=
  -workFromReference F p₀ q

/-- Every admissible reference path gives the same signed potential. -/
theorem mechanicalPotential_eq_neg_pathWork (F : Configuration → Configuration)
    (hF : HasPathIndependentWork F) (p₀ q : Configuration)
    (γ : ℝ → Configuration) {a b : ℝ} (hab : a < b)
    (hγ : ContDiffOn ℝ ∞ γ (Icc a b)) (hstart : γ a = p₀) (hend : γ b = q) :
    mechanicalPotential F p₀ q = -pathWork F γ a b := by
  rw [mechanicalPotential, workFromReference_eq_pathWork F hF p₀ q γ hab hγ hstart hend]

/-- The differential giving the force in the printed Newton equation,
using the erratum's sign. No path-gluing or differentiability of
the constructed potential is assumed. -/
def mechanicalPotentialDerivativeStatement (F : Configuration → Configuration) : Prop :=
  Continuous F → HasPathIndependentWork F →
    ∀ p₀ q : Configuration, HasFDerivAt (mechanicalPotential F p₀)
      (-(innerSL ℝ (F q))) q

/-- If the differential assertion holds, the force at each point is
indeed minus the gradient (read as a Euclidean covector). -/
theorem force_eq_neg_potentialDifferential (F : Configuration → Configuration)
    (h : mechanicalPotentialDerivativeStatement F) (hc : Continuous F)
    (hp : HasPathIndependentWork F) (p₀ q : Configuration) :
    innerSL ℝ (F q) = -fderiv ℝ (mechanicalPotential F p₀) q := by
  rw [(h hc hp p₀ q).fderiv, neg_neg]

#print axioms mechanicalPotential
#print axioms mechanicalPotential_eq_neg_pathWork
#print axioms mechanicalPotentialDerivativeStatement
#print axioms force_eq_neg_potentialDifferential
end CannasHarness.Smooth.Ch19Work
