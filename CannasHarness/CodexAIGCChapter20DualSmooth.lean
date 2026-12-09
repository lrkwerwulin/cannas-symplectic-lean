import CannasHarness.CodexAIGCChapter20StabilityDiffeomorphism
import CannasHarness.CodexAIGCUnnumbered20LegendreDualValue

/-! # Smoothness of the dual on the stability set
Cannas da Silva Homework 15, physical PDF 134:b002–b003, the proof
referenced in §20.2 by PDF 130:b011. This verifies the separate claim
of smoothness, not Hessian positivity or dual involutivity. -/
set_option autoImplicit false
set_option warningAsError true
noncomputable section
open Set
open scoped ContDiff

namespace CannasHarness.Legendre.Ch20

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]

/-- The actual supremum-defined dual is C∞ on its exact open stability
domain. There is no presumed global extension of a local inverse. -/
theorem dualFunction_contDiffOn_stabilitySet (F : V → ℝ) (hF : HessianPositive F) :
    ContDiffOn ℝ ∞ (dualFunction F) (stabilitySet F) := by
  obtain ⟨e, _, ht, hm, _, he⟩ := transformDiffeomorphism F hF
  have he' : ContDiffOn ℝ ∞ e.symm (stabilitySet F) := ht ▸ he
  have h₁ := contDiffOn_id.clm_apply he'
  have h₂ := hF.1.comp_contDiffOn he'
  apply (h₁.sub h₂).congr
  intro ell hell
  exact dualFunction_eq_at_transformInverse F e ht hm ell hell

#print axioms dualFunction_contDiffOn_stabilitySet
end CannasHarness.Legendre.Ch20
