import CannasHarness.HW23ScalarExteriorDerivative
import Mathlib.Analysis.Calculus.DifferentialForm.Basic
import Mathlib.Geometry.Manifold.MFDeriv.FDeriv

/-! The zero-form comparison with Mathlib's native alternating
  exterior derivative. No sign normalization is imported from the book. -/
set_option autoImplicit false
set_option warningAsError true
noncomputable section
open scoped Manifold TensorProduct
open ExteriorAlgebra ContinuousAlternatingMap Polynomial

namespace CannasHarness.HW23
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem scalarDerivative_matches_extDeriv (f : E → ℝ) (p : E) :
    scalarDerivativeSection 𝓘(ℝ,E) E f p =
      ι ℝ ((extDeriv (fun x : E => constOfIsEmpty ℝ E (Fin 0) (f x)) p).toContinuousLinearMap
        (0 : Fin 1 → E) (0 : Fin 1)).toLinearMap := by
  rw [extDeriv_constOfIsEmpty, scalarDerivativeSection, mfderiv_eq_fderiv]
  congr 1

variable [MulAction Circle E]

theorem exteriorOnZero_matches_extDeriv
    (h : ∀ z : Circle, MDifferentiable 𝓘(ℝ,E) 𝓘(ℝ,E) (fun p : E => z • p))
    (a : invariantZero 𝓘(ℝ,E) E) (p : E) :
    (exteriorOnZero 𝓘(ℝ,E) E h a).val p =
      ι ℝ ((extDeriv (fun x : E => constOfIsEmpty ℝ E (Fin 0)
        (scalarFunction 𝓘(ℝ,E) E a x)) p).toContinuousLinearMap
          (0 : Fin 1 → E) (0 : Fin 1)).toLinearMap :=
  scalarDerivative_matches_extDeriv (scalarFunction 𝓘(ℝ,E) E a) p

#print axioms scalarDerivative_matches_extDeriv
#print axioms exteriorOnZero_matches_extDeriv

end CannasHarness.HW23
