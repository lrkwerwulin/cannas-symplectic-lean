import Mathlib.LinearAlgebra.Quotient.Defs
import Mathlib.Analysis.Complex.Basic

/-!
# The stock submodule quotient at an explicitly selected image

Write its type and class map with the canonical quotient instance.
This keeps the quotient equalities literal and works before imposing
any particular native smooth-type space.
-/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 370000
noncomputable section

namespace CannasHarness.Chapter14ActualComplexification
section
variable {V : Type*} [AddCommGroup V] [Module ℂ V] (Z B : Submodule ℂ V)

abbrev cxActualExactBoundaryQuotient : Type _ :=
  @HasQuotient.Quotient ↥Z (Submodule ℂ ↥Z) (Submodule.hasQuotient (R := ℂ) (M := ↥Z))
    (B.comap Z.subtype)

def cxActualExactBoundaryClass : Z →ₗ[ℂ] cxActualExactBoundaryQuotient Z B :=
  Submodule.mkQ (R := ℂ) (M := ↥Z) (B.comap Z.subtype)

theorem cx_actual_exact_boundary_class_surjective :
    Function.Surjective (cxActualExactBoundaryClass Z B) :=
  Submodule.mkQ_surjective (R := ℂ) (M := ↥Z) (B.comap Z.subtype)

theorem cx_actual_exact_boundary_class_eq_iff (u v : Z) :
    cxActualExactBoundaryClass Z B u = cxActualExactBoundaryClass Z B v ↔ u.val - v.val ∈ B :=
  Submodule.Quotient.eq (R := ℂ) (M := ↥Z) (B.comap Z.subtype)

theorem cx_actual_exact_boundary_class_zero_iff (u : Z) :
    cxActualExactBoundaryClass Z B u = 0 ↔ u.val ∈ B :=
  Submodule.Quotient.mk_eq_zero (R := ℂ) (M := ↥Z) (B.comap Z.subtype)

end

#print axioms cxActualExactBoundaryQuotient
#print axioms cxActualExactBoundaryClass
#print axioms cx_actual_exact_boundary_class_surjective
#print axioms cx_actual_exact_boundary_class_eq_iff
#print axioms cx_actual_exact_boundary_class_zero_iff

end CannasHarness.Chapter14ActualComplexification
