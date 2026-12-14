import CannasHarness.Chapter14ActualKernelImageQuotientReadout
import Mathlib.LinearAlgebra.Quotient.Basic

/-!
# The original restricted-boundary quotient map

The input linear map is actually on the two cycle spaces. Its
restriction on the denominators produces the canonical stock mapQ
on the same explicitly chosen quotient, with the literal class rule.
-/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 530000
noncomputable section

namespace CannasHarness.Chapter14ActualComplexification

section QuotientMap
variable {V W : Type*} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
variable (Z B : Submodule ℂ V) (Y A : Submodule ℂ W)

def cxActualExactBoundaryMap (L : Z →ₗ[ℂ] Y)
    (hL : ∀ u : Z, u.val ∈ B → (L u).val ∈ A) :
    cxActualExactBoundaryQuotient Z B →ₗ[ℂ] cxActualExactBoundaryQuotient Y A :=
  Submodule.mapQ (τ₁₂ := RingHom.id ℂ) (B.comap Z.subtype) (A.comap Y.subtype) L
    (fun u hu => hL u hu)

theorem cx_actual_exact_boundary_map_class (L : Z →ₗ[ℂ] Y)
    (hL : ∀ u : Z, u.val ∈ B → (L u).val ∈ A) (u : Z) :
    cxActualExactBoundaryMap Z B Y A L hL (cxActualExactBoundaryClass Z B u) =
      cxActualExactBoundaryClass Y A (L u) := rfl

theorem cx_actual_exact_boundary_maps_eq_of_classes
    (L K : cxActualExactBoundaryQuotient Z B →ₗ[ℂ] cxActualExactBoundaryQuotient Y A)
    (h : ∀ u : Z, L (cxActualExactBoundaryClass Z B u) = K (cxActualExactBoundaryClass Z B u)) :
    L = K := by
  apply LinearMap.ext
  intro v
  obtain ⟨u,rfl⟩ := cx_actual_exact_boundary_class_surjective Z B v
  exact h u

end QuotientMap

#print axioms cxActualExactBoundaryMap
#print axioms cx_actual_exact_boundary_map_class
#print axioms cx_actual_exact_boundary_maps_eq_of_classes

end CannasHarness.Chapter14ActualComplexification
