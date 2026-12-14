import CannasHarness.Chapter14ActualNativeTypedExteriorLinear

/-!
# Exact intrinsic smooth projectors detect three distinct pure grades

The native direct sum is the actual AT sum of smooth type sections. A
single true typed section contributes exactly its inclusion; applying
the known unique direct decomposition computes every native projector.
-/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1060000
noncomputable section

open ChartedSpace Module
open scoped ContDiff Manifold BigOperators
namespace CannasHarness.Chapter14ActualComplexification

section
variable (E M : Type*) [NormedAddCommGroup E] [NormedSpace ℂ E] [NormedSpace ℝ E]
    [IsScalarTower ℝ ℂ E] [FiniteDimensional ℝ E]
    [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ,E) ∞ M]
variable {k : ℕ}

omit [IsManifold 𝓘(ℂ,E) ∞ M] in
theorem cx_actual_native_type_sum_single (r : Fin (k+1))
    (u : cxNativeCoeffTypeSections E M ∞ k r) :
    cxNativeCoeffTypeSum E M ∞ k (Pi.single r u) =
      cxActualNativeTypeInclusionLinear E M r u := by
  classical
  let a : cxNativeCoeffTypeFamily E M ∞ k := Pi.single r u
  apply Subtype.ext
  change (∑ j : Fin (k+1), (a j).val) = u.val
  rw [Fintype.sum_eq_single r]
  · simp [a]
  · intro j hj
    have hz : a j = 0 := by
      unfold a
      rw [Pi.single_eq_of_ne hj]
    rw [hz, Submodule.coe_zero]

theorem cx_actual_native_type_projection_single (r s : Fin (k+1))
    (u : cxNativeCoeffTypeSections E M ∞ k r) :
    cxActualNativeTypeProjectionLinear E M s (cxActualNativeTypeInclusionLinear E M r u) =
      (Pi.single r u : cxNativeCoeffTypeFamily E M ∞ k) s := by
  classical
  have H := cx_native_coeff_type_unique E M (cxActualNativeTypeInclusionLinear E M r u)
    (Pi.single r u) (congrArg Subtype.val (cx_actual_native_type_sum_single E M r u))
  exact (congrFun H s).symm

theorem cx_actual_native_type_projection_same (r : Fin (k+1))
    (u : cxNativeCoeffTypeSections E M ∞ k r) :
    cxActualNativeTypeProjectionLinear E M r (cxActualNativeTypeInclusionLinear E M r u) = u := by
  rw [cx_actual_native_type_projection_single E M r r u, Pi.single_eq_same]

theorem cx_actual_native_type_projection_other (r s : Fin (k+1)) (hs : s ≠ r)
    (u : cxNativeCoeffTypeSections E M ∞ k r) :
    cxActualNativeTypeProjectionLinear E M s (cxActualNativeTypeInclusionLinear E M r u) = 0 := by
  rw [cx_actual_native_type_projection_single E M r s u, Pi.single_eq_of_ne hs]

theorem cx_actual_native_three_pure_grades_separate {p q r : Fin (k+1)}
    (hpq : p ≠ q) (hpr : p ≠ r) (hqr : q ≠ r)
    (u : cxNativeCoeffTypeSections E M ∞ k p) (v : cxNativeCoeffTypeSections E M ∞ k q)
    (w : cxNativeCoeffTypeSections E M ∞ k r)
    (h : cxActualNativeTypeInclusionLinear E M p u + cxActualNativeTypeInclusionLinear E M q v +
      cxActualNativeTypeInclusionLinear E M r w = 0) :
    u = 0 ∧ v = 0 ∧ w = 0 := by
  constructor
  · simpa only [map_add, map_zero,
      cx_actual_native_type_projection_same E M p u,
      cx_actual_native_type_projection_other E M q p hpq v,
      cx_actual_native_type_projection_other E M r p hpr w, add_zero] using
        congrArg (cxActualNativeTypeProjectionLinear E M p) h
  constructor
  · simpa only [map_add, map_zero,
      cx_actual_native_type_projection_other E M p q hpq.symm u,
      cx_actual_native_type_projection_same E M q v,
      cx_actual_native_type_projection_other E M r q hqr w, zero_add, add_zero] using
        congrArg (cxActualNativeTypeProjectionLinear E M q) h
  · simpa only [map_add, map_zero,
      cx_actual_native_type_projection_other E M p r hpr.symm u,
      cx_actual_native_type_projection_other E M q r hqr.symm v,
      cx_actual_native_type_projection_same E M r w, zero_add] using
        congrArg (cxActualNativeTypeProjectionLinear E M r) h

end

#print axioms cx_actual_native_type_sum_single
#print axioms cx_actual_native_type_projection_single
#print axioms cx_actual_native_type_projection_same
#print axioms cx_actual_native_type_projection_other
#print axioms cx_actual_native_three_pure_grades_separate

end CannasHarness.Chapter14ActualComplexification
