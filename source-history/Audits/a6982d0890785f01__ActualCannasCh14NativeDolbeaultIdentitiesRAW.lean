import CannasHarness.Chapter14ActualNativeDolbeaultIdentities

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1140000
noncomputable section

open ChartedSpace Module
open scoped ContDiff Manifold
namespace ActualCannasCh14NativeDolbeaultIdentitiesRAW
open CannasHarness.Chapter14ActualComplexification

section
variable (E M : Type*) [NormedAddCommGroup E] [NormedSpace ℂ E] [NormedSpace ℝ E]
    [IsScalarTower ℝ ℂ E] [FiniteDimensional ℝ E]
    [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ,E) ∞ M]
variable {k : ℕ}

theorem actual_original_three_operators (p : Fin (k+1)) :
    (cxActualNativeBarPartialLinear E M p.castSucc).comp (cxActualNativeBarPartialLinear E M p) = 0 ∧
    (cxActualNativeBarPartialLinear E M p.succ).comp (cxActualNativePartialLinear E M p) +
      (cxActualNativeRegradeLinear E M (cx_actual_native_cross_grade_eq p).symm).comp
        ((cxActualNativePartialLinear E M p.castSucc).comp (cxActualNativeBarPartialLinear E M p))
      = 0 ∧
    (cxActualNativePartialLinear E M p.succ).comp (cxActualNativePartialLinear E M p) = 0 :=
  cx_actual_native_dolbeault_operator_identities E M p

theorem actual_original_mixed_native_field (p : Fin (k+1))
    (w : cxNativeCoeffTypeSections E M ∞ k p) :
    (cxActualNativePartial E M (cxActualNativeBarPartial E M w)).val +
      (cxActualNativeBarPartial E M (cxActualNativePartial E M w)).val = 0 := by
  have h := congrArg (fun v : cxNativeCoeffTypeSections E M ∞ (k+2) p.succ.castSucc => v.val)
    (cx_actual_native_dolbeault_identities_apply E M p w).2.1
  exact (add_comm _ _).trans h

theorem actual_original_diagonal_fields (p : Fin (k+1))
    (w : cxNativeCoeffTypeSections E M ∞ k p) :
    cxActualNativeBarPartial E M (cxActualNativeBarPartial E M w) = 0 ∧
    cxActualNativePartial E M (cxActualNativePartial E M w) = 0 :=
  ⟨(cx_actual_native_dolbeault_identities_apply E M p w).1,
    (cx_actual_native_dolbeault_identities_apply E M p w).2.2⟩

end

#print axioms actual_original_three_operators
#print axioms actual_original_mixed_native_field
#print axioms actual_original_diagonal_fields

end ActualCannasCh14NativeDolbeaultIdentitiesRAW
