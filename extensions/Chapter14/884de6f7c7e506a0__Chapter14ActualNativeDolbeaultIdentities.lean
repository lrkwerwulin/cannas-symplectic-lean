import CannasHarness.Chapter14ActualNativeDolbeaultExpansion
import CannasHarness.Chapter14ActualNativeSmoothExteriorSquare

/-!
# Original p81 three differential identities on the same native types

Square-zero for the same smooth exterior supplies the zero sum of
the three actual grades. The intrinsic smooth projectors separate these
grades, yielding literal identities of the already bundled operators.
-/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1090000
noncomputable section

open ChartedSpace Module
open scoped ContDiff Manifold
namespace CannasHarness.Chapter14ActualComplexification

private theorem cx_actual_native_dolbeault_grades_separate {k : ℕ} (p : Fin (k+1)) :
    p.castSucc.castSucc ≠ p.succ.castSucc ∧
    p.castSucc.castSucc ≠ p.succ.succ ∧ p.succ.castSucc ≠ p.succ.succ := by
  refine ⟨?_, ?_, ?_⟩
  · intro h
    have hv := congrArg Fin.val h
    change p.val = p.val+1 at hv
    omega
  · intro h
    have hv := congrArg Fin.val h
    change p.val = p.val+1+1 at hv
    omega
  · intro h
    have hv := congrArg Fin.val h
    change p.val+1 = p.val+1+1 at hv
    omega

section
variable (E M : Type*) [NormedAddCommGroup E] [NormedSpace ℂ E] [NormedSpace ℝ E]
    [IsScalarTower ℝ ℂ E] [FiniteDimensional ℝ E]
    [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ,E) ∞ M]
variable {k : ℕ}

theorem cx_actual_native_dolbeault_identities_apply (p : Fin (k+1))
    (w : cxNativeCoeffTypeSections E M ∞ k p) :
    cxActualNativeBarPartialLinear E M p.castSucc (cxActualNativeBarPartialLinear E M p w) = 0 ∧
    cxActualNativeMixedDolbeaultLinear E M p w = 0 ∧
    cxActualNativePartialLinear E M p.succ (cxActualNativePartialLinear E M p w) = 0 := by
  have hD : cxActualNativeExteriorLinear E M (k+1)
      (cxActualNativeExteriorLinear E M k (cxActualNativeTypeInclusionLinear E M p w)) = 0 :=
    cx_actual_native_smooth_exterior_square_zero E M (cxActualNativeTypeInclusionLinear E M p w)
  have hsum := (cx_actual_native_dolbeault_expansion E M p w).symm.trans hD
  obtain ⟨h₀₁,h₀₂,h₁₂⟩ := cx_actual_native_dolbeault_grades_separate p
  exact cx_actual_native_three_pure_grades_separate E M h₀₁ h₀₂ h₁₂ _ _ _ hsum

theorem cx_actual_native_dolbeault_operator_identities (p : Fin (k+1)) :
    (cxActualNativeBarPartialLinear E M p.castSucc).comp (cxActualNativeBarPartialLinear E M p) = 0 ∧
    cxActualNativeMixedDolbeaultLinear E M p = 0 ∧
    (cxActualNativePartialLinear E M p.succ).comp (cxActualNativePartialLinear E M p) = 0 := by
  refine ⟨?_, ?_, ?_⟩
  · apply LinearMap.ext
    intro w
    exact (cx_actual_native_dolbeault_identities_apply E M p w).1
  · apply LinearMap.ext
    intro w
    exact (cx_actual_native_dolbeault_identities_apply E M p w).2.1
  · apply LinearMap.ext
    intro w
    exact (cx_actual_native_dolbeault_identities_apply E M p w).2.2

end

#print axioms cx_actual_native_dolbeault_identities_apply
#print axioms cx_actual_native_dolbeault_operator_identities

end CannasHarness.Chapter14ActualComplexification
