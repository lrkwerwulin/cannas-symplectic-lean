import CannasHarness.Chapter22ActualSO3GramAdjoint

set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Matrix
open scoped Matrix Matrix.Norms.Operator Manifold ContDiff Topology
namespace CannasHarness.RAW.Chapter22ActualSO3GramAdjoint

open CannasHarness.Chapter22ActualSO3GramIdentityChart
  CannasHarness.Chapter22ActualSO3GramAtlas
  CannasHarness.Chapter22ActualSO3GramAdjoint

attribute [local instance] actualSO3GramChartedSpace

private def entryProbe : NativeSkewDual :=
  ({ toFun := fun A : Skew ↦ A.val 1 0
     map_add' := fun _ _ ↦ rfl
     map_smul' := fun _ _ ↦ rfl } : Skew →ₗ[ℝ] ℝ).toContinuousLinearMap

/-- The literal continuous dual applied to the differential of true
inverse conjugation reads the inverse-oriented matrix coefficient. -/
theorem actual_inverse_conjugation_differential_probe (g : SO3) (A : Skew) :
    entryProbe
      (mfderiv (𝓘(ℝ,Skew)) (𝓘(ℝ,Skew))
        (fun h : Matrix.specialOrthogonalGroup (Fin 3) ℝ ↦ g⁻¹*h*g) 1 A) =
      ((g⁻¹).val * A.val * g.val) 1 0 := by
  have h : (fun h : SO3 ↦ g⁻¹*h*g) = actualSO3Conjugation g⁻¹ := by
    funext h
    simp [actualSO3Conjugation]
  rw [h]
  change (actualSO3Adjoint g⁻¹ A).val 1 0 = _
  rw [actualSO3Adjoint_matrix,inv_inv]

#print axioms actual_inverse_conjugation_differential_probe
end CannasHarness.RAW.Chapter22ActualSO3GramAdjoint
