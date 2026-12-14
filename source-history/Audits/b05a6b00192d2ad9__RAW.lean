import CannasHarness.Chapter22ActualSO3CoadjointAngular

set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Matrix
open scoped Matrix Matrix.Norms.Operator ContDiff Manifold Topology
namespace CannasHarness.RAW.Chapter22ActualSO3CoadjointAngular

open CannasHarness.Chapter22ActualSO3GramIdentityChart
  CannasHarness.Chapter22ActualSO3GramAtlas
  CannasHarness.Chapter22ActualSO3GramAdjoint
  CannasHarness.Chapter22ActualSO3CotangentLift
  CannasHarness.Chapter22ActualSO3NativeAngular
  CannasHarness.Chapter22ActualSO3CoadjointAngular

attribute [local instance] actualSO3GramChartedSpace

/-- Check the exact inverse orientation by spelling out the
differential of the actual inverse conjugation in the RHS. -/
theorem original_angular_coadjoint_with_literal_inverse_conjugation
    (g : Matrix.specialOrthogonalGroup (Fin 3) ℝ) (q : NativeCotangent) :
    actualSO3AngularDual (nativeCotangentRotation g q) =
      (actualSO3AngularDual q).comp
        (mfderiv (𝓘(ℝ,Skew)) (𝓘(ℝ,Skew))
          (fun h : Matrix.specialOrthogonalGroup (Fin 3) ℝ ↦ g⁻¹*h*g) 1) := by
  have hg : (fun h : Matrix.specialOrthogonalGroup (Fin 3) ℝ ↦ g⁻¹*h*g) =
      actualSO3Conjugation g⁻¹ := by
    funext h
    simp [actualSO3Conjugation]
  rw [hg]
  exact actualSO3AngularDual_equivariant g q

#print axioms original_angular_coadjoint_with_literal_inverse_conjugation
end CannasHarness.RAW.Chapter22ActualSO3CoadjointAngular
