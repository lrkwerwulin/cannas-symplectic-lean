import CannasHarness.Chapter22ActualSO3AxialRiesz

set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Matrix
open scoped Matrix Matrix.Norms.Operator ContDiff Manifold Topology
namespace CannasHarness.RAW.Chapter22ActualSO3AxialRiesz

open CannasHarness.Chapter22ActualSO3CotangentLift
  CannasHarness.Chapter22ActualSO3GramAdjoint
  CannasHarness.Chapter22ActualSO3AxialRiesz

/-- Both actions of the actual original rotation, with the matrix's
literal mulVec rather than a new abstract vector representation. -/
theorem actual_Gram_adjoint_and_dual_are_literal_rotation
    (g : Matrix.specialOrthogonalGroup (Fin 3) ℝ) (x : Position) :
    actualSO3Adjoint g (actualAxialIdentification x) =
      actualAxialIdentification (WithLp.toLp 2 (g.val *ᵥ x.ofLp)) ∧
    actualSO3Coadjoint g (actualDualAxialIdentification x) =
      actualDualAxialIdentification (WithLp.toLp 2 (g.val *ᵥ x.ofLp)) :=
  ⟨actualAdjoint_is_original_rotation g x,actualCoadjoint_is_original_rotation g x⟩

#print axioms actual_Gram_adjoint_and_dual_are_literal_rotation
end CannasHarness.RAW.Chapter22ActualSO3AxialRiesz
