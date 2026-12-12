import CannasHarness.Chapter28ActualSignedMoserCylinder

set_option autoImplicit false
set_option warningAsError true
noncomputable section
open ContinuousAlternatingMap
open scoped ContDiff
namespace CannasHarness.RawActualSignedMoserCylinder
open CannasHarness.Chapter28ActualSignedMoserCylinder

/-- The physical signed cylinder has exact positive dt insertion
and the negative value after input reversal. For this concrete
rank-one covector the two ordered evaluations are not zero. -/
theorem literalCylinder_time_wedge_sign :
    let A : ℝ×ℝ→ℝ [⋀^Fin 2]→L[ℝ]ℝ := fun _↦0
    let α : ℝ→ℝ [⋀^Fin 1]→L[ℝ]ℝ := fun _↦
      ofSubsingleton ℝ ℝ ℝ (0:Fin 1) (ContinuousLinearMap.id ℝ ℝ)
    actualSignedCylinder A α (0,0) (Fin.cons (1,0) (fun _↦(0,2)))=2 ∧
      actualSignedCylinder A α (0,0) (Fin.cons (0,2) (fun _↦(1,0)))= -2 := by
  constructor <;> rw [actualSignedCylinder_eval] <;> norm_num

#print axioms literalCylinder_time_wedge_sign
end CannasHarness.RawActualSignedMoserCylinder
