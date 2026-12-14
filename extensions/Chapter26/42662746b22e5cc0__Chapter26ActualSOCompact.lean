import CannasHarness.Chapter26ActualSOIdentityCayleyAlgebra
import Mathlib.Topology.Instances.Matrix
import Mathlib.Topology.Instances.Real.Lemmas

/-! Compactness of the exact real determinant-one orthogonal matrix subtype
used by the translated Cayley atlas. This proof uses only its ambient
subspace topology and gives a literal coordinate bound. -/

namespace CannasHarness.Smooth.Ch26Orthogonal

open Matrix Set
variable {n : Type*} [Fintype n] [DecidableEq n]
local notation "Mat" => Matrix n n ℝ

theorem actualSO_mem_iff_closed_equations (A : Mat) :
    A ∈ Matrix.specialOrthogonalGroup n ℝ ↔ Aᵀ * A = 1 ∧ A.det = 1 := by
  rw [Matrix.mem_specialOrthogonalGroup_iff, Matrix.mem_orthogonalGroup_iff']

theorem actualSO_carrier_isClosed :
    IsClosed (Matrix.specialOrthogonalGroup n ℝ : Set Mat) := by
  have hm : Continuous (fun A : Mat => Aᵀ * A) := continuous_id.matrix_transpose.mul continuous_id
  have hd : Continuous (fun A : Mat => A.det) := continuous_id.matrix_det
  have he : {A : Mat | Aᵀ * A = 1} ∩ {A : Mat | A.det = 1} =
      (Matrix.specialOrthogonalGroup n ℝ : Set Mat) :=
    Set.ext fun A => (actualSO_mem_iff_closed_equations A).symm
  rw [← he]
  exact (isClosed_eq hm continuous_const).inter (isClosed_eq hd continuous_const)

theorem actualSO_column_norm_sq (Q : ActualSO n) (j : n) :
    ∑ i : n, (Q.val i j)^2 = 1 := by
  have h := (actualSO_mem_iff_closed_equations Q.val).mp Q.property
  have hj := congrArg (fun A : Mat => A j j) h.1
  simpa only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply_eq, pow_two] using hj

theorem actualSO_entry_mem_unit_interval (Q : ActualSO n) (i j : n) :
    Q.val i j ∈ Set.Icc (-1 : ℝ) 1 := by
  have hsq : (Q.val i j)^2 ≤ ∑ k : n, (Q.val k j)^2 :=
    Finset.single_le_sum (f := fun k : n => (Q.val k j)^2)
      (fun k _ => sq_nonneg (Q.val k j)) (Finset.mem_univ i)
  rw [actualSO_column_norm_sq Q j] at hsq
  exact abs_le.mp ((sq_le_one_iff_abs_le_one _).mp hsq)

theorem actualSO_carrier_isCompact :
    IsCompact (Matrix.specialOrthogonalGroup n ℝ : Set Mat) := by
  have hBox : IsCompact ((Set.Icc (-1 : ℝ) 1).matrix : Set Mat) := isCompact_Icc.matrix
  refine hBox.of_isClosed_subset actualSO_carrier_isClosed ?_
  intro A hA
  exact Set.mem_matrix.mpr fun i j => actualSO_entry_mem_unit_interval ⟨A,hA⟩ i j

theorem actualSO_compactSpace : CompactSpace (ActualSO n) :=
  isCompact_iff_compactSpace.mp actualSO_carrier_isCompact

#print axioms actualSO_carrier_isClosed
#print axioms actualSO_column_norm_sq
#print axioms actualSO_entry_mem_unit_interval
#print axioms actualSO_carrier_isCompact
#print axioms actualSO_compactSpace

end CannasHarness.Smooth.Ch26Orthogonal
