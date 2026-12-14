import CannasHarness.Chapter26ActualSOCompact

/-! Independent literal matrix carrier and inherited-topology checks. -/

namespace CannasRaw.Ch26ActualSOCompact

open Matrix
open CannasHarness.Smooth.Ch26Orthogonal

variable (n : Type*) [Fintype n] [DecidableEq n]

theorem literalSOCompact : CompactSpace (Matrix.specialOrthogonalGroup n ℝ) :=
  actualSO_compactSpace

theorem literalClosedCompactOrthogonalDetOne :
    IsClosed {A : Matrix n n ℝ | Aᵀ * A = 1 ∧ A.det = 1} ∧
    IsCompact {A : Matrix n n ℝ | Aᵀ * A = 1 ∧ A.det = 1} := by
  have h : {A : Matrix n n ℝ | Aᵀ * A = 1 ∧ A.det = 1} =
      (Matrix.specialOrthogonalGroup n ℝ : Set (Matrix n n ℝ)) :=
    Set.ext (fun A => (actualSO_mem_iff_closed_equations A).symm)
  rw [h]
  exact ⟨actualSO_carrier_isClosed, actualSO_carrier_isCompact⟩

theorem literalSOColumnsSquared (A : Matrix n n ℝ) (h : Aᵀ * A = 1) (hd : A.det = 1)
    (j : n) : ∑ i : n, (A i j)^2 = 1 :=
  actualSO_column_norm_sq ⟨A, (actualSO_mem_iff_closed_equations A).mpr ⟨h,hd⟩⟩ j

theorem literalSOEntryBounds (A : Matrix n n ℝ) (h : Aᵀ * A = 1) (hd : A.det = 1)
    (i j : n) : -1 ≤ A i j ∧ A i j ≤ 1 :=
  actualSO_entry_mem_unit_interval ⟨A, (actualSO_mem_iff_closed_equations A).mpr ⟨h,hd⟩⟩ i j

#print axioms literalSOCompact
#print axioms literalClosedCompactOrthogonalDetOne
#print axioms literalSOColumnsSquared
#print axioms literalSOEntryBounds

end CannasRaw.Ch26ActualSOCompact
