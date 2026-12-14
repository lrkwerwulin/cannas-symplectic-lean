import CannasHarness.Chapter26ActualSUCompact

/-! Standalone literal checks, on the special unitary group itself rather
than a compact orbit, the unitary group, or the tangent matrix model. -/

namespace CannasRaw.Ch26ActualSUCompact

open Matrix
open scoped Matrix
open CannasHarness.Smooth.Ch26SpecialUnitary

variable (n : Type*) [Fintype n] [DecidableEq n]

theorem literalSUCompact : CompactSpace (Matrix.specialUnitaryGroup n ℂ) :=
  actualSU_group_compactSpace

theorem literalClosedCompactUnitaryDetOne :
    IsClosed {A : Matrix n n ℂ | Aᴴ * A = 1 ∧ A.det = 1} ∧
    IsCompact {A : Matrix n n ℂ | Aᴴ * A = 1 ∧ A.det = 1} := by
  have h : {A : Matrix n n ℂ | Aᴴ * A = 1 ∧ A.det = 1} =
      (Matrix.specialUnitaryGroup n ℂ : Set (Matrix n n ℂ)) :=
    Set.ext fun A => (actualSU_group_mem_iff A).symm
  rw [h]
  exact ⟨actualSU_group_carrier_isClosed, actualSU_group_carrier_isCompact⟩

theorem literalSUColumns (A : Matrix n n ℂ) (h : Aᴴ * A = 1) (hd : A.det = 1) (j : n) :
    ∑ i : n, ‖A i j‖^2 = 1 :=
  actualSU_group_column_norm_sq ⟨A, (actualSU_group_mem_iff A).mpr ⟨h,hd⟩⟩ j

theorem literalSUEntry (A : Matrix n n ℂ) (h : Aᴴ * A = 1) (hd : A.det = 1) (i j : n) :
    ‖A i j‖ ≤ 1 :=
  actualSU_group_entry_norm_le ⟨A, (actualSU_group_mem_iff A).mpr ⟨h,hd⟩⟩ i j

#print axioms literalSUCompact
#print axioms literalClosedCompactUnitaryDetOne
#print axioms literalSUColumns
#print axioms literalSUEntry

end CannasRaw.Ch26ActualSUCompact
