import CannasHarness.Chapter29ActualCanonicalPivotStockMark
set_option autoImplicit false
set_option quotPrecheck false
set_option warningAsError true
set_option maxHeartbeats 2600000
noncomputable section
open scoped BigOperators
namespace RawActualCanonicalPivotStockMark
open CannasHarness.Chapter28ActualRelativeMixedIntegerMarking

def rawSignedColumns : Unit⊕Unit→Fin 2→ℤ :=
  Sum.elim (fun _ i↦if i=0 then -1 else 1) (fun _ i↦if i=0 then 2 else 0)

theorem raw_independent_free_active_phases_signed (l h : Circle) :
    actualMixedIntegerMarking rawSignedColumns (fun _↦l,fun _↦h) 0=l⁻¹*h^2 := by
  simp [actualMixedIntegerMarking,rawSignedColumns,Fintype.prod_sum_type]
  exact zpow_natCast h 2

end RawActualCanonicalPivotStockMark
#print axioms CannasHarness.Chapter29ActualCanonicalPivotStockMark.actualBookPivotActiveFreeStockBasis_apply
#print axioms CannasHarness.Chapter29ActualCanonicalPivotStockMark.actualBookPivotActiveFreeStockPhase
#print axioms CannasHarness.Chapter29ActualCanonicalPivotStockMark.actualBookPivotStockPhase_surjective
#print axioms RawActualCanonicalPivotStockMark.raw_independent_free_active_phases_signed
