import CannasHarness.Chapter21ActualUnitaryOneCircle

set_option autoImplicit false
set_option warningAsError true
noncomputable section
open scoped Matrix.Norms.Elementwise
namespace CannasHarness.RawChapter21ActualUnitaryOneCircle
open CannasHarness.Chapter21ActualUnitaryOneCircle

def literalMatrixCircle : ↥(Matrix.unitaryGroup (Fin 1) ℂ) ≃ₜ
    Metric.sphere (0 : ℂ) 1 := actualUnitaryOneCircle

theorem literalMultiplicationAndAction (A B : ↥(Matrix.unitaryGroup (Fin 1) ℂ))
    (v : Fin 1 → ℂ) :
    (literalMatrixCircle (A * B)).val = (literalMatrixCircle A).val * (literalMatrixCircle B).val
    ∧ (Matrix.mulVec A.val v) 0 = (literalMatrixCircle A).val * v 0 :=
  ⟨actualUnitaryOneCircle_mul A B, actualUnitaryOne_mulVec A v⟩

#print axioms literalMatrixCircle
#print axioms literalMultiplicationAndAction
end CannasHarness.RawChapter21ActualUnitaryOneCircle
