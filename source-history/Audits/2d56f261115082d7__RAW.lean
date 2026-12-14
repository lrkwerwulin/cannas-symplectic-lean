import CannasHarness.Chapter25ActualSU2ReducibleTupleTransverse

set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
noncomputable section
open ComplexConjugate
open CannasHarness.Smooth.Ch25SU2
namespace CannasHarness.Independent.Ch25SU2

private abbrev M := Matrix (Fin 2) (Fin 2) ℂ
private abbrev S := ↥(Matrix.specialUnitaryGroup (Fin 2) ℂ)
private def D (z : Circle) : M := !![(z : ℂ),0;0,((z⁻¹ : Circle) : ℂ)]

private theorem torusMatrix (z : Circle) : (stockCircleTorus z).val = D z := by
  apply Matrix.ext
  intro i j
  fin_cases i <;> fin_cases j <;>
    simp [stockCircleTorus,phaseDiagonal,phaseDiagonalEntries,D]

theorem literal_stock_SU2_transverse_square_phase (z : Circle) (w : ℂ) :
    D z * !![0,w;-conj w,0] * D z⁻¹ =
      !![0,((z : ℂ)^2)*w;-conj (((z : ℂ)^2)*w),0] := by
  simpa only [torusMatrix,← map_inv stockCircleTorus,offDiagonalSkew] using
    stockSU2_diagonal_conjugates_transverse z w

theorem literal_stock_SU2_genus_three_tuple (z : Circle) (hz : z^2 ≠ 1) :
    let t := diagonalGenusThreeTuple z
    ((t.val 0).1.val = D z) ∧
    ((t.val 0).2 = 1) ∧ (t.val 1 = (1,1)) ∧ (t.val 2 = (1,1)) ∧
    ((t.val 0).1*(t.val 0).2*(t.val 0).1⁻¹*(t.val 0).2⁻¹) *
      ((t.val 1).1*(t.val 1).2*(t.val 1).1⁻¹*(t.val 1).2⁻¹) *
      ((t.val 2).1*(t.val 2).2*(t.val 2).1⁻¹*(t.val 2).2⁻¹) = 1 ∧
    (∀ g : S, g • t = t ↔ ∃ w : Circle, g.val = D w) := by
  dsimp only
  refine ⟨torusMatrix z,?_ ,?_ ,?_ ,(diagonalGenusThreeTuple z).property,?_⟩
  · rfl
  · rfl
  · rfl
  · intro g
    rw [diagonalGenusThreeTuple_stabilizer z hz g]
    constructor
    · rintro ⟨w,rfl⟩
      exact ⟨w,torusMatrix w⟩
    · rintro ⟨w,hw⟩
      exact ⟨w,Subtype.ext (hw.trans (torusMatrix w).symm)⟩

#print axioms literal_stock_SU2_transverse_square_phase
#print axioms literal_stock_SU2_genus_three_tuple
end CannasHarness.Independent.Ch25SU2
