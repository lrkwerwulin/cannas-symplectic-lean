import CannasHarness.Chapter28ActualStockProperPeriodComplement
set_option autoImplicit false
set_option warningAsError true
set_option quotPrecheck false
noncomputable section
open Set Function LinearMap Module
open CannasHarness.Chapter28SaturatedIntegralPeriodSplit
open CannasHarness.Chapter28ActualIntegralPeriodBasisExtension
open CannasHarness.Chapter28StockProperPeriodSaturation
open CannasHarness.Chapter28ActualStockIntegerBasisRealification
open CannasHarness.Chapter28ActualStockProperPeriodComplement
namespace RawProperPeriodLattice

def originalDiagonal : Submodule ℝ (Fin 2 → ℝ) :=
  LinearMap.ker ((LinearMap.proj (R:=ℝ) (φ:=fun _ : Fin 2 => ℝ) 0) -
     (LinearMap.proj (R:=ℝ) (φ:=fun _ : Fin 2 => ℝ) 1))

theorem diag_one_mem : (fun _ : Fin 2 => (1:ℤ)) ∈ stockProperPeriodSubmodule originalDiagonal := by
  rw [stockProperPeriodSubmodule_mem]
  change stockIntegralPeriodCast (fun _ : Fin 2 => (1:ℤ)) 0 -
    stockIntegralPeriodCast (fun _ : Fin 2 => (1:ℤ)) 1 = 0
  norm_num [stockIntegralPeriodCast_apply]

theorem off_diagonal_not_mem : (fun i : Fin 2 => if i=0 then (1:ℤ) else 0) ∉
    stockProperPeriodSubmodule originalDiagonal := by
  intro h
  rw [stockProperPeriodSubmodule_mem] at h
  change stockIntegralPeriodCast (fun i : Fin 2 => if i=0 then (1:ℤ) else 0) 0 -
    stockIntegralPeriodCast (fun i : Fin 2 => if i=0 then (1:ℤ) else 0) 1 = 0 at h
  have hn : (1:Fin 2)≠0 := by decide
  norm_num [stockIntegralPeriodCast_apply,hn] at h

example (u : Fin 2 → ℤ) (h : (2:ℤ) • u ∈ stockProperPeriodSubmodule originalDiagonal) :
    u ∈ stockProperPeriodSubmodule originalDiagonal :=
  stockProperPeriodSubmodule_saturated originalDiagonal 2 (by norm_num) u h

example (v : Fin 2 → ℝ) :
    (actualStockBasisRealCoordinates (Pi.basisFun ℤ (Fin 2))).symm
      (actualStockBasisRealCoordinates (Pi.basisFun ℤ (Fin 2)) v) = v :=
  LinearEquiv.symm_apply_apply _ _

example (i : Fin 2) :
    actualStockBasisRealification (Pi.basisFun ℤ (Fin 2)) i =
      stockIntegralPeriodCast (Pi.basisFun ℤ (Fin 2) i) :=
  actualStockBasisRealification_apply _ i

example {I : Type} (b : Basis I ℤ (stockProperPeriodSubmodule originalDiagonal)) :
    ∃ (J : Type) (B : Basis (I⊕J) ℤ (Fin 2→ℤ)),∀i : I,B (Sum.inl i)=(b i : Fin 2→ℤ) :=
  stockProperPeriod_prescribed_basis_extends originalDiagonal b

example {I : Type} (b : Basis I ℤ (stockProperPeriodSubmodule originalDiagonal))
    (hspan : originalDiagonal=Submodule.span ℝ (range (fun i : I => stockIntegralPeriodCast (b i)))) :
    ∃ (J : Type) (B : Basis (I⊕J) ℤ (Fin 2→ℤ)),
      (∀i : I,B (Sum.inl i)=(b i : Fin 2→ℤ)) ∧ IsCompl originalDiagonal (stockRightColumnSpan B) :=
  stockProperPeriod_exists_real_complement originalDiagonal b hspan

end RawProperPeriodLattice

#print axioms CannasHarness.Chapter28ActualIntegralPeriodBasisExtension.periodKernelProjection
#print axioms CannasHarness.Chapter28ActualIntegralPeriodBasisExtension.actualPeriodLatticeDecomposition
#print axioms CannasHarness.Chapter28ActualIntegralPeriodBasisExtension.actualPeriodLatticeDecomposition_apply
#print axioms CannasHarness.Chapter28ActualIntegralPeriodBasisExtension.actualPeriodLatticeDecomposition_left
#print axioms CannasHarness.Chapter28ActualIntegralPeriodBasisExtension.saturatedPeriod_prescribedBasis_extends
#print axioms CannasHarness.Chapter28ActualStockIntegerBasisRealification.stockBasisIntegerMatrix
#print axioms CannasHarness.Chapter28ActualStockIntegerBasisRealification.stockBasisIntegerInverse
#print axioms CannasHarness.Chapter28ActualStockIntegerBasisRealification.stockBasisIntegerMatrix_mul_inverse
#print axioms CannasHarness.Chapter28ActualStockIntegerBasisRealification.stockBasisIntegerInverse_mul_matrix
#print axioms CannasHarness.Chapter28ActualStockIntegerBasisRealification.stockBasisRealMatrix_mul_inverse
#print axioms CannasHarness.Chapter28ActualStockIntegerBasisRealification.stockBasisRealInverse_mul_matrix
#print axioms CannasHarness.Chapter28ActualStockIntegerBasisRealification.actualStockBasisRealCoordinates
#print axioms CannasHarness.Chapter28ActualStockIntegerBasisRealification.actualStockBasisRealCoordinates_apply
#print axioms CannasHarness.Chapter28ActualStockIntegerBasisRealification.actualStockBasisRealCoordinates_symm_apply
#print axioms CannasHarness.Chapter28ActualStockIntegerBasisRealification.actualStockBasisRealification
#print axioms CannasHarness.Chapter28ActualStockIntegerBasisRealification.actualStockBasisRealification_apply
#print axioms CannasHarness.Chapter28ActualStockProperPeriodComplement.stockLeftColumnSpan
#print axioms CannasHarness.Chapter28ActualStockProperPeriodComplement.stockRightColumnSpan
#print axioms CannasHarness.Chapter28ActualStockProperPeriodComplement.stockColumnSpans_isCompl
#print axioms CannasHarness.Chapter28ActualStockProperPeriodComplement.stockLeftColumnSpan_of_prescribed_basis
#print axioms CannasHarness.Chapter28ActualStockProperPeriodComplement.stockProperPeriod_exists_real_complement
#print axioms CannasHarness.Chapter28SaturatedIntegralPeriodSplit.periodSaturated
#print axioms CannasHarness.Chapter28SaturatedIntegralPeriodSplit.periodQuotient_torsionFree
#print axioms CannasHarness.Chapter28SaturatedIntegralPeriodSplit.periodQuotient_exists_split
#print axioms CannasHarness.Chapter28StockProperPeriodSaturation.stockIntegralPeriodCast
#print axioms CannasHarness.Chapter28StockProperPeriodSaturation.stockIntegralPeriodCast_apply
#print axioms CannasHarness.Chapter28StockProperPeriodSaturation.stockIntegralPeriodCast_injective
#print axioms CannasHarness.Chapter28StockProperPeriodSaturation.stockProperPeriodSubmodule
#print axioms CannasHarness.Chapter28StockProperPeriodSaturation.stockProperPeriodSubmodule_mem
#print axioms CannasHarness.Chapter28StockProperPeriodSaturation.stockIntegralPeriodCast_scaled
#print axioms CannasHarness.Chapter28StockProperPeriodSaturation.stockProperPeriodSubmodule_saturated
#print axioms CannasHarness.Chapter28StockProperPeriodSaturation.stockProperPeriod_prescribed_basis_extends
#print axioms RawProperPeriodLattice.diag_one_mem
#print axioms RawProperPeriodLattice.off_diagonal_not_mem
