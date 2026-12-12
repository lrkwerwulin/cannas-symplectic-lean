import CannasHarness.Chapter28StockProperPeriodSaturation
set_option autoImplicit false
set_option quotPrecheck false
set_option warningAsError true
set_option maxHeartbeats 18000000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Function LinearMap Module Matrix
open scoped BigOperators
namespace CannasHarness.Chapter28ActualStockIntegerBasisRealification
open CannasHarness.Chapter28StockProperPeriodSaturation

variable {n : ℕ} {I : Type} [Fintype I] [DecidableEq I]

/-- The two actual integer matrices of the lattice basis. -/
def stockBasisIntegerMatrix (B : Basis I ℤ (Fin n→ℤ)) : Matrix (Fin n) I ℤ :=
  LinearMap.toMatrix' B.equivFun.symm.toLinearMap

def stockBasisIntegerInverse (B : Basis I ℤ (Fin n→ℤ)) : Matrix I (Fin n) ℤ :=
  LinearMap.toMatrix' B.equivFun.toLinearMap

theorem stockBasisIntegerMatrix_mul_inverse (B : Basis I ℤ (Fin n→ℤ)) :
    stockBasisIntegerMatrix B * stockBasisIntegerInverse B = 1 := by
  unfold stockBasisIntegerMatrix stockBasisIntegerInverse
  rw [←LinearMap.toMatrix'_comp]
  have h : B.equivFun.symm.toLinearMap.comp B.equivFun.toLinearMap=LinearMap.id := by
    apply LinearMap.ext
    intro x
    exact B.equivFun.symm_apply_apply x
  rw [h,LinearMap.toMatrix'_id]

theorem stockBasisIntegerInverse_mul_matrix (B : Basis I ℤ (Fin n→ℤ)) :
    stockBasisIntegerInverse B * stockBasisIntegerMatrix B = 1 := by
  unfold stockBasisIntegerMatrix stockBasisIntegerInverse
  rw [←LinearMap.toMatrix'_comp]
  have h : B.equivFun.toLinearMap.comp B.equivFun.symm.toLinearMap=LinearMap.id := by
    apply LinearMap.ext
    intro x
    exact B.equivFun.apply_symm_apply x
  rw [h,LinearMap.toMatrix'_id]

theorem stockBasisRealMatrix_mul_inverse (B : Basis I ℤ (Fin n→ℤ)) :
    (stockBasisIntegerMatrix B).map (Int.castRingHom ℝ) *
      (stockBasisIntegerInverse B).map (Int.castRingHom ℝ) = 1 := by
  rw [←Matrix.map_mul,stockBasisIntegerMatrix_mul_inverse,
    Matrix.map_one _ (map_zero _) (map_one _)]

theorem stockBasisRealInverse_mul_matrix (B : Basis I ℤ (Fin n→ℤ)) :
    (stockBasisIntegerInverse B).map (Int.castRingHom ℝ) *
      (stockBasisIntegerMatrix B).map (Int.castRingHom ℝ) = 1 := by
  rw [←Matrix.map_mul,stockBasisIntegerInverse_mul_matrix,
    Matrix.map_one _ (map_zero _) (map_one _)]

/-- Exact real inverse pair, computed by casting both integer matrices. -/
def actualStockBasisRealCoordinates (B : Basis I ℤ (Fin n→ℤ)) : (I→ℝ) ≃ₗ[ℝ] (Fin n→ℝ) :=
  Matrix.toLin'OfInv (stockBasisRealInverse_mul_matrix B) (stockBasisRealMatrix_mul_inverse B)

theorem actualStockBasisRealCoordinates_apply (B : Basis I ℤ (Fin n→ℤ)) (x : I→ℝ) :
    actualStockBasisRealCoordinates B x=(stockBasisIntegerMatrix B).map (Int.castRingHom ℝ) *ᵥ x :=
  rfl

theorem actualStockBasisRealCoordinates_symm_apply (B : Basis I ℤ (Fin n→ℤ)) (x : Fin n→ℝ) :
    (actualStockBasisRealCoordinates B).symm x=
      (stockBasisIntegerInverse B).map (Int.castRingHom ℝ) *ᵥ x := rfl

/-- The true real basis of the ambient Lie model furnished by the
actual integer basis, without assuming real independence of arbitrary
integer linearly independent vectors. -/
def actualStockBasisRealification (B : Basis I ℤ (Fin n→ℤ)) : Basis I ℝ (Fin n→ℝ) :=
  (Pi.basisFun ℝ I).map (actualStockBasisRealCoordinates B)

theorem actualStockBasisRealification_apply (B : Basis I ℤ (Fin n→ℤ)) (i : I) :
    actualStockBasisRealification B i=stockIntegralPeriodCast (B i) := by
  classical
  have h : B.equivFun.symm (Pi.single i (1:ℤ))=B i := by
    rw [Basis.equivFun_symm_apply,Finset.sum_eq_single i]
    · rw [Pi.single_eq_same,one_smul]
    · intro j _ h
      rw [Pi.single_eq_of_ne h,zero_smul]
    · intro h
      exact (h (Finset.mem_univ i)).elim
  funext j
  rw [actualStockBasisRealification,Basis.map_apply,Pi.basisFun_apply,
    actualStockBasisRealCoordinates_apply,stockIntegralPeriodCast_apply,Matrix.mulVec_single_one]
  change ((stockBasisIntegerMatrix B j i:ℤ):ℝ)=(B i j:ℝ)
  rw [show stockBasisIntegerMatrix B j i=B.equivFun.symm (Pi.single i (1:ℤ)) j from
    LinearMap.toMatrix'_apply _ j i,h]
end CannasHarness.Chapter28ActualStockIntegerBasisRealification
