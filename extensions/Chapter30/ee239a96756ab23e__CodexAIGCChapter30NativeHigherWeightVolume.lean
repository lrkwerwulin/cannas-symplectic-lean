import CannasHarness.CodexAIGCChapter30NativeHigherWeightConnection

/-! Oriented real block volume as literal wedge of the ordered
continuous real coordinate covectors, and as the actual determinant. -/

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 3600000

noncomputable section
open scoped ContDiff Manifold Topology BigOperators
open Set Filter Module Matrix
open ContinuousLinearMap ContinuousAlternatingMap
open CannasHarness.Smooth.Ch30CartanPrincipal

namespace CannasHarness.Smooth.NativeHigherWeight

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Native iterated wedge of continuous one-covectors, in listed order. -/
def covectorVolume : (k : ℕ) → (Fin k → E →L[ℝ] ℝ) → NativeAlt E k
  | 0, _ => constOfIsEmpty ℝ E (Fin 0) 1
  | k+1, c => wedgeCovector (c 0) (covectorVolume k (fun j => c j.succ))

theorem covectorVolume_apply_det (k : ℕ) (c : Fin k → E →L[ℝ] ℝ) (v : Fin k → E) :
    covectorVolume k c v = Matrix.det (fun i j => c i (v j) : Matrix (Fin k) (Fin k) ℝ) := by
  induction k with
  | zero => rw [Matrix.det_isEmpty]; rfl
  | succ k ih =>
    rw [covectorVolume, wedgeCovector_apply, Matrix.det_succ_row_zero]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [ih, mul_assoc]
    rfl

/-- The standard oriented basis in the block order x₀,y₀,x₁,y₁,… . -/
def blockBasis (n : ℕ) : Basis (Fin (n*2)) ℝ (Model n) :=
  (EuclideanSpace.basisFun (Fin n × Fin 2) ℝ).toBasis.reindex finProdFinEquiv

def blockVolume (n : ℕ) : NativeAlt (Model n) (n*2) :=
  covectorVolume (n*2) (fun j =>
    EuclideanSpace.proj ((finProdFinEquiv : Fin n × Fin 2 ≃ Fin (n*2)).symm j))

theorem blockVolume_apply_det (n : ℕ) (v : Fin (n*2) → Model n) :
    blockVolume n v = (blockBasis n).det v := by
  rw [blockVolume,covectorVolume_apply_det, Basis.det_apply]
  congr 1

theorem blockVolume_basis (n : ℕ) : blockVolume n (blockBasis n) = 1 := by
  rw [blockVolume_apply_det, Basis.det_self]

end CannasHarness.Smooth.NativeHigherWeight
