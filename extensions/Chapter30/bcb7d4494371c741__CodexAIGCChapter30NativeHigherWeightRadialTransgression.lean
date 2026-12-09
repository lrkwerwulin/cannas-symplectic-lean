import CannasHarness.CodexAIGCChapter30NativeHigherWeightInsertion

/-! The true radial contraction of the curvature wedge power. -/

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 4000000

noncomputable section
open scoped BigOperators
open Set Module
open ContinuousLinearMap ContinuousAlternatingMap
open CannasHarness.Smooth.Ch30CartanPrincipal

namespace CannasHarness.Smooth.NativeHigherWeight

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

def insertTensor {k : ℕ} (x : E) : NativeAlt E (k+1) →ₗ[ℝ] NativeAlt E k where
  toFun A := A.curryLeft x
  map_add' A B := by rw [curryLeft_add]; rfl
  map_smul' r A := by rw [curryLeft_smul]; rfl

def insertedCovector (x : E) : NativeAlt E 2 →ₗ[ℝ] E →L[ℝ] ℝ :=
  nativeOneCovector.toLinearMap.comp (insertTensor x)

theorem insertedCovector_area (a b : E →L[ℝ] ℝ) (x : E) :
    insertedCovector x (covectorVolume 2 ![a,b]) = a x • b - b x • a := by
  ext v
  change nativeOneCovector ((covectorVolume 2 ![a,b]).curryLeft x) v =
    a x * b v - b x * a v
  rw [nativeOneCovector_apply]
  change covectorVolume 2 ![a,b] ![x,v] = _
  rw [covectorVolume_two_eval]
  ring

theorem insertion_decomposable {k : ℕ} (a b : E →L[ℝ] ℝ) (B : NativeAlt E (k+1)) (x : E) :
    insertTensor x (wedgeTwo (covectorVolume 2 ![a,b]) B) =
      wedgeCovector (insertedCovector x (covectorVolume 2 ![a,b])) B +
        wedgeTwo (covectorVolume 2 ![a,b]) (insertTensor x B) := by
  change (wedgeTwo (covectorVolume 2 ![a,b]) B).curryLeft x = _
  rw [wedgeTwo_covectorVolume_two,curryLeft_wedgeCovector,curryLeft_wedgeCovector,
    insertedCovector_area,wedgeTwo_covectorVolume_two]
  change a x • wedgeCovector b B -
    wedgeCovector_rightLinear a (b x • B - wedgeCovector b (B.curryLeft x)) =
    wedgeCovector_leftLinear B (a x • b - b x • a) +
      wedgeCovector a (wedgeCovector b (B.curryLeft x))
  rw [map_sub,map_smul,map_sub,map_smul,map_smul]
  change a x • wedgeCovector b B -
      (b x • wedgeCovector a B - wedgeCovector a (wedgeCovector b (B.curryLeft x))) =
    a x • wedgeCovector b B - b x • wedgeCovector a B +
      wedgeCovector a (wedgeCovector b (B.curryLeft x))
  abel

variable {n : ℕ}

def curvatureTensor (w : Fin n → ℤ) (z : Model n) : NativeAlt (Model n) 2 :=
  (sigma w).exteriorDerivative z

theorem curvature_insert_sum (w : Fin n → ℤ) (z x : Model n) {k : ℕ}
    (B : NativeAlt (Model n) (k+1)) :
    insertTensor x (wedgeTwo (curvatureTensor w z) B) =
      wedgeCovector (insertedCovector x (curvatureTensor w z)) B +
        wedgeTwo (curvatureTensor w z) (insertTensor x B) := by
  let L := (insertTensor x).comp (wedgeTwoLeft B)
  let R := (wedgeCovector_leftLinear B).comp (insertedCovector x) +
    wedgeTwoLeft (insertTensor x B)
  have H : curvatureTensor w z = ∑ i, (2/(w i : ℝ)) • blockArea i :=
    sigma_curvature_weight_sum w z
  change L (curvatureTensor w z) = R (curvatureTensor w z)
  rw [H,_root_.map_sum,_root_.map_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [_root_.map_smul,_root_.map_smul]
  exact congrArg (fun q : NativeAlt (Model n) (k+2) => (2/(w i : ℝ)) • q)
    (insertion_decomposable (coord i 0) (coord i 1) B x)

theorem curvature_wedge_commute_covector (w : Fin n → ℤ) (z : Model n)
    {k : ℕ} (a : Model n →L[ℝ] ℝ) (B : NativeAlt (Model n) k) :
    wedgeTwo (curvatureTensor w z) (wedgeCovector a B) =
      wedgeCovector a (wedgeTwo (curvatureTensor w z) B) := by
  let L := wedgeTwoLeft (wedgeCovector a B)
  let R := (wedgeCovector_rightLinear a).comp (wedgeTwoLeft B)
  have H : curvatureTensor w z = ∑ i, (2/(w i : ℝ)) • blockArea i :=
    sigma_curvature_weight_sum w z
  change L (curvatureTensor w z) = R (curvatureTensor w z)
  rw [H,_root_.map_sum,_root_.map_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [_root_.map_smul,_root_.map_smul]
  exact congrArg (fun q : NativeAlt (Model n) (k+1+2) => (2/(w i : ℝ)) • q)
    (wedgeTwo_decomposable_commute (coord i 0) (coord i 1) a B)

private theorem wedgeCovector_one0 (a : E →L[ℝ] ℝ) :
    wedgeCovector a (constOfIsEmpty ℝ E (Fin 0) 1) = nativeOneTensor a := by
  ext v
  rw [wedgeCovector_apply,Fin.sum_univ_one]
  change (-1:ℝ)^(0:ℕ) * (a (v 0)*1) = a (v 0)
  simp

private theorem wedgeTwo_block_one0 (i : Fin n) :
    wedgeTwo (blockArea i) (constOfIsEmpty ℝ (Model n) (Fin 0) 1) = blockArea i := by
  unfold blockArea
  rw [wedgeTwo_covectorVolume_two,wedgeCovector_one0]
  have h : covectorVolume 1 ![coord i 1] = nativeOneTensor (coord i 1) := by
    ext v
    rw [covectorVolume_apply_det,Matrix.det_unique]
    rfl
  rw [← h]
  rfl

private theorem curvature_wedge_unit (w : Fin n → ℤ) (z : Model n) :
    wedgeTwo (curvatureTensor w z) (constOfIsEmpty ℝ (Model n) (Fin 0) 1) =
      curvatureTensor w z := by
  let L := wedgeTwoLeft (constOfIsEmpty ℝ (Model n) (Fin 0) 1)
  have H : curvatureTensor w z = ∑ i, (2/(w i : ℝ)) • blockArea i :=
    sigma_curvature_weight_sum w z
  change L (curvatureTensor w z) = curvatureTensor w z
  rw [H,_root_.map_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [_root_.map_smul]
  exact congrArg (fun q : NativeAlt (Model n) 2 => (2/(w i : ℝ)) • q) (wedgeTwo_block_one0 i)

def curvaturePower (w : Fin n → ℤ) (z : Model n) (k : ℕ) : NativeAlt (Model n) (2*k) :=
  formPower (sigma w).exteriorDerivative k z

/-- The exact radial contraction of the true current exterior power;
the factor k+1 counts the genuine curvature factors. -/
theorem curvaturePower_insertion (w : Fin n → ℤ) (z x : Model n) (k : ℕ) :
    insertTensor x (curvaturePower w z (k+1)) =
      ((k+1 : ℕ) : ℝ) • wedgeCovector (insertedCovector x (curvatureTensor w z))
        (curvaturePower w z k) := by
  induction k with
  | zero =>
    norm_num only [Nat.zero_add,Nat.cast_one]
    change insertTensor x (wedgeTwo (curvatureTensor w z) (constOfIsEmpty ℝ (Model n) (Fin 0) 1)) =
      (1:ℝ) • wedgeCovector (insertedCovector x (curvatureTensor w z))
        (constOfIsEmpty ℝ (Model n) (Fin 0) 1)
    rw [curvature_wedge_unit,one_smul,wedgeCovector_one0]
    exact (nativeOneTensor_covector _).symm
  | succ k ih =>
    let A := curvatureTensor w z
    let a := insertedCovector x A
    let B := curvaturePower w z k
    let C := curvaturePower w z (k+1)
    change insertTensor x (wedgeTwo A C) = ((k+1+1 : ℕ) : ℝ) • wedgeCovector a C
    rw [curvature_insert_sum w z x C]
    have h : insertTensor x C = ((k+1:ℕ):ℝ) • wedgeCovector a B := ih
    rw [h]
    change wedgeCovector a C + wedgeTwoRight A (((k+1:ℕ):ℝ) • wedgeCovector a B) = _
    rw [map_smul]
    change wedgeCovector a C + ((k+1:ℕ):ℝ) • wedgeTwo A (wedgeCovector a B) = _
    rw [curvature_wedge_commute_covector w z a B]
    change wedgeCovector a C + ((k+1:ℕ):ℝ) • wedgeCovector a C = _
    calc
      _ = ((1:ℝ) + ((k+1:ℕ):ℝ)) • wedgeCovector a C := by rw [add_smul,one_smul]
      _ = _ := by congr 1; push_cast; ring

theorem curvature_radialCovector (w : Fin n → ℤ) (z : Model n) :
    insertedCovector z (curvatureTensor w z) = (2:ℝ) • sigmaCovector w z := by
  ext v
  change nativeOneCovector ((curvatureTensor w z).curryLeft z) v = _
  rw [nativeOneCovector_apply]
  change Form.eval₂ (sigma w).exteriorDerivative z z v = 2*sigmaCovector w z v
  exact sigma_d_eval w z z v

end CannasHarness.Smooth.NativeHigherWeight
