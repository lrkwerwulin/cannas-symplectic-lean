import CannasHarness.IntegralMomentPullback

set_option autoImplicit false
noncomputable section
open Function Set
open scoped BigOperators

namespace CannasHarness.Smooth.Ch27IntegralPivot
open Ch27IntegerTorus Ch27TorusNativeOneParameter Ch27IntegralMomentPullback

/-- Columns d(j)e(i) − d(i)e(j), indexed by i off the pivot. -/
def pivotPrefix {n : ℕ} (d : Fin (n+1) → ℤ) (j : Fin (n+1)) :
    Fin (n+1) → Fin n → ℤ :=
  fun k i ↦ if k = j then -d (j.succAbove i) else if k = j.succAbove i then d j else 0

/-- Append e(j) as the last column. No unimodularity is required. -/
def pivotFull {n : ℕ} (d : Fin (n+1) → ℤ) (j : Fin (n+1)) :
    Fin (n+1) → Fin (n+1) → ℤ :=
  fun k ↦ Fin.lastCases (if k = j then 1 else 0) (pivotPrefix d j k)

theorem pivotPrefix_nonpivot {n : ℕ} (d : Fin (n+1) → ℤ) (j : Fin (n+1))
    (x : TorusVector n) (i : Fin n) :
    matrixCLM (pivotPrefix d j) x (j.succAbove i) = (d j : ℝ) * x i := by
  rw [matrixCLM_apply]
  simp only [matrixReal, pivotPrefix, if_neg (Fin.succAbove_ne _ _), Fin.succAbove_right_inj]
  classical
  simpa only [apply_ite (fun a : ℤ ↦ (a : ℝ)), Int.cast_zero, ite_mul, zero_mul] using
    (Finset.sum_ite_eq Finset.univ i (fun k : Fin n ↦ (d j : ℝ) * x k)).trans
      (if_pos (Finset.mem_univ i))

theorem pivotFull_nonpivot {n : ℕ} (d : Fin (n+1) → ℤ) (j : Fin (n+1))
    (x : TorusVector (n+1)) (i : Fin n) :
    matrixCLM (pivotFull d j) x (j.succAbove i) = (d j : ℝ) * x i.castSucc := by
  rw [matrixCLM_apply]
  change (∑ k : Fin (n+1), (pivotFull d j (j.succAbove i) k : ℝ) * x k) = _
  rw [Fin.sum_univ_castSucc]
  simp only [pivotFull, Fin.lastCases_castSucc, Fin.lastCases_last, if_neg (Fin.succAbove_ne _ _),
    Int.cast_zero, zero_mul, add_zero]
  simpa only [matrixCLM_apply, matrixReal] using
    pivotPrefix_nonpivot d j (fun k ↦ x k.castSucc) i

theorem pivotFull_atPivot {n : ℕ} (d : Fin (n+1) → ℤ) (j : Fin (n+1))
    (x : TorusVector (n+1)) :
    matrixCLM (pivotFull d j) x j =
      (∑ i : Fin n, -(d (j.succAbove i) : ℝ) * x i.castSucc) + x (Fin.last n) := by
  rw [matrixCLM_apply]
  change (∑ k : Fin (n+1), (pivotFull d j j k : ℝ) * x k) = _
  rw [Fin.sum_univ_castSucc]
  simp [pivotFull, pivotPrefix]

theorem pivotPrefix_injective {n : ℕ} (d : Fin (n+1) → ℤ) (j : Fin (n+1)) (hj : d j ≠ 0) :
    Injective (matrixCLM (pivotPrefix d j)) := by
  intro x y h
  funext i
  have h' := congrFun h (j.succAbove i)
  rw [pivotPrefix_nonpivot, pivotPrefix_nonpivot] at h'
  exact mul_left_cancel₀ (Int.cast_ne_zero.mpr hj) h'

theorem pivotFull_bijective {n : ℕ} (d : Fin (n+1) → ℤ) (j : Fin (n+1)) (hj : d j ≠ 0) :
    Bijective (matrixCLM (pivotFull d j)) := by
  have hi : Injective (matrixCLM (pivotFull d j)) := by
    intro x y h
    have hc (i : Fin n) : x i.castSucc = y i.castSucc := by
      have h' := congrFun h (j.succAbove i)
      rw [pivotFull_nonpivot, pivotFull_nonpivot] at h'
      exact mul_left_cancel₀ (Int.cast_ne_zero.mpr hj) h'
    have hl := congrFun h j
    rw [pivotFull_atPivot, pivotFull_atPivot] at hl
    simp only [hc, add_right_inj] at hl
    funext i
    exact Fin.lastCases hl hc i
  exact ⟨hi, LinearMap.injective_iff_surjective.1 hi⟩

/-- The prefix dual coordinate map annihilates precisely the real line through d. -/
def pivotDual {n : ℕ} (d : Fin (n+1) → ℤ) (j : Fin (n+1)) (y : TorusVector (n+1)) :
    TorusVector n := fun i ↦ (d j : ℝ) * y (j.succAbove i) - (d (j.succAbove i) : ℝ) * y j

theorem pivotDual_zero_iff {n : ℕ} (d : Fin (n+1) → ℤ) (j : Fin (n+1))
    (hj : d j ≠ 0) (y : TorusVector (n+1)) :
    pivotDual d j y = 0 ↔ ∃ t : ℝ, y = t • (fun i ↦ (d i : ℝ)) := by
  constructor
  · intro hy
    have hj' : (d j : ℝ) ≠ 0 := Int.cast_ne_zero.mpr hj
    let t : ℝ := y j / d j
    refine ⟨t, funext (j.succAboveCases ?_ ?_)⟩
    · change y j = t * (d j : ℝ)
      exact (div_mul_cancel₀ _ hj').symm
    · intro i
      have hx : (d j : ℝ) * y (j.succAbove i) = (d (j.succAbove i) : ℝ) * y j :=
        sub_eq_zero.mp (congrFun hy i)
      change y (j.succAbove i) = t * (d (j.succAbove i) : ℝ)
      apply mul_left_cancel₀ hj'
      rw [hx]
      have ht : (d j : ℝ) * t = y j := by rw [mul_comm, div_mul_cancel₀ _ hj']
      rw [← mul_assoc, ht, mul_comm]
  · rintro ⟨t,rfl⟩
    funext i
    change (d j : ℝ) * (t * (d (j.succAbove i) : ℝ)) -
      (d (j.succAbove i) : ℝ) * (t * (d j : ℝ)) = 0
    ring

/-- Coordinates of an actual continuous real covector in the standard basis. -/
def dualCoords {n : ℕ} (η : TorusVector n →L[ℝ] ℝ) : TorusVector n :=
  fun i ↦ η (Pi.single i 1)

theorem matrixCLM_single {n m : ℕ} (A : Fin m → Fin n → ℤ) (i : Fin n) (j : Fin m) :
    matrixCLM A (Pi.single i 1) j = (A j i : ℝ) := by
  rw [matrixCLM_apply]
  simp [matrixReal, Pi.single_apply, mul_ite]

theorem pivotPrefix_column {n : ℕ} (d : Fin (n+1) → ℤ) (j : Fin (n+1)) (i : Fin n) :
    matrixCLM (pivotPrefix d j) (Pi.single i 1) =
      (d j : ℝ) • Pi.single (j.succAbove i) 1 - (d (j.succAbove i) : ℝ) • Pi.single j 1 := by
  funext k
  rw [matrixCLM_single]
  by_cases hk : k = j
  · subst k
    simp [pivotPrefix, Fin.ne_succAbove]
  · simp only [pivotPrefix, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Pi.single_apply,
      if_neg hk, mul_zero, sub_zero]
    by_cases hi : k = j.succAbove i <;> simp [hi]

theorem pivotPrefix_dualCoords {n : ℕ} (d : Fin (n+1) → ℤ) (j : Fin (n+1))
    (η : TorusVector (n+1) →L[ℝ] ℝ) :
    dualCoords (pullbackCovector (pivotPrefix d j) η) = pivotDual d j (dualCoords η) := by
  funext i
  change η (matrixCLM (pivotPrefix d j) (Pi.single i 1)) = _
  rw [pivotPrefix_column, map_sub, map_smul, map_smul]
  rfl

theorem pivotFull_dualCoords_prefix {n : ℕ} (d : Fin (n+1) → ℤ) (j : Fin (n+1))
    (η : TorusVector (n+1) →L[ℝ] ℝ) (i : Fin n) :
    dualCoords (pullbackCovector (pivotFull d j) η) i.castSucc =
      pivotDual d j (dualCoords η) i := by
  rw [← pivotPrefix_dualCoords]
  change η (matrixCLM (pivotFull d j) (Pi.single i.castSucc 1)) =
    η (matrixCLM (pivotPrefix d j) (Pi.single i 1))
  congr 1
  funext k
  simp only [matrixCLM_single, pivotFull, Fin.lastCases_castSucc]

theorem pivotFull_dualCoords_last {n : ℕ} (d : Fin (n+1) → ℤ) (j : Fin (n+1))
    (η : TorusVector (n+1) →L[ℝ] ℝ) :
    dualCoords (pullbackCovector (pivotFull d j) η) (Fin.last n) = dualCoords η j := by
  change η (matrixCLM (pivotFull d j) (Pi.single (Fin.last n) 1)) = η (Pi.single j 1)
  congr 1
  funext k
  rw [matrixCLM_single]
  by_cases h : k = j <;> simp [pivotFull, h]

theorem pivotFull_torus_surjective {n : ℕ} (d : Fin (n+1) → ℤ) (j : Fin (n+1))
    (hj : d j ≠ 0) : Surjective (matrixGroupHom (pivotFull d j)) :=
  matrixGroupHom_surjective _ (pivotFull_bijective d j hj).2

end CannasHarness.Smooth.Ch27IntegralPivot
