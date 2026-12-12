import CannasHarness.Chapter27ActualIntegerPivotLine
import CannasHarness.Chapter27ActualIntegerTransposeMoment

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 12000000

noncomputable section
open Set Function
open scoped BigOperators
namespace CannasHarness.Smooth.Ch27ActualIntegerLine
open CannasHarness.Chapter29StandardCircleProductManifold
open CannasHarness.Smooth.Ch27IntegerSubtorus
variable {I : Type*} [Fintype I] [DecidableEq I]

/-- Coordinate-one in the actual native model EuclideanSpace ℝ (Fin 1). -/
def circleCoordinateOne : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single 0 1

/-- Not a supplied frame: every native coordinate vector is a sum of
its actual single-coordinate model values along the canonical 1D vector. -/
theorem circleProduct_coordinate_one_expansion (v : CircleProductModel I) :
    v = ∑ i, (v i (0 : Fin 1)) • Pi.single i circleCoordinateOne := by
  funext j
  calc
    v j = (v j (0 : Fin 1)) • circleCoordinateOne := by
      apply (EuclideanSpace.equiv (Fin 1) ℝ).injective
      funext t
      have ht : t=0 := Subsingleton.elim _ _
      subst t
      simp [circleCoordinateOne]
    _ = _ := by
      rw [Finset.sum_apply]
      simp [Pi.single_apply,smul_ite]

/-- The genuine scalar coordinate projection on one native Lie model factor. -/
def nativeScalarCoordinate (i : I) : CircleProductModel I →L[ℝ] ℝ :=
  (EuclideanSpace.proj (0 : Fin 1)).comp (ContinuousLinearMap.proj i)

omit [Fintype I] [DecidableEq I] in
@[simp] theorem nativeScalarCoordinate_apply (i : I) (v : CircleProductModel I) :
    nativeScalarCoordinate i v = v i (0 : Fin 1) := rfl

/-- Continuous linear equivalence of the ORIGINAL model's dual with its
actual Euclidean coordinates. The inverse is the explicit dual expansion. -/
def nativeCircleDualCoordinates :
    (CircleProductModel I →L[ℝ] ℝ) ≃L[ℝ] (I → ℝ) := by
  let L : (CircleProductModel I →L[ℝ] ℝ) ≃ₗ[ℝ] (I → ℝ) :=
    { toFun := fun ℓ i => ℓ (Pi.single i circleCoordinateOne)
      invFun := fun x => ∑ i, x i • nativeScalarCoordinate i
      left_inv := by
        intro ℓ
        apply ContinuousLinearMap.ext
        intro v
        calc
          (∑ i, ℓ (Pi.single i circleCoordinateOne) • nativeScalarCoordinate i) v =
              ∑ i, ℓ (Pi.single i circleCoordinateOne) * (v i (0 : Fin 1)) := by simp
          _ = ℓ (∑ i, v i (0 : Fin 1) • Pi.single i circleCoordinateOne) := by
            rw [map_sum]
            simp only [map_smul,smul_eq_mul]
            exact Finset.sum_congr rfl (fun _ _ => mul_comm _ _)
          _ = ℓ v := congrArg ℓ (circleProduct_coordinate_one_expansion v).symm
      right_inv := by
        intro x
        funext i
        change (∑ j, x j • nativeScalarCoordinate j) (Pi.single i circleCoordinateOne) = x i
        have hSum :
            (∑ j, x j • nativeScalarCoordinate j) (Pi.single i circleCoordinateOne) =
              ∑ j, x j * nativeScalarCoordinate j (Pi.single i circleCoordinateOne) := by simp
        rw [hSum,Finset.sum_eq_single i]
        · simp [circleCoordinateOne]
        · intro j _hj hji
          simp [hji]
        · simp
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  exact L.toContinuousLinearEquiv

@[simp] theorem nativeCircleDualCoordinates_apply (ℓ : CircleProductModel I →L[ℝ] ℝ) (i : I) :
    nativeCircleDualCoordinates ℓ i = ℓ (Pi.single i circleCoordinateOne) := rfl

/-- Pointwise true coordinate identity for the earlier calibrated native
A-transpose moment theorem, using the literal newly constructed integer
columns. In particular projection fibers transfer to ORIGINAL covectors. -/
theorem native_pivot_transpose_coordinate_exact (k : I → ℤ) (j : I)
    (ℓ : CircleProductModel I →L[ℝ] ℝ) :
    nativeCircleDualCoordinates (integerTransposeCovector (integerPivotColumn k j) ℓ) =
      integerPivotProjection k j (nativeCircleDualCoordinates ℓ) := by
  funext i
  rw [nativeCircleDualCoordinates_apply,actual_transpose_coordinate,integerPivotProjection_apply]
  simp only [integerPivotColumn,Int.cast_sub,sub_mul,Finset.sum_sub_distrib,
    nativeCircleDualCoordinates_apply]
  simp [apply_ite,ite_mul]

/-- Actual off-pivot row of the native calibrated differential. -/
theorem native_pivot_integer_matrix_off (k : I → ℤ) (j : I) (i : OffPivot j)
    (X : CircleProductModel (OffPivot j)) :
    integerMatrixCLM (integerPivotColumn k j) X i.1 = (k j : ℝ) • X i := by
  rw [integerMatrixCLM_apply,Finset.sum_eq_single i]
  · simp [integerPivotColumn,i.property]
  · intro i' _hI hNe
    have hv : i.1 ≠ i'.1 := by intro h; exact hNe (Subtype.ext h.symm)
    simp [integerPivotColumn,i.property,hv]
  · simp

/-- Native Lie differential is injective by its actual pivot entries.
No claim that the integer group map is injective: a finite kernel is
compatible with this exact derivative, and no saturation is used. -/
theorem native_pivot_integer_matrix_injective (k : I → ℤ) (j : I) (hj : k j≠0) :
    Injective (integerMatrixCLM (integerPivotColumn k j)) := by
  have hjR : (k j : ℝ) ≠ 0 := by exact_mod_cast hj
  intro X Y h
  funext i
  have hi : (k j : ℝ) • X i = (k j : ℝ) • Y i := by
    simpa only [native_pivot_integer_matrix_off] using congrFun h i.1
  calc
    X i = (k j : ℝ)⁻¹ • ((k j : ℝ) • X i) := by rw [smul_smul,inv_mul_cancel₀ hjR,one_smul]
    _ = (k j : ℝ)⁻¹ • ((k j : ℝ) • Y i) := congrArg (fun v => (k j : ℝ)⁻¹ • v) hi
    _ = Y i := by rw [smul_smul,inv_mul_cancel₀ hjR,one_smul]

#print axioms circleProduct_coordinate_one_expansion
#print axioms nativeCircleDualCoordinates
#print axioms native_pivot_transpose_coordinate_exact
#print axioms native_pivot_integer_matrix_injective
end CannasHarness.Smooth.Ch27ActualIntegerLine
