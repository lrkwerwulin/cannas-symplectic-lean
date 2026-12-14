import CannasHarness.Chapter19ActualLegendreVelocityBlocks
import Mathlib.LinearAlgebra.Dual.Basis
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-! Literal determinant and inverse in the author’s order of indices;
the covector output uses the dual basis of the original coordinates. -/

set_option autoImplicit false
set_option warningAsError true

noncomputable section
open Function Matrix Module
open scoped BigOperators Matrix
namespace CannasHarness.Smooth.Ch19ActualLegendre

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

private def algebraicCovector : Covector E ≃ₗ[ℝ] Module.Dual ℝ E :=
  (LinearMap.toContinuousLinearMap : Module.Dual ℝ E ≃ₗ[ℝ] Covector E).symm

def covectorMatrix (b : Basis ι ℝ E) (T : E →L[ℝ] Covector E) : Matrix ι ι ℝ :=
  Matrix.of fun i j => T (b j) (b i)

omit [FiniteDimensional ℝ E] [Fintype ι] [DecidableEq ι] in
@[simp] theorem covectorMatrix_apply (b : Basis ι ℝ E) (T : E →L[ℝ] Covector E) (i j : ι) :
    covectorMatrix b T i j = T (b j) (b i) := rfl

theorem covectorMatrix_eq_toMatrix (b : Basis ι ℝ E) (T : E →L[ℝ] Covector E) :
    covectorMatrix b T = LinearMap.toMatrix b b.dualBasis
      (algebraicCovector.toLinearMap.comp T.toLinearMap) := by
  ext i j
  rw [covectorMatrix_apply, LinearMap.toMatrix_apply, Basis.dualBasis_repr]
  rfl

theorem covectorMatrix_mulVec_repr (b : Basis ι ℝ E) (T : E →L[ℝ] Covector E) (v : E) :
    covectorMatrix b T *ᵥ b.repr v = fun i : ι => (T v) (b i) := by
  rw [covectorMatrix_eq_toMatrix, LinearMap.toMatrix_mulVec_repr]
  funext i
  rw [Basis.dualBasis_repr]
  rfl

theorem covectorMatrix_det_ne_zero_iff (b : Basis ι ℝ E) (T : E →L[ℝ] Covector E) :
    (covectorMatrix b T).det ≠ 0 ↔ Bijective T := by
  let M := covectorMatrix b T
  let d : Covector E ≃ₗ[ℝ] Module.Dual ℝ E := algebraicCovector
  let L := d.toLinearMap.comp T.toLinearMap
  have hM : LinearMap.toMatrix b b.dualBasis L = M := (covectorMatrix_eq_toMatrix b T).symm
  have hLM : Matrix.toLin b b.dualBasis M = L := by rw [← hM, Matrix.toLin_toMatrix]
  have hL : Bijective L ↔ Bijective T := EquivLike.comp_bijective T d
  change M.det ≠ 0 ↔ Bijective T
  constructor
  · intro h
    let N := Matrix.toLin b.dualBasis b M⁻¹
    have hNL : N.comp L = LinearMap.id := by
      change (Matrix.toLin b.dualBasis b M⁻¹).comp L = _
      rw [← hLM, ← Matrix.toLin_mul b b.dualBasis b,
        Matrix.nonsing_inv_mul M (isUnit_iff_ne_zero.mpr h), Matrix.toLin_one]
    have hLN : L.comp N = LinearMap.id := by
      change L.comp (Matrix.toLin b.dualBasis b M⁻¹) = _
      rw [← hLM, ← Matrix.toLin_mul b.dualBasis b b.dualBasis,
        Matrix.mul_nonsing_inv M (isUnit_iff_ne_zero.mpr h), Matrix.toLin_one]
    have hl : Function.LeftInverse (⇑N) (⇑L) := by
      intro x
      change (N.comp L) x = (LinearMap.id : E →ₗ[ℝ] E) x
      rw [hNL]
    have hr : Function.RightInverse (⇑N) (⇑L) := by
      intro x
      change (L.comp N) x = (LinearMap.id : Module.Dual ℝ E →ₗ[ℝ] Module.Dual ℝ E) x
      rw [hLN]
    exact hL.mp ⟨hl.injective,hr.surjective⟩
  · intro h
    let e := LinearEquiv.ofBijective L (hL.mpr h)
    let N := LinearMap.toMatrix b.dualBasis b e.symm.toLinearMap
    have hNL : e.symm.toLinearMap.comp L = LinearMap.id := by
      ext x
      exact e.symm_apply_apply x
    have hNM : N * M = 1 := by
      rw [← hM, ← LinearMap.toMatrix_comp b b.dualBasis b, hNL, LinearMap.toMatrix_id]
    exact Matrix.det_ne_zero_of_left_inverse hNM

/-- Entrywise version of the author’s displayed solved second-order
equation. Row i is the coordinate of the original E–L covector. -/
theorem acceleration_original_coordinates (b : Basis ι ℝ E)
    (F : Phase E → ℝ) (z : Phase E)
    (h : (covectorMatrix b (velocityBlock F z)).det ≠ 0) (j : ι) :
    b.repr (acceleration F z) j =
      ∑ i : ι, (covectorMatrix b (velocityBlock F z))⁻¹ j i *
        (position F z (b i) -
          ∑ k : ι, mixedBlock F z (b k) (b i) * b.repr z.2 k) := by
  let H := covectorMatrix b (velocityBlock F z)
  have hB := invertible_of_bijective ((covectorMatrix_det_ne_zero_iff b (velocityBlock F z)).mp h)
  have hA : velocityBlock F z (acceleration F z) = position F z - mixedBlock F z z.2 :=
    hB.self_apply_inverse _
  have hw : H *ᵥ b.repr (acceleration F z) = fun i : ι =>
      position F z (b i) - ∑ k : ι, mixedBlock F z (b k) (b i) * b.repr z.2 k := by
    rw [covectorMatrix_mulVec_repr, hA]
    funext i
    have hk := congrFun (covectorMatrix_mulVec_repr b (mixedBlock F z) z.2) i
    change (position F z (b i) - mixedBlock F z z.2 (b i)) = _
    rw [← hk]
    rfl
  calc
    _ = (H⁻¹ *ᵥ (H *ᵥ b.repr (acceleration F z))) j := by
      rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul H (isUnit_iff_ne_zero.mpr h), Matrix.one_mulVec]
    _ = _ := by rw [hw]; rfl

#print axioms covectorMatrix_det_ne_zero_iff
#print axioms acceleration_original_coordinates

end CannasHarness.Smooth.Ch19ActualLegendre
