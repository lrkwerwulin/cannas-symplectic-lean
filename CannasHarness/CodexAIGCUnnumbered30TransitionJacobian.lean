import CannasHarness.CodexAIGCUnnumbered29GlobalForm
import Mathlib.LinearAlgebra.SymplecticGroup
import Mathlib.LinearAlgebra.Matrix.BilinearForm
import Mathlib.LinearAlgebra.Determinant

/-!
# Unit Jacobian for actual Delzant vertex-chart transitions

Cannas da Silva §30. In the imaginary/real ordered basis, the literal
standard tensor has the Mathlib symplectic matrix J, so preserving it
forces signed real determinant +1. Apply this to the actual transition
derivative including all points of the open overlap.
-/
set_option autoImplicit false
noncomputable section

namespace CannasHarness.Delzant

open Matrix CannasHarness.Smooth
open scoped BigOperators

variable {n : ℕ}

/-- Imaginary coordinates followed by real coordinates. In this order
the standard dx∧dy tensor has Mathlib's matrix J. -/
def ch30ImagRealCoordinates (n : ℕ) :
    (Fin n → ℂ) ≃ₗ[ℝ] (Fin n ⊕ Fin n → ℝ) where
  toFun u := Sum.elim (fun i ↦ (u i).im) (fun i ↦ (u i).re)
  invFun z := fun i ↦ ⟨z (.inr i), z (.inl i)⟩
  left_inv u := funext fun i ↦ Complex.ext rfl rfl
  right_inv z := by funext i; cases i <;> rfl
  map_add' u w := by funext i; cases i <;> rfl
  map_smul' r u := by funext i; cases i <;> simp [Pi.smul_apply, smul_eq_mul]

/-- The chosen real basis of the retained complex coordinate vector space. -/
def ch30ImagRealBasis (n : ℕ) : Module.Basis (Fin n ⊕ Fin n) ℝ (Fin n → ℂ) :=
  (Pi.basisFun ℝ (Fin n ⊕ Fin n)).map (ch30ImagRealCoordinates n).symm

private theorem ch30ImagRealBasis_repr (u : Fin n → ℂ) (i : Fin n ⊕ Fin n) :
    (ch30ImagRealBasis n).repr u i = ch30ImagRealCoordinates n u i := by
  simp [ch30ImagRealBasis]

private theorem ch30MatrixJ_toBilin (u w : Fin n → ℂ) :
    Matrix.toBilin (ch30ImagRealBasis n) (Matrix.J (Fin n) ℝ) u w =
      delzantCoordinateStdForm (Fin n) ![u,w] := by
  rw [Matrix.toBilin_apply, delzantCoordinateStdForm_apply]
  simp only [ch30ImagRealBasis_repr, Matrix.cons_val_zero, Matrix.cons_val_one]
  simp [Fintype.sum_sum_type, Matrix.J, Matrix.fromBlocks, Matrix.one_apply,
    ch30ImagRealCoordinates, mul_ite, ite_mul]
  ring

/-- A real continuous-linear map preserving the literal standard
symplectic tensor actually has determinant +1, not merely absolute
absolute determinant 1. -/
theorem ch30StdForm_preserving_abs_det_eq_one (L : (Fin n → ℂ) →L[ℝ] (Fin n → ℂ))
    (hL : (delzantCoordinateStdForm (Fin n)).compContinuousLinearMap L =
      delzantCoordinateStdForm (Fin n)) :
    |LinearMap.det L.toLinearMap| = 1 := by
  let b := ch30ImagRealBasis n
  let J := Matrix.J (Fin n) ℝ
  let B := Matrix.toBilin b J
  let A := LinearMap.toMatrix b b L.toLinearMap
  have hB : B.comp L.toLinearMap L.toLinearMap = B := by
    apply LinearMap.ext
    intro u
    apply LinearMap.ext
    intro w
    change B (L u) (L w) = B u w
    unfold B b J
    rw [ch30MatrixJ_toBilin, ch30MatrixJ_toBilin]
    have h := congrArg (fun f : (Fin n → ℂ) [⋀^Fin 2]→L[ℝ] ℝ ↦ f ![u,w]) hL
    change delzantCoordinateStdForm (Fin n) (fun j ↦ L (![u,w] j)) =
      delzantCoordinateStdForm (Fin n) ![u,w] at h
    have he : (fun j ↦ L (![u,w] j)) = ![L u,L w] := by
      funext j
      fin_cases j <;> rfl
    rw [he] at h
    exact h
  have hJ : LinearMap.BilinForm.toMatrix b B = J :=
    (LinearMap.BilinForm.toMatrix b).apply_symm_apply J
  have hh := congrArg (LinearMap.BilinForm.toMatrix b) hB
  rw [LinearMap.BilinForm.toMatrix_comp b b B L.toLinearMap L.toLinearMap, hJ] at hh
  have hh' : Aᵀ * J * A = J := hh
  have hd := congrArg Matrix.det hh'
  rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose] at hd
  have hJ0 : J.det ≠ 0 := (Matrix.isUnit_det_J (Fin n) ℝ).ne_zero
  have hq : A.det * A.det = 1 := by
    apply mul_right_cancel₀ hJ0
    calc
      A.det * A.det * J.det = A.det * J.det * A.det := by ring
      _ = J.det := hd
      _ = 1 * J.det := (one_mul _).symm
  have ha := congrArg abs hq
  rw [abs_mul, abs_one] at ha
  rw [← LinearMap.det_toMatrix b L.toLinearMap]
  change |A.det| = 1
  nlinarith [abs_nonneg A.det]

#print axioms ch30StdForm_preserving_abs_det_eq_one

end CannasHarness.Delzant
namespace CannasHarness.Delzant

variable {n d : ℕ} {v : Fin d → Fin n → ℤ} {bounds : Fin d → ℝ}

/-- Absolute Jacobian of the actual atlas transition for change of variables. -/
theorem ch30VertexPartialTransition_abs_det_fderiv_eq_one
    (c e : Ch29VertexChartData v bounds) (w : Fin n → ℂ)
    (hw : w ∈ ((ch29VertexPartialHomeomorph c).symm.trans
      (ch29VertexPartialHomeomorph e)).source) :
    |LinearMap.det (fderiv ℝ
      ((ch29VertexPartialHomeomorph c).symm.trans (ch29VertexPartialHomeomorph e)) w).toLinearMap| = 1 :=
  ch30StdForm_preserving_abs_det_eq_one _
    (ch29VertexPartialTransition_preserves_stdForm c e w hw)

#print axioms ch30VertexPartialTransition_abs_det_fderiv_eq_one

end CannasHarness.Delzant
