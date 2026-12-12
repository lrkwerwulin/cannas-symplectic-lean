import CannasHarness.Chapter21ActualHW16HermitianTrace

/-! The original trace formula and its centralizer kernel on actual
skew-Hermitian matrices, with the printed factor i. -/
set_option autoImplicit false
set_option warningAsError true
noncomputable section
open scoped Matrix
namespace CannasHarness.Smooth.Ch21HW16

variable {ι : Type*} [Fintype ι]
local notation "M" => Matrix ι ι ℂ

def hw16OmegaLiteral (ξ X Y : M) : ℂ := Complex.I * Matrix.trace ((X*Y-Y*X)*ξ)

theorem hw16OmegaLiteral_trace_cyclic (ξ X Y : M) :
    hw16OmegaLiteral ξ X Y = Complex.I * Matrix.trace (X * (Y*ξ-ξ*Y)) := by
  unfold hw16OmegaLiteral
  rw [Matrix.sub_mul,Matrix.mul_sub,Matrix.trace_sub,Matrix.trace_sub,
    Matrix.mul_assoc X Y ξ,Matrix.mul_assoc Y X ξ,
    Matrix.trace_mul_comm Y (X*ξ),Matrix.mul_assoc X ξ Y]

theorem hw16OmegaLiteral_skew (ξ X Y : M) :
    hw16OmegaLiteral ξ X Y = -hw16OmegaLiteral ξ Y X := by
  unfold hw16OmegaLiteral
  rw [show X*Y-Y*X = -(Y*X-X*Y) from (neg_sub (Y*X) (X*Y)).symm,
    Matrix.neg_mul,Matrix.trace_neg,mul_neg]

theorem hw16AdjointRight_hermitian {ξ Y : M} (hξ : ξᴴ = ξ) (hY : Yᴴ = -Y) :
    (Y*ξ-ξ*Y)ᴴ = Y*ξ-ξ*Y := by
  rw [Matrix.conjTranspose_sub,Matrix.conjTranspose_mul,Matrix.conjTranspose_mul,
    hξ,hY,Matrix.mul_neg,Matrix.neg_mul,sub_neg_eq_add,sub_eq_add_neg]
  exact add_comm _ _

theorem hw16OmegaLiteral_real {ξ X Y : M} (hξ : ξᴴ = ξ) (hX : Xᴴ = -X) (hY : Yᴴ = -Y) :
    (hw16OmegaLiteral ξ X Y).im = 0 := by
  let A := Y*ξ-ξ*Y
  have hA : Aᴴ = A := hw16AdjointRight_hermitian hξ hY
  have h : star (Matrix.trace (X*A)) = -(Matrix.trace (X*A)) := by
    rw [← Matrix.trace_conjTranspose,Matrix.conjTranspose_mul,hA,hX,
      Matrix.mul_neg,Matrix.trace_neg,Matrix.trace_mul_comm A X]
  have he := congrArg Complex.re h
  simp only [Complex.star_def,Complex.conj_re,Complex.neg_re] at he
  have h0 : (Matrix.trace (X*A)).re = 0 := by linarith
  rw [hw16OmegaLiteral_trace_cyclic]
  change (Complex.I * Matrix.trace (X*A)).im = 0
  rw [mul_comm Complex.I (Matrix.trace (X*A)),Complex.mul_I_im]
  exact h0

def hw16AdjointRightLinear (ξ : M) : M →ₗ[ℝ] M where
  toFun Y := Y*ξ-ξ*Y
  map_add' X Y := by rw [Matrix.add_mul,Matrix.mul_add,add_sub_add_comm]
  map_smul' a Y := by simp only [Matrix.smul_mul,Matrix.mul_smul,smul_sub,RingHom.id_apply]

/-- The real-valued skew bilinear form is constructed on the actual matrix
space and then restricted to skew-Hermitian matrices. -/
def hw16OmegaRealForm (ξ : M) : LinearMap.BilinForm ℝ M where
  toFun X := (hw16ActualTracePairing (Complex.I • X)).comp (hw16AdjointRightLinear ξ)
  map_add' X Y := by
    apply LinearMap.ext
    intro Z
    change hw16ActualTracePairing (Complex.I • (X+Y)) (hw16AdjointRightLinear ξ Z) = _
    rw [smul_add,map_add]
    rfl
  map_smul' a X := by
    apply LinearMap.ext
    intro Y
    change hw16ActualTracePairing (Complex.I • (a • X)) (hw16AdjointRightLinear ξ Y) = _
    rw [smul_comm,map_smul]
    rfl

theorem hw16OmegaRealForm_eq_literal_re (ξ X Y : M) :
    hw16OmegaRealForm ξ X Y = (hw16OmegaLiteral ξ X Y).re := by
  change (Matrix.trace ((Complex.I • X) * (Y*ξ-ξ*Y))).re = _
  rw [hw16OmegaLiteral_trace_cyclic,Matrix.smul_mul,Matrix.trace_smul]
  rfl

theorem hw16OmegaRealForm_skew (ξ X Y : M) :
    hw16OmegaRealForm ξ X Y = -hw16OmegaRealForm ξ Y X := by
  rw [hw16OmegaRealForm_eq_literal_re,hw16OmegaRealForm_eq_literal_re,hw16OmegaLiteral_skew,Complex.neg_re]

theorem homework16_2_skew_hermitian_kernel {ξ Y : M} (hξ : ξᴴ = ξ) (hY : Yᴴ = -Y) :
    (∀ X : M, Xᴴ = -X → hw16OmegaRealForm ξ X Y = 0) ↔ Y*ξ-ξ*Y = 0 := by
  constructor
  · intro h
    let A := Y*ξ-ξ*Y
    have hA : Aᴴ = A := hw16AdjointRight_hermitian hξ hY
    let X := Complex.I • A
    have hX : Xᴴ = -X := by
      change (Complex.I • A)ᴴ = -(Complex.I • A)
      rw [Matrix.conjTranspose_smul,hA,Complex.star_def,Complex.conj_I,neg_smul]
    have ho := h X hX
    rw [hw16OmegaRealForm_eq_literal_re,hw16OmegaLiteral_trace_cyclic] at ho
    change (Complex.I * Matrix.trace ((Complex.I • A)*A)).re = 0 at ho
    have he : Complex.I * Matrix.trace ((Complex.I • A)*A) = -Matrix.trace (A*A) := by
      rw [Matrix.smul_mul,Matrix.trace_smul]
      change Complex.I * (Complex.I * Matrix.trace (A*A)) = _
      rw [← mul_assoc,Complex.I_mul_I,neg_one_mul]
    rw [he,Complex.neg_re,neg_eq_zero] at ho
    exact (hw16ActualTracePairing_self_eq_zero_iff hA).1 ho
  · intro h X _
    rw [hw16OmegaRealForm_eq_literal_re,hw16OmegaLiteral_trace_cyclic,h,Matrix.mul_zero,Matrix.trace_zero,
      mul_zero,Complex.zero_re]

#print axioms hw16OmegaLiteral_trace_cyclic
#print axioms hw16AdjointRight_hermitian
#print axioms hw16OmegaLiteral_real
#print axioms hw16OmegaRealForm_skew
#print axioms homework16_2_skew_hermitian_kernel
end CannasHarness.Smooth.Ch21HW16
