import CannasHarness.Chapter21ActualHW16HermitianKernel

set_option autoImplicit false
set_option warningAsError true
noncomputable section
open scoped Matrix
open CannasHarness.Smooth.Ch21HW16
namespace CannasHarness.Audit.HW16_2

variable {n : ℕ}
local notation "M" => Matrix (Fin n) (Fin n) ℂ

theorem literalHermitianTraceRealPairing {X Y : M} (hX : Xᴴ = X) (hY : Yᴴ = Y) :
    Matrix.trace (X*Y) = (hw16ActualTracePairing X Y : ℝ) := by
  apply Complex.ext
  · rfl
  · exact hw16_trace_mul_hermitian_real hX hY

theorem literalHermitianTraceNondegenerate {X : M} (hX : Xᴴ = X) :
    (∀ Y : M, Yᴴ = Y → Matrix.trace (X*Y) = 0) ↔ X = 0 := by
  constructor
  · intro h
    apply (homework16_2_hermitian_trace_nondegenerate hX).1
    intro Y hY
    have hr := congrArg Complex.re (h Y hY)
    exact hr
  · rintro rfl Y _
    rw [Matrix.zero_mul,Matrix.trace_zero]

theorem literalSignedTraceAndCentralizer {ξ Y : M} (hξ : ξᴴ = ξ) (hY : Yᴴ = -Y) :
    (Y*ξ-ξ*Y)ᴴ = Y*ξ-ξ*Y ∧
    (∀ X : M, Complex.I * Matrix.trace ((X*Y-Y*X)*ξ) =
      Complex.I * Matrix.trace (X*(Y*ξ-ξ*Y))) ∧
    ((∀ X : M, Xᴴ = -X → Complex.I * Matrix.trace ((X*Y-Y*X)*ξ) = 0) ↔ Y*ξ = ξ*Y) := by
  refine ⟨hw16AdjointRight_hermitian hξ hY,fun X => hw16OmegaLiteral_trace_cyclic ξ X Y,?_⟩
  rw [← sub_eq_zero]
  constructor
  · intro h
    apply (homework16_2_skew_hermitian_kernel hξ hY).1
    intro X hX
    rw [hw16OmegaRealForm_eq_literal_re]
    exact congrArg Complex.re (h X hX)
  · intro h X hX
    have hr := (homework16_2_skew_hermitian_kernel hξ hY).2 h X hX
    rw [hw16OmegaRealForm_eq_literal_re] at hr
    exact Complex.ext hr (hw16OmegaLiteral_real hξ hX hY)

#print axioms literalHermitianTraceRealPairing
#print axioms literalHermitianTraceNondegenerate
#print axioms literalSignedTraceAndCentralizer
end CannasHarness.Audit.HW16_2
