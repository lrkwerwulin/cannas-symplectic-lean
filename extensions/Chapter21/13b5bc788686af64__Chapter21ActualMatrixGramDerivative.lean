import CannasHarness.Chapter26ActualSUDeterminantNormalSlice

/-!
The literal real derivative of the actual Gram polynomial Q ↦ Qᴴ Q
at an arbitrary ambient complex matrix Q. The prior corrected SU
normal lemma supplied the special case at the identity; this bridge
is ambient only and does not pick any Lie-group or slice atlas.
-/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option warningAsError true
noncomputable section

open Matrix
open scoped Matrix Matrix.Norms.Operator
namespace CannasHarness.Chapter21ActualMatrixGramDerivative

open Smooth.Ch26SpecialUnitary

variable {n : Type*} [Fintype n] [DecidableEq n]
local notation "M" => Matrix n n ℂ

/-- The literal ambient real linearization of the Gram polynomial. -/
def actualAmbientGramLinearization (Q : M) : M →L[ℝ] M :=
  (ContinuousLinearMap.mul ℝ M) Qᴴ +
    (((ContinuousLinearMap.mul ℝ M).flip Q).comp (suRealAdjointCLM (n := n)))

theorem actualAmbientGramLinearization_apply (Q X : M) :
    actualAmbientGramLinearization Q X = Qᴴ * X + Xᴴ * Q :=
  rfl

theorem actualAmbientGram_hasFDerivAt (Q : M) :
    HasFDerivAt (fun P : M => Pᴴ * P) (actualAmbientGramLinearization Q) Q := by
  have hA : HasFDerivAt (fun P : M => Pᴴ) (suRealAdjointCLM (n := n)) Q :=
    ContinuousLinearMap.hasFDerivAt (𝕜 := ℝ) (E := M) (F := M) (suRealAdjointCLM (n := n))
  have hI : HasFDerivAt (fun P : M => P) (ContinuousLinearMap.id ℝ M) Q :=
    ContinuousLinearMap.hasFDerivAt (𝕜 := ℝ) (E := M) (F := M) (ContinuousLinearMap.id ℝ M)
  refine (hA.mul' hI).congr_fderiv ?_
  apply ContinuousLinearMap.ext
  intro X
  rfl

/-- Pointwise actual matrix derivative, with no unitary assumption. -/
theorem actualAmbientGram_product_derivative (Q X : M) :
    fderiv ℝ (fun P : M => Pᴴ * P) Q X = Qᴴ * X + Xᴴ * Q := by
  rw [(actualAmbientGram_hasFDerivAt Q).fderiv]
  exact actualAmbientGramLinearization_apply Q X

#print axioms actualAmbientGramLinearization_apply
#print axioms actualAmbientGram_hasFDerivAt
#print axioms actualAmbientGram_product_derivative
end CannasHarness.Chapter21ActualMatrixGramDerivative
