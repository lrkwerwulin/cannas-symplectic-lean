import CannasHarness.Chapter21ActualMatrixGramDerivative

set_option autoImplicit false
set_option warningAsError true
noncomputable section
open Matrix
open scoped Matrix Matrix.Norms.Operator
open CannasHarness.Chapter21ActualMatrixGramDerivative

variable {n : Type*} [Fintype n] [DecidableEq n]

theorem raw_actual_ambient_matrix_gram_real_jet (Q X : Matrix n n ℂ) :
    fderiv ℝ (fun P : Matrix n n ℂ => Pᴴ * P) Q X = Qᴴ * X + Xᴴ * Q :=
  actualAmbientGram_product_derivative Q X

#print axioms raw_actual_ambient_matrix_gram_real_jet
