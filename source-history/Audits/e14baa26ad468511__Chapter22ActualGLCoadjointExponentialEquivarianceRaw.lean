import CannasHarness.Chapter22ActualGLCoadjointExponentialEquivariance

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option warningAsError true
noncomputable section
open scoped Matrix Matrix.Norms.Operator
open CannasHarness.Chapter21ActualRealMatrixAdjoint
  CannasHarness.Chapter21ActualRealGLCoadjointTrace
  CannasHarness.Chapter21ActualRealGLInfinitesimal
  CannasHarness.Chapter22ActualGLCoadjointExponentialEquivariance

namespace Chapter22ActualGLCoadjointExponentialEquivarianceRaw

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
local notation "M" => Matrix ι ι ℝ
local notation "G" => GL ι ℝ
local notation "D" => M →L[ℝ] ℝ

theorem signed_literal_one_parameter_equivariance {P : Type*} [MulAction G P] (μ : P → D)
    (h₀ : ∀ (X : M) (p : P),
      HasDerivAt (fun t : ℝ => μ (glExp X t • p)) (nativeGLCoAdGenerator X (μ p)) 0)
    (X : M) (p : P) (t : ℝ) :
    ∀ Y : M, μ (glExp X t • p) Y =
      μ p ((glExp X t)⁻¹.val * Y * (glExp X t).val) := by
  intro Y
  have h := DFunLike.congr_fun (actualGL_exp_equivariance_of_infinitesimal μ h₀ X p t) Y
  exact h.trans (literalGLCoadjoint_eval _ _ _)

#print axioms signed_literal_one_parameter_equivariance
end Chapter22ActualGLCoadjointExponentialEquivarianceRaw
