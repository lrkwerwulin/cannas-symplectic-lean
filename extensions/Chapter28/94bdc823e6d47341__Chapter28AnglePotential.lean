import CannasHarness.Chapter28MomentBasePrimitive
import Mathlib.LinearAlgebra.Dual.Lemmas

/-! Actual native-Lie-vector potential of the true local primitive,
using finite-dimensional natural biduality, with its exact derivative sign. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1500000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Filter Topology
open scoped ContDiff Manifold
namespace CannasHarness.Chapter28AnglePotential
variable {D : Type*} [NormedAddCommGroup D] [NormedSpace ℝ D] [FiniteDimensional ℝ D]

/-- Natural finite-dimensional biduality in the actual continuous dual models. -/
def nativeBidual : D ≃L[ℝ] ((D →L[ℝ] ℝ) →L[ℝ] ℝ) :=
  let H : Module.Dual ℝ D ≃ₗ[ℝ] (D →L[ℝ] ℝ) := LinearMap.toContinuousLinearMap
  let K : D ≃ₗ[ℝ] Module.Dual ℝ (D →L[ℝ] ℝ) := (Module.evalEquiv ℝ D).trans H.dualMap.symm
  let J : Module.Dual ℝ (D →L[ℝ] ℝ) ≃ₗ[ℝ] ((D →L[ℝ] ℝ) →L[ℝ] ℝ) := LinearMap.toContinuousLinearMap
  LinearEquiv.toContinuousLinearEquiv (𝕜 := ℝ) (E := D) (F := (D →L[ℝ] ℝ) →L[ℝ] ℝ) (K.trans J)

@[simp] theorem nativeBidual_apply (X : D) (α : D →L[ℝ] ℝ) :
    nativeBidual X α = α X := rfl

@[simp] theorem nativeBidual_symm_apply (A : (D →L[ℝ] ℝ) →L[ℝ] ℝ) (α : D →L[ℝ] ℝ) :
    α ((nativeBidual (D := D)).symm A) = A α := by
  have H := congrArg (fun B : (D →L[ℝ] ℝ) →L[ℝ] ℝ ↦ B α) ((nativeBidual (D := D)).apply_symm_apply A)
  exact H

/-- Actual negative primitive as a vector-valued angle potential. -/
def negativeDualPotential (P : (D →L[ℝ] ℝ) → (D →L[ℝ] ℝ) →L[ℝ] ℝ)
    (ξ : D →L[ℝ] ℝ) : D := (nativeBidual (D := D)).symm (-P ξ)

@[simp] theorem negativeDualPotential_apply
    (P : (D →L[ℝ] ℝ) → (D →L[ℝ] ℝ) →L[ℝ] ℝ) (ξ α : D →L[ℝ] ℝ) :
    α (negativeDualPotential P ξ) = -(P ξ α) := nativeBidual_symm_apply _ _

theorem negativeDualPotential_contDiffOn
    (P : (D →L[ℝ] ℝ) → (D →L[ℝ] ℝ) →L[ℝ] ℝ) {U : Set (D →L[ℝ] ℝ)}
    (hP : ContDiffOn ℝ ∞ P U) : ContDiffOn ℝ ∞ (negativeDualPotential P) U := by
  have he : ContDiff ℝ ∞ ((nativeBidual (D := D)).symm : ((D →L[ℝ] ℝ) →L[ℝ] ℝ) → D) :=
    ContinuousLinearEquiv.contDiff (𝕜 := ℝ) (E := (D →L[ℝ] ℝ) →L[ℝ] ℝ) (F := D) (nativeBidual (D := D)).symm
  exact he.comp_contDiffOn hP.neg

/-- Exact derivative pairing. It is this negative sign which cancels
rather than doubles the original residual base term. -/
theorem negativeDualPotential_fderiv_apply
    (P : (D →L[ℝ] ℝ) → (D →L[ℝ] ℝ) →L[ℝ] ℝ) {ξ : D →L[ℝ] ℝ}
    (hP : DifferentiableAt ℝ P ξ) (α β : D →L[ℝ] ℝ) :
    β (fderiv ℝ (negativeDualPotential P) ξ α) = -(fderiv ℝ P ξ α β) := by
  have ht : HasFDerivAt ((nativeBidual (D := D)).symm : ((D →L[ℝ] ℝ) →L[ℝ] ℝ) → D)
      (nativeBidual (D := D)).symm.toContinuousLinearMap (-P ξ) :=
    ContinuousLinearMap.hasFDerivAt (𝕜 := ℝ) (E := (D →L[ℝ] ℝ) →L[ℝ] ℝ) (F := D)
      (nativeBidual (D := D)).symm.toContinuousLinearMap
  have hk := HasFDerivAt.comp (𝕜 := ℝ) (E := D →L[ℝ] ℝ)
    (F := (D →L[ℝ] ℝ) →L[ℝ] ℝ) (G := D) ξ ht hP.hasFDerivAt.neg
  have H := congrArg (fun T : (D →L[ℝ] ℝ) →L[ℝ] D ↦ β (T α)) hk.fderiv
  change β (fderiv ℝ (negativeDualPotential P) ξ α) =
    β ((nativeBidual (D := D)).symm (-(fderiv ℝ P ξ α))) at H
  exact H.trans (nativeBidual_symm_apply _ β)

end CannasHarness.Chapter28AnglePotential
