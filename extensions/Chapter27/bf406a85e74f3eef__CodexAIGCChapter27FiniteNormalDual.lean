import CannasHarness.CodexAIGCChapter27SymmetricDualForms
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.LinearAlgebra.Dual.Lemmas

set_option autoImplicit false
set_option maxSynthPendingDepth 4
namespace CannasHarness.Smooth.Ch27FiniteNormalDual
open Ch27SymmetricDualForms
variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]

/-- A genuine nondegenerate normal bilinear form gives an equivalence to the
continuous dual, without choosing a metric, a basis, or a diagonalization. -/
noncomputable def normalDualEquiv (S : Form V)
    (h : ∀ x : V, (∀ y : V, S x y = 0) → x = 0) : V ≃L[ℝ] Dual V := by
  let eqv : Module.Dual ℝ V ≃ₗ[ℝ] Dual V := LinearMap.toContinuousLinearMap
  letI : FiniteDimensional ℝ (Dual V) := eqv.finiteDimensional
  have hd : Module.finrank ℝ V = Module.finrank ℝ (Dual V) :=
    (Subspace.dual_finrank_eq (K := ℝ) (V := V)).symm.trans eqv.finrank_eq
  have hi : Function.Injective S.toLinearMap := by
    intro x y hxy
    apply sub_eq_zero.mp
    apply h
    intro z
    rw [map_sub]
    exact sub_eq_zero.mpr (congrArg (fun a : Dual V ↦ a z) hxy)
  exact (S.toLinearMap.linearEquivOfInjective hi hd).toContinuousLinearEquiv

theorem normalDualEquiv_apply (S : Form V)
    (h : ∀ x : V, (∀ y : V, S x y = 0) → x = 0) (x y : V) :
    normalDualEquiv S h x y = S x y := rfl

end CannasHarness.Smooth.Ch27FiniteNormalDual
