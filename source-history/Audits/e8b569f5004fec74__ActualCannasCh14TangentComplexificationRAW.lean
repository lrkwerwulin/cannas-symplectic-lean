import CannasHarness.Chapter14ActualTangentTypeIdentifications
import Mathlib.Geometry.Manifold.IsManifold.Basic

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1450000
noncomputable section

open scoped TensorProduct Manifold ContDiff
namespace ActualCannasCh14TangentComplexificationRAW
open CannasHarness.Chapter14ActualComplexification

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace M] [ChartedSpace E M]

/-- Printed p.78, b010–018, at the actual real tangent fiber of the specified
manifold. The conclusion concerns the actual tensor module and the two
literal kernels; no topology or smooth structure on their total spaces
is part of this theorem. -/
theorem printed_p78_actual_native_tangent_complexification_split
    (J : ∀ x : M, TangentSpace 𝓘(ℝ,E) x →L[ℝ] TangentSpace 𝓘(ℝ,E) x)
    (hJ : ∀ (x : M) (v : TangentSpace 𝓘(ℝ,E) x), J x (J x v) = -v)
    (x : M) :
    let V := TangentSpace 𝓘(ℝ,E) x
    let Z := ℂ ⊗[ℝ] V
    let A : Z →ₗ[ℂ] Z := (J x).toLinearMap.baseChange ℂ
    let Kp := (A - Complex.I • (LinearMap.id : Z →ₗ[ℂ] Z)).ker
    let Kn := (A - (-Complex.I) • (LinearMap.id : Z →ₗ[ℂ] Z)).ker
    (∀ z : Z, z ∈ Kp ↔ ∃ v : V, z = (1:ℂ) ⊗ₜ[ℝ] v - Complex.I ⊗ₜ[ℝ] J x v) ∧
    (∀ z : Z, z ∈ Kn ↔ ∃ v : V, z = (1:ℂ) ⊗ₜ[ℝ] v + Complex.I ⊗ₜ[ℝ] J x v) ∧
    (∃ S : Z ≃ₗ[ℂ] (Kp × Kn), ∀ z : Z,
      ((S z).1 : Z) = (1/2 : ℂ) • (z - Complex.I • A z) ∧
      ((S z).2 : Z) = (1/2 : ℂ) • (z + Complex.I • A z)) ∧
    (∃ P : V ≃ₗ[ℝ] Kp,
      (∀ v : V, (P v : Z) = (1/2:ℂ) • ((1:ℂ) ⊗ₜ[ℝ] v - Complex.I ⊗ₜ[ℝ] J x v)) ∧
      (∀ v : V, P (J x v) = Complex.I • P v) ∧
      (∀ (c : ℂ) (v : V), P (c.re • v + c.im • J x v) = c • P v)) ∧
    (∃ N : V ≃ₗ[ℝ] Kn,
      (∀ v : V, (N v : Z) = (1/2:ℂ) • ((1:ℂ) ⊗ₜ[ℝ] v + Complex.I ⊗ₜ[ℝ] J x v)) ∧
      (∀ v : V, N (J x v) = (-Complex.I) • N v) ∧
      (∀ (c : ℂ) (v : V), N (c.re • v + c.im • J x v) = (star c) • N v)) := by
  let V := TangentSpace 𝓘(ℝ,E) x
  let B : V →ₗ[ℝ] V := (J x).toLinearMap
  have hB : ∀ v : V, B (B v) = -v := hJ x
  let A := cxExtend V B
  have hA : ∀ z : Cx V, A (A z) = -z := cx_extend_square V B hB
  exact ⟨cx_positive_kernel_iff V B hB, cx_negative_kernel_iff V B hB,
    ⟨cxTypeSplit A hA, fun z => ⟨cx_split_positive A hA z, cx_split_negative A hA z⟩⟩,
    ⟨cxRealToPositive V B hB, cx_real_to_positive_formula V B hB,
      cx_real_to_positive_J V B hB, cx_positive_all_complex_scalars V B hB⟩,
    ⟨cxRealToNegative V B hB, cx_real_to_negative_formula V B hB,
      cx_real_to_negative_J V B hB, cx_negative_all_conjugate_scalars V B hB⟩⟩

theorem exact_native_split_inverse_adds_the_two_types
    (J : ∀ x : M, TangentSpace 𝓘(ℝ,E) x →L[ℝ] TangentSpace 𝓘(ℝ,E) x)
    (hJ : ∀ (x : M) (v : TangentSpace 𝓘(ℝ,E) x), J x (J x v) = -v)
    (x : M) :
    let V := TangentSpace 𝓘(ℝ,E) x
    let A := cxExtend V (J x).toLinearMap
    let S := cxTypeSplit A (cx_extend_square V (J x).toLinearMap (hJ x))
    ∀ p : cxType A Complex.I × cxType A (-Complex.I), S.symm p = (p.1 : Cx V) + (p.2 : Cx V) := by
  intro V A S z
  exact cx_split_inverse A _ z

#print axioms printed_p78_actual_native_tangent_complexification_split
#print axioms exact_native_split_inverse_adds_the_two_types
end ActualCannasCh14TangentComplexificationRAW
