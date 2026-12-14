import CannasHarness.Chapter14ActualAltTypedDecomposition
import Mathlib.Geometry.Manifold.IsManifold.Basic

noncomputable section
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 900000

open scoped BigOperators Manifold TensorProduct
namespace ActualCannasCh14TypedDecompositionRAW
open CannasHarness.Chapter14ActualComplexification
open Module

section NativePoint
variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace M] [ChartedSpace E M]

set_option backward.isDefEq.respectTransparency false in
theorem original_all_degrees_on_the_literal_complexified_native_tangent (x : M)
    (J : TangentSpace 𝓘(ℝ,E) x →L[ℝ] TangentSpace 𝓘(ℝ,E) x)
    (h : ∀ v : TangentSpace 𝓘(ℝ,E) x, J (J v) = -v) (k : ℕ) :
    let T := TangentSpace 𝓘(ℝ,E) x
    Nonempty (((ℂ ⊗[ℝ] T) [⋀^Fin k]→ₗ[ℂ] ℂ) ≃ₗ[ℂ]
      ((p : Fin (k+1)) → cxNativeExactGrade E (J : E →L[ℝ] E) p)) := by
  let j : E →L[ℝ] E := J
  have hj : ∀ z : E, j (j z) = -z := h
  exact ⟨cxNativeGradeDecomposition E j k hj⟩

end NativePoint

section ActualFibers
variable (V : Type*) [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  (J : V →L[ℝ] V) (hJ : ∀ z, J (J z) = -z) (k : ℕ)

theorem original_finite_basis_formula_normalization_is_nonzero :
    (Nat.factorial k : ℂ) ≠ 0 := by
  simpa only [Fintype.card_fin] using (cx_factorial_card_ne_zero (ι := Fin k))

omit [FiniteDimensional ℝ V] in
theorem original_finite_basis_formula_literal_det {κ : Type*} [Fintype κ]
    (b : Basis κ ℂ (ℂ ⊗[ℝ] V)) (w : (ℂ ⊗[ℝ] V) [⋀^Fin k]→ₗ[ℂ] ℂ) :
    w = (Nat.factorial k : ℂ)⁻¹ •
      ∑ u : Fin k → κ, w (fun i => b (u i)) • cxDetWedge (fun i => b.coord (u i)) := by
  simpa only [Fintype.card_fin] using cx_alt_all_basis_det_expansion b w

include hJ in
theorem original_sum_is_bijective_on_the_literal_AP_wedge_spans :
    let G := fun p : Fin (k+1) =>
      (cxNativeMixedWedgeSpan V J p.val (k-p.val)).map
        (AlternatingMap.domDomCongrₗ ℂ
          ((finSumFinEquiv : Sum (Fin p.val) (Fin (k-p.val)) ≃ Fin (p.val+(k-p.val))).trans
            (finCongr (Nat.add_sub_of_le (Nat.le_of_lt_succ p.isLt))))).toLinearMap
    Function.Bijective (fun a : (p : Fin (k+1)) → G p =>
      (∑ p, (a p).val : (ℂ ⊗[ℝ] V) [⋀^Fin k]→ₗ[ℂ] ℂ)) :=
  ⟨cx_grade_sum_injective V J k hJ, cx_grade_sum_surjective V J k hJ⟩

theorem original_projection_is_literal_value_on_matching_kernel_tuple
    (w : (ℂ ⊗[ℝ] V) [⋀^Fin k]→ₗ[ℂ] ℂ) (p : Fin (k+1))
    (x : Fin k → ℂ ⊗[ℝ] V) (s : Finset (Fin k)) (hs : s.card = p.val)
    (hp : ∀ i ∈ s, x i ∈
      (J.toLinearMap.baseChange ℂ - Complex.I • (LinearMap.id : Cx V →ₗ[ℂ] Cx V)).ker)
    (hn : ∀ i ∉ s, x i ∈
      (J.toLinearMap.baseChange ℂ - (-Complex.I) • (LinearMap.id : Cx V →ₗ[ℂ] Cx V)).ker) :
    (cxNativeGradeDecomposition V J k hJ w p).val x = w x :=
  cx_native_projected_grade_matches_true_type_tuple V J k hJ w p x s hs hp hn

end ActualFibers

#print axioms original_all_degrees_on_the_literal_complexified_native_tangent
#print axioms original_finite_basis_formula_normalization_is_nonzero
#print axioms original_finite_basis_formula_literal_det
#print axioms original_sum_is_bijective_on_the_literal_AP_wedge_spans
#print axioms original_projection_is_literal_value_on_matching_kernel_tuple
end ActualCannasCh14TypedDecompositionRAW
