import CannasHarness.Chapter14ActualDeterminantWedgeConjugation
import Mathlib.Geometry.Manifold.IsManifold.Basic

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 760000

noncomputable section
open scoped Manifold TensorProduct ComplexConjugate
namespace ActualCannasCh14DeterminantConjugationRAW
open CannasHarness.Chapter14ActualComplexification

section NativeRealTangent
variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace M] [ChartedSpace E M]

theorem original_native_tangent_conjugates_positive_kernel_to_negative_kernel (x : M)
    (J : TangentSpace 𝓘(ℝ,E) x →L[ℝ] TangentSpace 𝓘(ℝ,E) x) :
    let T := TangentSpace 𝓘(ℝ,E) x
    let Z := ℂ ⊗[ℝ] T
    let A : Z →ₗ[ℂ] Z := J.toLinearMap.baseChange ℂ
    ∀ z : (A - Complex.I • (LinearMap.id : Z →ₗ[ℂ] Z)).ker,
      cxTensorConj T z.val ∈ (A - (-Complex.I) • (LinearMap.id : Z →ₗ[ℂ] Z)).ker := by
  intro T Z A z
  exact (cxTensorConjPos T J.toLinearMap z).property

end NativeRealTangent

section Wedges
variable (V : Type*) [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    (J : V →L[ℝ] V)

theorem original_ordered_generators_factor_on_actual_kernel_tuples {p q : ℕ}
    (f : Fin p → cxType ((ContinuousLinearMap.lcomp ℝ J).baseChange ℂ) Complex.I)
    (g : Fin q → cxType ((ContinuousLinearMap.lcomp ℝ J).baseChange ℂ) (-Complex.I))
    (u : Fin p → cxType (J.toLinearMap.baseChange ℂ) Complex.I)
    (v : Fin q → cxType (J.toLinearMap.baseChange ℂ) (-Complex.I)) :
    let D := cxNativeCotangentCompare V
    let F := Sum.elim (fun i => D (f i).val) (fun j => D (g j).val)
    cxDetWedge F (Sum.elim (fun i => (u i).val) (fun j => (v j).val)) =
      Matrix.det (fun i j => D (f j).val (u i).val : Matrix (Fin p) (Fin p) ℂ) *
      Matrix.det (fun i j => D (g j).val (v i).val : Matrix (Fin q) (Fin q) ℂ) :=
  cx_native_mixed_wedge_pure_blocks V J f g u v

theorem original_degree_three_2_1_span_vanishes_when_all_vectors_are_negative
    (w : (ℂ ⊗[ℝ] V) [⋀^Sum (Fin 2) (Fin 1)]→ₗ[ℂ] ℂ)
    (hw : w ∈ cxNativeMixedWedgeSpan V J 2 1)
    (v : Sum (Fin 2) (Fin 1) → cxType (J.toLinearMap.baseChange ℂ) (-Complex.I)) :
    w (fun i => (v i).val) = 0 := by
  apply cx_native_mixed_span_wrong_count V J (fun i => (v i).val) ∅ _ _ _ hw
  · intro i h
    exact (Finset.notMem_empty i h).elim
  · intro i _
    exact (v i).property
  · simp

theorem original_actual_span_has_antilinear_exchange {p q : ℕ} :
    let Z := ℂ ⊗[ℝ] V
    let C := ℂ ⊗[ℝ] (V →L[ℝ] ℝ)
    let B : C →ₗ[ℂ] C := (ContinuousLinearMap.lcomp ℝ J).baseChange ℂ
    let D := cxNativeCotangentCompare V
    let S := fun (p q : ℕ) => Submodule.span ℂ
      { w : Z [⋀^Sum (Fin p) (Fin q)]→ₗ[ℂ] ℂ |
        ∃ (f : Fin p → (B - Complex.I • (LinearMap.id : C →ₗ[ℂ] C)).ker)
          (g : Fin q → (B - (-Complex.I) • (LinearMap.id : C →ₗ[ℂ] C)).ker),
          cxDetWedge (Sum.elim (fun i => D (f i).val) (fun j => D (g j).val)) = w }
    Nonempty (S p q ≃ₛₗ[starRingEnd ℂ] S q p) :=
  ⟨cxNativeConjSpanEquiv V J p q⟩

theorem original_actual_conjugate_generator_is_same_value_with_explicit_reindexed_arguments
    {p q : ℕ} (f : Fin p → PosTensorCot V J) (g : Fin q → NegTensorCot V J)
    (v : Sum (Fin q) (Fin p) → ℂ ⊗[ℝ] V) :
    cxNativeMixedWedge V J (fun k => cxCotConjNeg V J (g k)) (fun j => cxCotConjPos V J (f j)) v =
      conj (cxNativeMixedWedge V J f g
        (fun i => cxTensorConj V (v ((Equiv.sumComm (Fin p) (Fin q)) i)))) := by
  rw [← cx_conj_native_mixed_wedge_swap, cx_conj_swap_alt_apply]

end Wedges

#print axioms original_native_tangent_conjugates_positive_kernel_to_negative_kernel
#print axioms original_ordered_generators_factor_on_actual_kernel_tuples
#print axioms original_degree_three_2_1_span_vanishes_when_all_vectors_are_negative
#print axioms original_actual_span_has_antilinear_exchange
#print axioms original_actual_conjugate_generator_is_same_value_with_explicit_reindexed_arguments
end ActualCannasCh14DeterminantConjugationRAW
