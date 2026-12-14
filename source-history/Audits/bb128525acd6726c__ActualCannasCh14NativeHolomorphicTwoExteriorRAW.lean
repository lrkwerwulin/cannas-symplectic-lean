import CannasHarness.Chapter14ActualNativeHolomorphicTwoExterior

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1020000
noncomputable section

open CannasHarness.Chapter14ActualComplexification
open scoped ContDiff Manifold TensorProduct

variable (E M F N : Type*) [NormedAddCommGroup E] [NormedSpace ℂ E] [NormedSpace ℝ E]
  [IsScalarTower ℝ ℂ E] [FiniteDimensional ℝ E] [TopologicalSpace M] [ChartedSpace E M]
  [IsManifold 𝓘(ℂ,E) ∞ M] [NormedAddCommGroup F] [NormedSpace ℂ F] [NormedSpace ℝ F]
  [IsScalarTower ℝ ℂ F] [FiniteDimensional ℝ F] [TopologicalSpace N] [ChartedSpace F N]
  [IsManifold 𝓘(ℂ,F) ∞ N]

theorem raw_d_two_on_actual_three_mfderiv_slots (g : M → N)
    (hg : ContMDiff 𝓘(ℂ,E) 𝓘(ℂ,F) ∞ g) (w : cxNativeCoeffSections F N ∞ 2)
    (x : M) (a : Fin 3 → ℂ) (v : Fin 3 → TangentSpace 𝓘(ℝ,E) x) :
    (cxActualNativeSmoothExterior E M (cxActualNativePullbackTwo E M F N g hg w)).val x
      (fun i => a i ⊗ₜ[ℝ] v i) =
      (cxActualNativeSmoothExterior F N w).val (g x)
        (fun i => a i ⊗ₜ[ℝ] mfderiv 𝓘(ℝ,E) 𝓘(ℝ,F) g x (v i)) := by
  rw [cx_actual_native_d_two_holomorphic_pullback E M F N g hg w]
  exact cx_native_field_pull_on_pure_tensors E M F N g
    (cxActualNativeSmoothExterior F N w).val x a v

theorem raw_both_degree_two_type_components_on_actual_fields (g : M → N)
    (hg : ContMDiff 𝓘(ℂ,E) 𝓘(ℂ,F) ∞ g) (p : Fin 3)
    (w : cxNativeCoeffTypeSections F N ∞ 2 p) :
    (cxActualNativePartial E M (cxActualNativePullbackTwoType E M F N g hg p w)).val =
      cxNativeFieldPull E M F N g (cxActualNativePartial F N w).val ∧
    (cxActualNativeBarPartial E M (cxActualNativePullbackTwoType E M F N g hg p w)).val =
      cxNativeFieldPull E M F N g (cxActualNativeBarPartial F N w).val := by
  have h := cx_actual_native_d_two_typed_pullback_three_bundled E M F N g hg p w
  exact ⟨congrArg Subtype.val h.1, congrArg Subtype.val h.2⟩

theorem raw_arbitrary_smooth_three_true_projection_fields (g : M → N)
    (hg : ContMDiff 𝓘(ℂ,E) 𝓘(ℂ,F) ∞ g) (w : cxNativeCoeffSections F N ∞ 3) (r : Fin 4) :
    (cxNativeCoeffTypeProjection E M r (cxActualNativePullbackThree E M F N g hg w)).val =
      (fun x => cxAltRealPull (mfderiv 𝓘(ℝ,E) 𝓘(ℝ,F) g x).toLinearMap
        ((cxNativeCoeffTypeProjection F N r w).val (g x))) :=
  congrArg Subtype.val (cx_actual_native_three_typed_projection_pullback E M F N g hg r w)

#print axioms raw_d_two_on_actual_three_mfderiv_slots
#print axioms raw_both_degree_two_type_components_on_actual_fields
#print axioms raw_arbitrary_smooth_three_true_projection_fields
