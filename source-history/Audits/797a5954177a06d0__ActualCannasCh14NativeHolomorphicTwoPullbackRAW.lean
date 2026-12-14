import CannasHarness.Chapter14ActualNativeHolomorphicTwoProjections

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 930000
noncomputable section

open CannasHarness.Chapter14ActualComplexification
open scoped ContDiff Manifold TensorProduct

variable (E M F N : Type*) [NormedAddCommGroup E] [NormedSpace ℂ E] [NormedSpace ℝ E]
  [IsScalarTower ℝ ℂ E] [FiniteDimensional ℝ E] [TopologicalSpace M] [ChartedSpace E M]
  [IsManifold 𝓘(ℂ,E) ∞ M] [NormedAddCommGroup F] [NormedSpace ℂ F] [NormedSpace ℝ F]
  [IsScalarTower ℝ ℂ F] [FiniteDimensional ℝ F] [TopologicalSpace N] [ChartedSpace F N]
  [IsManifold 𝓘(ℂ,F) ∞ N]

theorem raw_native_arbitrary_two_true_projection_fields (g : M → N)
    (hg : ContMDiff 𝓘(ℂ,E) 𝓘(ℂ,F) ∞ g) (w : cxNativeCoeffSections F N ∞ 2) :
    ∀ p : Fin 3,
    (cxNativeCoeffTypeProjection E M p (cxActualNativePullbackTwo E M F N g hg w)).val =
      (fun x => cxAltRealPull (mfderiv 𝓘(ℝ,E) 𝓘(ℝ,F) g x).toLinearMap
        ((cxNativeCoeffTypeProjection F N p w).val (g x))) :=
  fun p => congrArg Subtype.val (cx_actual_native_two_typed_projection_pullback E M F N g hg p w)

theorem raw_native_arbitrary_two_true_slots (g : M → N)
    (hg : ContMDiff 𝓘(ℂ,E) 𝓘(ℂ,F) ∞ g) (w : cxNativeCoeffSections F N ∞ 2)
    (x : M) (a : Fin 2 → ℂ) (v : Fin 2 → TangentSpace 𝓘(ℝ,E) x) :
    (cxActualNativePullbackTwo E M F N g hg w).val x (fun i => a i ⊗ₜ[ℝ] v i) =
      w.val (g x) (fun i => a i ⊗ₜ[ℝ] mfderiv 𝓘(ℝ,E) 𝓘(ℝ,F) g x (v i)) :=
  cx_native_field_pull_on_pure_tensors E M F N g w.val x a v

theorem raw_native_one_d_into_the_same_two_map (g : M → N)
    (hg : ContMDiff 𝓘(ℂ,E) 𝓘(ℂ,F) ∞ g) (w : cxNativeCoeffSections F N ∞ 1) :
    cxActualNativeSmoothExterior E M (cxActualNativePullbackOne E M F N g hg w) =
      cxActualNativePullbackTwo E M F N g hg (cxActualNativeSmoothExterior F N w) :=
  cx_actual_native_d_one_pullback_two_bundled E M F N g hg w

#print axioms raw_native_arbitrary_two_true_projection_fields
#print axioms raw_native_arbitrary_two_true_slots
#print axioms raw_native_one_d_into_the_same_two_map
