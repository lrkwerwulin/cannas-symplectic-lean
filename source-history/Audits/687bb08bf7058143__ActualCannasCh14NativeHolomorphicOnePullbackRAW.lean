import CannasHarness.Chapter14ActualNativeHolomorphicOneProjections

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 970000
noncomputable section

open CannasHarness.Chapter14ActualComplexification
open scoped ContDiff Manifold TensorProduct

variable (E M F N : Type*) [NormedAddCommGroup E] [NormedSpace ℂ E] [NormedSpace ℝ E]
  [IsScalarTower ℝ ℂ E] [FiniteDimensional ℝ E] [TopologicalSpace M] [ChartedSpace E M]
  [IsManifold 𝓘(ℂ,E) ∞ M] [NormedAddCommGroup F] [NormedSpace ℂ F] [NormedSpace ℝ F]
  [IsScalarTower ℝ ℂ F] [FiniteDimensional ℝ F] [TopologicalSpace N] [ChartedSpace F N]
  [IsManifold 𝓘(ℂ,F) ∞ N]

theorem raw_native_one_both_true_projections (g : M → N)
    (hg : ContMDiff 𝓘(ℂ,E) 𝓘(ℂ,F) ∞ g) (w : cxNativeCoeffSections F N ∞ 1) :
    (cxNativeCoeffTypeProjection E M (0 : Fin 2) (cxActualNativePullbackOne E M F N g hg w)).val =
      (fun x => cxAltRealPull (mfderiv 𝓘(ℝ,E) 𝓘(ℝ,F) g x).toLinearMap
        ((cxNativeCoeffTypeProjection F N (0 : Fin 2) w).val (g x))) ∧
    (cxNativeCoeffTypeProjection E M (1 : Fin 2) (cxActualNativePullbackOne E M F N g hg w)).val =
      (fun x => cxAltRealPull (mfderiv 𝓘(ℝ,E) 𝓘(ℝ,F) g x).toLinearMap
        ((cxNativeCoeffTypeProjection F N (1 : Fin 2) w).val (g x))) :=
  ⟨congrArg Subtype.val (cx_actual_native_one_typed_projection_pullback E M F N g hg 0 w),
    congrArg Subtype.val (cx_actual_native_one_typed_projection_pullback E M F N g hg 1 w)⟩

theorem raw_native_one_pure_actual_derivative (g : M → N)
    (hg : ContMDiff 𝓘(ℂ,E) 𝓘(ℂ,F) ∞ g) (p : Fin 2)
    (w : cxNativeCoeffTypeSections F N ∞ 1 p) (x : M)
    (a : ℂ) (v : TangentSpace 𝓘(ℝ,E) x) :
    (cxActualNativePullbackOneType E M F N g hg p w).val x (fun _ => a ⊗ₜ[ℝ] v) =
      w.val (g x) (fun _ => a ⊗ₜ[ℝ] mfderiv 𝓘(ℝ,E) 𝓘(ℝ,F) g x v) :=
  cx_native_field_pull_on_pure_tensors E M F N g w.val x (fun _ => a) (fun _ => v)

#print axioms raw_native_one_both_true_projections
#print axioms raw_native_one_pure_actual_derivative
