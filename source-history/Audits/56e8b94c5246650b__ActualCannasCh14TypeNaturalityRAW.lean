import CannasHarness.Chapter14ActualManifoldTypePullback

noncomputable section
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 700000

open scoped BigOperators Manifold TensorProduct
namespace ActualCannasCh14TypeNaturalityRAW
open CannasHarness.Chapter14ActualComplexification

section RealLinearComparison
variable (V W : Type*) [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]

theorem original_projector_commutes_with_actual_tensor_pull
    (JV : V →L[ℝ] V) (JW : W →L[ℝ] W)
    (hJV : ∀ v, JV (JV v) = -v) (hJW : ∀ w, JW (JW w) = -w)
    (L : V →L[ℝ] W) (hL : ∀ v, L (JV v) = JW (L v))
    {k : ℕ} (p : Fin (k+1)) (w : (ℂ ⊗[ℝ] W) [⋀^Fin k]→ₗ[ℂ] ℂ)
    (x : Fin k → ℂ ⊗[ℝ] V) :
    (cxNativeGradeDecomposition V JV k hJV (w.compLinearMap (L.toLinearMap.baseChange ℂ)) p).val x =
      (cxNativeGradeDecomposition W JW k hJW w p).val (fun i => L.toLinearMap.baseChange ℂ (x i)) := by
  exact congrArg (fun f : ActualAlt (Fin k) (Cx V) => f x)
    (DFunLike.congr_fun
      (cx_native_real_tangent_projection_natural V W JV hJV JW hJW L hL p) w)

theorem original_canonical_pull_pairs_with_literal_real_transpose (L : V →L[ℝ] W)
    (f : W →L[ℝ] ℝ) (a b : ℂ) (v : V) :
    cxNativeCotangentCompare V
      ((ContinuousLinearMap.lcomp ℝ L).baseChange ℂ (a ⊗ₜ[ℝ] f))
      (b ⊗ₜ[ℝ] v) = a * b * (f (L v) : ℂ) := by
  change cxNativeCotangentCompare V ((cxRealCotPull V W L).baseChange ℂ (a ⊗ₜ[ℝ] f))
    (b ⊗ₜ[ℝ] v) = _
  rw [cx_native_cot_pull_pair, LinearMap.comp_apply, LinearMap.baseChange_tmul, cx_native_cotangent_pair_tmul]
  rfl

end RealLinearComparison

section NativeManifold
variable (E M F N : Type*)
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace M] [ChartedSpace E M]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    [TopologicalSpace N] [ChartedSpace F N]

theorem original_fieldwise_type_naturality_uses_actual_native_mfderiv
    (JM : (x : M) → TangentSpace 𝓘(ℝ,E) x →L[ℝ] TangentSpace 𝓘(ℝ,E) x)
    (JN : (y : N) → TangentSpace 𝓘(ℝ,F) y →L[ℝ] TangentSpace 𝓘(ℝ,F) y)
    (hJM : ∀ (x : M) (z : TangentSpace 𝓘(ℝ,E) x), JM x (JM x z) = -z)
    (hJN : ∀ (y : N) (z : TangentSpace 𝓘(ℝ,F) y), JN y (JN y z) = -z)
    (g : M → N)
    (hg : ∀ (x : M) (z : TangentSpace 𝓘(ℝ,E) x),
      mfderiv 𝓘(ℝ,E) 𝓘(ℝ,F) g x (JM x z) =
        JN (g x) (mfderiv 𝓘(ℝ,E) 𝓘(ℝ,F) g x z))
    {k : ℕ} (p : Fin (k+1))
    (w : (y : N) → (ℂ ⊗[ℝ] TangentSpace 𝓘(ℝ,F) y) [⋀^Fin k]→ₗ[ℂ] ℂ)
    (x : M) (a : Fin k → ℂ ⊗[ℝ] TangentSpace 𝓘(ℝ,E) x) :
    cxNativeFieldProjection E M JM hJM p (cxNativeFieldPull E M F N g w) x a =
      cxNativeFieldProjection F N JN hJN p w (g x)
        (fun i => (mfderiv 𝓘(ℝ,E) 𝓘(ℝ,F) g x).toLinearMap.baseChange ℂ (a i)) := by
  exact (congrArg (fun v : cxNativeAltField E M k => v x a)
    (cx_native_field_projection_natural E M F N JM JN hJM hJN g hg p w)).trans
    (cx_native_field_pull_eval E M F N g (cxNativeFieldProjection F N JN hJN p w) x a)

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ F] in
theorem original_model_transport_is_actual_conjugation
    (L : E ≃L[ℝ] F) (J : E →L[ℝ] E) (x : F) :
    cxTransportJ E F L J x = L (J (L.symm x)) :=
  rfl

end NativeManifold

#print axioms original_projector_commutes_with_actual_tensor_pull
#print axioms original_canonical_pull_pairs_with_literal_real_transpose
#print axioms original_fieldwise_type_naturality_uses_actual_native_mfderiv
#print axioms original_model_transport_is_actual_conjugation
end ActualCannasCh14TypeNaturalityRAW
