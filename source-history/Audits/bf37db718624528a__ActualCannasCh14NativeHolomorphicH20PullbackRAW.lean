import CannasHarness.Chapter14ActualNativeHolomorphicTwoCrossChart

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1140000
noncomputable section

open Module ChartedSpace CannasHarness.Chapter14ActualComplexification
open scoped ContDiff Manifold

variable (E M F N : Type*) [NormedAddCommGroup E] [NormedSpace ℂ E] [NormedSpace ℝ E]
  [IsScalarTower ℝ ℂ E] [FiniteDimensional ℝ E] [TopologicalSpace M] [ChartedSpace E M]
  [IsManifold 𝓘(ℂ,E) ∞ M] [NormedAddCommGroup F] [NormedSpace ℂ F] [NormedSpace ℝ F]
  [IsScalarTower ℝ ℂ F] [FiniteDimensional ℝ F] [TopologicalSpace N] [ChartedSpace F N]
  [IsManifold 𝓘(ℂ,F) ∞ N]
variable {κ ν : Type*} [Fintype κ] [Fintype ν]

theorem raw_native_h20_local_coefficient_pullback_at_mapped_chart
    (BE : Basis κ ℂ (Cx E)) (BF : Basis ν ℂ (Cx F)) (g : M → N)
    (hg : ContMDiff 𝓘(ℂ,E) 𝓘(ℂ,F) ∞ g) (w : cxActualNativeSmoothBidegree F N 2 0)
    (a : M) (b : N) (x : M) (ha : x ∈ (chartAt E a).source) (hb : g x ∈ (chartAt F b).source)
    (h : ∀ t : Fin 2 → ν, DifferentiableAt ℂ (fun y =>
      cxActualAtlasFormInChart F N b w.val y (fun i => BF (t i))) (chartAt F b (g x))) :
    ∀ t : Fin 2 → κ, DifferentiableAt ℂ (fun y => cxActualAtlasFormInChart E M a
      (cxActualNativePullbackTwoType E M F N g hg (2 : Fin 3) w).val y (fun i => BE (t i)))
      (chartAt E a x) := by
  have hz := cx_actual_map_in_charts_point E M F N g a x b ha hb
  apply cx_actual_native_h20_cross_chart_holomorphic_coeff_at E M F N BE BF g hg w a b (chartAt E a x) hz
  rw [cx_actual_map_in_charts_value E M F N g a x b ha]
  exact h

omit [NormedAddCommGroup F] [NormedSpace ℂ F] [NormedSpace ℝ F] [IsScalarTower ℝ ℂ F]
  [FiniteDimensional ℝ F] [TopologicalSpace N] [ChartedSpace F N] [IsManifold 𝓘(ℂ,F) ∞ N] in
theorem raw_native_h20_class_has_actual_holomorphic_two_coefficients (B : Basis κ ℂ (Cx E))
    (c : cxActualNativeDolbeaultCohomology E M 2 0) :
    ∃ u : cxActualNativeDolbeaultCycles E M 2 0,
      cxActualNativeDolbeaultClass E M 2 0 u = c ∧
      ∀ (a : M) (t : Fin 2 → κ), DifferentiableOn ℂ
        (fun y => cxActualAtlasFormInChart E M a u.val.val y (fun i => B (t i)))
        (chartAt E a).target := by
  obtain ⟨u,hu⟩ := cx_actual_native_dolbeault_class_surjective E M 2 0 c
  exact ⟨u,hu,(cx_actual_native_h20_bar_zero_iff_holomorphic_chart_coeff E M B u.val).mp u.property⟩

theorem raw_native_h20_class_real_mfderiv_representative (g : M → N)
    (hg : ContMDiff 𝓘(ℂ,E) 𝓘(ℂ,F) ∞ g) (u : cxActualNativeDolbeaultCycles F N 2 0) :
    ∃ v : cxActualNativeDolbeaultCycles E M 2 0,
      cxActualNativeDolbeaultH20Pullback E M F N g hg (cxActualNativeDolbeaultClass F N 2 0 u) =
        cxActualNativeDolbeaultClass E M 2 0 v ∧
      v.val.val = fun x => cxAltRealPull (mfderiv 𝓘(ℝ,E) 𝓘(ℝ,F) g x).toLinearMap (u.val.val (g x)) :=
  ⟨cxActualNativeDolbeaultH20CyclePullback E M F N g hg u,
    cx_actual_native_h20_pullback_class E M F N g hg u,rfl⟩

#print axioms raw_native_h20_local_coefficient_pullback_at_mapped_chart
#print axioms raw_native_h20_class_has_actual_holomorphic_two_coefficients
#print axioms raw_native_h20_class_real_mfderiv_representative
