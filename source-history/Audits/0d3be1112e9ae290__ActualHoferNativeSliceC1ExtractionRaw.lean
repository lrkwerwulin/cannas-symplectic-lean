import CannasHarness.Chapter11HoferNativeSliceC1Extraction

set_option autoImplicit false
set_option warningAsError true
noncomputable section
open scoped ContDiff Manifold Topology NNReal
open Set Filter Function Metric
open CannasHarness.Smooth CannasHarness.Smooth.Ch11HoferEnergy
  CannasHarness.Smooth.Ch11HoferNativeAscoli CannasHarness.Smooth.Ch11HoferSliceLimit
namespace ActualHoferNativeSliceC1ExtractionRaw

theorem actual_real_vertical_tangent_sequence_with_compact_range_and_lipschitz_bound_has_C1_subsequence
    {E M B : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M] [MetricSpace B]
    (α : Form E M 1) (R : SmoothVectorField E M) (J : M→E→E)
    (F : NativeHalfStripCRMap α R J) (s : ℕ→ℝ) (hs : ∀ n,0<s n)
    (b : TangentBundle 𝓘(ℝ,E) M ≃ₜ B) (K : Set B) (hK : IsCompact K)
    (hRange : ∀ (n : ℕ) (t : ↥(Icc (-1:ℝ) 2)),
      b (⟨F.u (s n,t),mfderiv 𝓘(ℝ,ℝ×ℝ) 𝓘(ℝ,E) F.u (s n,t) (0,1)⟩ :
        TangentBundle 𝓘(ℝ,E) M)∈K)
    (C : ℝ≥0)
    (hLip : ∀ n, LipschitzWith C (fun t : ↥(Icc (-1:ℝ) 2)=>
      b (⟨F.u (s n,t),mfderiv 𝓘(ℝ,ℝ×ℝ) 𝓘(ℝ,E) F.u (s n,t) (0,1)⟩ :
        TangentBundle 𝓘(ℝ,E) M))) :
    ∃ (φ : ℕ→ℕ) (γ : ℝ→M), StrictMono φ ∧ ContMDiff 𝓘(ℝ,ℝ) 𝓘(ℝ,E) 1 γ ∧
      (∀ t∈Icc (0:ℝ) 1,
        b (⟨γ t,mfderiv 𝓘(ℝ,ℝ) 𝓘(ℝ,E) γ t (1:ℝ)⟩ : TangentBundle 𝓘(ℝ,E) M)∈K) ∧
      TendstoUniformlyOn (fun n t=>
        b (⟨F.u (s (φ n),t),mfderiv 𝓘(ℝ,ℝ×ℝ) 𝓘(ℝ,E) F.u (s (φ n),t) (0,1)⟩ :
          TangentBundle 𝓘(ℝ,E) M))
        (fun t=>b (⟨γ t,mfderiv 𝓘(ℝ,ℝ) 𝓘(ℝ,E) γ t (1:ℝ)⟩ : TangentBundle 𝓘(ℝ,E) M))
        atTop (Icc (0:ℝ) 1) := by
  have hC : Tendsto (fun δ : ℝ=>(C:ℝ)*δ) (𝓝 0) (𝓝 0) := by
    have h : Continuous (fun δ : ℝ=>(C:ℝ)*δ) := continuous_const.mul continuous_id
    simpa only [mul_zero] using (h.continuousAt (x:=0)).tendsto
  apply actual_hofer_slice_native_C1_subsequence α R J F s hs b K hK hRange
  apply Metric.equicontinuous_of_continuity_modulus (fun δ : ℝ=>(C:ℝ)*δ) hC
  intro x y n
  exact (hLip n).dist_le_mul x y

#print axioms actual_real_vertical_tangent_sequence_with_compact_range_and_lipschitz_bound_has_C1_subsequence
end ActualHoferNativeSliceC1ExtractionRaw
