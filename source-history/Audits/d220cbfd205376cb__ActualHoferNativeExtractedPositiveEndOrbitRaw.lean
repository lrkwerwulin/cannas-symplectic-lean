import CannasHarness.Chapter11HoferNativeExtractedPositiveEndOrbit

set_option autoImplicit false
set_option warningAsError true
noncomputable section
open scoped ContDiff Manifold ENNReal Topology NNReal
open Set Filter Function MeasureTheory Manifold
open CannasHarness.Smooth CannasHarness.Smooth.Ch11HoferEnergy
  CannasHarness.Smooth.Ch11HoferHalfStrip CannasHarness.Smooth.Ch11HoferNativeAscoli
  CannasHarness.Smooth.Ch11HoferSliceLimit
namespace ActualHoferNativeExtractedPositiveEndOrbitRaw

theorem actual_finite_hofer_upward_escaping_late_tangent_control_extracts_reeb_orbit
    {E M B : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
    [T2Space M] [CompactSpace M] [FiniteDimensional ℝ E] [MetricSpace B]
    (α : Form E M 1) (hα : α.IsSmooth) (R : SmoothVectorField E M)
    (hR : IsReebVectorField α R) (J : M→E→E) (F : NativeHalfStripCRMap α R J)
    (hJ2 : ∀ (p : M) (w : E), Form.eval₁ α p w=0 → J p (J p w)= -w)
    (hPos : ∀ p w, Form.eval₁ α p w=0 → w≠0 →
      0<Form.eval₂ (Form.exteriorDerivative α) p w (J p w))
    (hQ : Continuous (nativeVerticalHorizontalQuadratic α R J))
    (hSeam : ∀ s>0,F.u (s,1)=F.u (s,0))
    (hE : actualOpenDomainHoferEnergy α F.u F.a (Ioi (0:ℝ) ×ˢ Ioc (0:ℝ) 1)<(∞ : ℝ≥0∞))
    (hEscape : ∀ C : ℝ, ∀ᶠ s in atTop, ∀ t∈Icc (0:ℝ) 1,C≤F.a (s,t))
    (b : TangentBundle 𝓘(ℝ,E) M ≃ₜ B) (K : Set B) (hK : IsCompact K) (s₀ : ℝ)
    (hRange : ∀ s>s₀, ∀ t : ↥(Icc (-1:ℝ) 2),
      b (⟨F.u (s,t),mfderiv 𝓘(ℝ,ℝ×ℝ) 𝓘(ℝ,E) F.u (s,t) (0,1)⟩ :
        TangentBundle 𝓘(ℝ,E) M)∈K)
    (B₀ : ℝ≥0)
    (hLip : ∀ s>s₀, LipschitzWith B₀ (fun t : ↥(Icc (-1:ℝ) 2)=>
      b (⟨F.u (s,t),mfderiv 𝓘(ℝ,ℝ×ℝ) 𝓘(ℝ,E) F.u (s,t) (0,1)⟩ : TangentBundle 𝓘(ℝ,E) M))) :
    ∃ (L : ℝ) (s : ℕ→ℝ) (γ η : ℝ→M),
      0<L ∧ (∀ n,0<s n) ∧ Tendsto s atTop atTop ∧ ContMDiff 𝓘(ℝ,ℝ) 𝓘(ℝ,E) 1 γ ∧
      TendstoUniformlyOn (fun n t=>
        b (⟨F.u (s n,t),mfderiv 𝓘(ℝ,ℝ×ℝ) 𝓘(ℝ,E) F.u (s n,t) (0,1)⟩ : TangentBundle 𝓘(ℝ,E) M))
        (fun t=>b (⟨γ t,mfderiv 𝓘(ℝ,ℝ) 𝓘(ℝ,E) γ t (1:ℝ)⟩ : TangentBundle 𝓘(ℝ,E) M))
        atTop (Icc (0:ℝ) 1) ∧
      Tendsto (fun r : ℝ=>∫ t in (0:ℝ)..1,
        Form.eval₁ α (F.u (r,t)) (mfderiv 𝓘(ℝ,ℝ×ℝ) 𝓘(ℝ,E) F.u (r,t) (0,1))) atTop (𝓝 L) ∧
      L=(∫ t in (0:ℝ)..1,Form.eval₁ α (γ t) (mfderiv 𝓘(ℝ,ℝ) 𝓘(ℝ,E) γ t (1:ℝ))) ∧
      IsMIntegralCurve (I:=𝓘(ℝ,E)) η R.atPoint ∧ Function.Periodic η L ∧
      η 0=γ 0 ∧ (∃ t,η t≠η 0) ∧
      ∀ t∈Icc (0:ℝ) 1,
        γ t=η (∫ x in (0:ℝ)..t,Form.eval₁ α (γ x) (mfderiv 𝓘(ℝ,ℝ) 𝓘(ℝ,E) γ x (1:ℝ))) := by
  have hC : Tendsto (fun δ : ℝ=>(B₀:ℝ)*δ) (𝓝 0) (𝓝 0) := by
    have hc : Continuous (fun δ : ℝ=>(B₀:ℝ)*δ) := continuous_const.mul continuous_id
    simpa only [mul_zero] using (hc.continuousAt (x:=0)).tendsto
  apply actual_finite_hofer_positive_end_native_C1_extraction_and_reeb_orbit α hα R hR J F hJ2 hPos hQ
    hSeam hE (actual_hofer_uniform_positive_end_mean_escape F.a F.smooth_a hEscape) b K hK s₀ hRange
  apply Metric.equicontinuous_of_continuity_modulus (fun δ : ℝ=>(B₀:ℝ)*δ) hC
  intro x y s
  exact (hLip s s.2).dist_le_mul x y

#print axioms actual_finite_hofer_upward_escaping_late_tangent_control_extracts_reeb_orbit
end ActualHoferNativeExtractedPositiveEndOrbitRaw
