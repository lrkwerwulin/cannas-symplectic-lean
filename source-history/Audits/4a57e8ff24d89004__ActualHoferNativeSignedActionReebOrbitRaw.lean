import CannasHarness.Chapter11HoferNativeGivenEndActionReebOrbit

set_option autoImplicit false
set_option warningAsError true
noncomputable section
open scoped ContDiff Manifold ENNReal Topology
open Set Filter Function Manifold MeasureTheory
open CannasHarness.Smooth CannasHarness.Smooth.Ch11HoferEnergy
  CannasHarness.Smooth.Ch11HoferHalfStrip CannasHarness.Smooth.Ch11HoferSliceLimit
namespace ActualHoferNativeSignedActionReebOrbitRaw

theorem actual_positive_end_C1_limit_has_period_equal_to_the_signed_contact_action
    {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
    [T2Space M] [CompactSpace M] [FiniteDimensional ℝ E]
    (α : Form E M 1) (hα : α.IsSmooth) (R : SmoothVectorField E M)
    (hR : IsReebVectorField α R) (J : M→E→E) (F : NativeHalfStripCRMap α R J)
    (hJ2 : ∀ (p : M) (w : E), Form.eval₁ α p w=0 → J p (J p w)= -w)
    (hPos : ∀ p w, Form.eval₁ α p w=0 → w≠0 →
      0<Form.eval₂ (Form.exteriorDerivative α) p w (J p w))
    (hQ : Continuous (nativeVerticalHorizontalQuadratic α R J))
    (hSeam : ∀ s>0,F.u (s,1)=F.u (s,0))
    (hE : actualOpenDomainHoferEnergy α F.u F.a (Ioi (0:ℝ) ×ˢ Ioc (0:ℝ) 1)<(∞ : ℝ≥0∞))
    (hEscape : ∀ C : ℝ, ∀ᶠ s in atTop, ∀ t∈Icc (0:ℝ) 1,C≤F.a (s,t))
    (γ : ℝ→M) (hγ : ContMDiff 𝓘(ℝ,ℝ) 𝓘(ℝ,E) 1 γ)
    (hLim : ∀ t∈Icc (0:ℝ) 1, Tendsto
      (fun s : ℝ=>(⟨F.u (s,t),mfderiv 𝓘(ℝ,ℝ×ℝ) 𝓘(ℝ,E) F.u (s,t) (0,1)⟩ :
        TangentBundle 𝓘(ℝ,E) M)) atTop
      (𝓝 (⟨γ t,mfderiv 𝓘(ℝ,ℝ) 𝓘(ℝ,E) γ t (1:ℝ)⟩ : TangentBundle 𝓘(ℝ,E) M)))
    (bound : ℝ→ℝ) (hBoundI : IntervalIntegrable bound volume (0:ℝ) 1)
    (hBound : ∀ᶠ s in atTop, ∀ t∈Icc (0:ℝ) 1,
      ‖Form.eval₁ α (F.u (s,t)) (mfderiv 𝓘(ℝ,ℝ×ℝ) 𝓘(ℝ,E) F.u (s,t) (0,1))‖≤bound t) :
    ∃ T : ℝ, 0<T ∧
      Tendsto (fun s : ℝ=>∫ t in (0:ℝ)..1,
        Form.eval₁ α (F.u (s,t)) (mfderiv 𝓘(ℝ,ℝ×ℝ) 𝓘(ℝ,E) F.u (s,t) (0,1))) atTop (𝓝 T) ∧
      T=(∫ t in (0:ℝ)..1, Form.eval₁ α (γ t) (mfderiv 𝓘(ℝ,ℝ) 𝓘(ℝ,E) γ t (1:ℝ))) ∧
      ∃ η : ℝ→M, IsMIntegralCurve (I:=𝓘(ℝ,E)) η R.atPoint ∧ Function.Periodic η T ∧
        η 0=γ 0 ∧ (∃ t,η t≠η 0) ∧ ∀ t∈Icc (0:ℝ) 1,
          γ t=η (∫ x in (0:ℝ)..t,Form.eval₁ α (γ x) (mfderiv 𝓘(ℝ,ℝ) 𝓘(ℝ,E) γ x (1:ℝ))) := by
  exact actual_finite_hofer_escaping_end_given_C1_limit_period_eq_action α hα R hR J F hJ2 hPos hQ
    hSeam hE (actual_hofer_uniform_positive_end_mean_escape F.a F.smooth_a hEscape)
    γ hγ hLim bound hBoundI hBound

#print axioms actual_positive_end_C1_limit_has_period_equal_to_the_signed_contact_action
end ActualHoferNativeSignedActionReebOrbitRaw
