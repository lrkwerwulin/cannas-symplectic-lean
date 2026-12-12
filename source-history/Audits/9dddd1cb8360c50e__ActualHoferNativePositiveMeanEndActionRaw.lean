import CannasHarness.Chapter11HoferNativePositiveEndAction

set_option autoImplicit false
set_option warningAsError true
noncomputable section
open scoped ContDiff Manifold ENNReal Topology
open Set Filter MeasureTheory
open CannasHarness.Smooth CannasHarness.Smooth.Ch11HoferEnergy CannasHarness.Smooth.Ch11HoferHalfStrip

namespace ActualHoferNativePositiveMeanEndActionRaw

theorem actual_positive_native_end_has_signed_action_limit_with_exact_tail_deficit
    {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
    (α : Form E M 1) (hα : α.IsSmooth) (R : SmoothVectorField E M)
    (hR : IsReebVectorField α R) (J : M→E→E) (F : NativeHalfStripCRMap α R J)
    (hJ : ∀ p v, Form.eval₁ α p v=0 →
      0≤Form.eval₂ (Form.exteriorDerivative α) p v (J p v))
    (huSeam : ∀ s>0,F.u (s,1)=F.u (s,0))
    (hE : actualOpenDomainHoferEnergy α F.u F.a (Ioi (0:ℝ) ×ˢ Ioc (0:ℝ) 1)<(∞ : ℝ≥0∞))
    (hEscape : ∀ C : ℝ, ∀ᶠ s in atTop, ∀ t∈Icc (0:ℝ) 1,C≤F.a (s,t)) :
    ∃ L : ℝ, 0<L ∧ Tendsto (fun s : ℝ=>∫ t in (0:ℝ)..1,
      Form.eval₁ α (F.u (s,t)) (mfderiv 𝓘(ℝ,ℝ×ℝ) 𝓘(ℝ,E) F.u (s,t) (0,1)))
        atTop (𝓝 L) ∧
      ∀ r>0, L=(∫ t in (0:ℝ)..1,
        Form.eval₁ α (F.u (r,t)) (mfderiv 𝓘(ℝ,ℝ×ℝ) 𝓘(ℝ,E) F.u (r,t) (0,1)))+
        (∫⁻ z in (Ioi r ×ˢ Ioc (0:ℝ) 1),
          ENNReal.ofReal (Form.eval₂ (Form.exteriorDerivative α) (F.u z)
            (reebProjection α R (F.u z) (mfderiv 𝓘(ℝ,ℝ×ℝ) 𝓘(ℝ,E) F.u z (1,0)))
            (J (F.u z) (reebProjection α R (F.u z) (mfderiv 𝓘(ℝ,ℝ×ℝ) 𝓘(ℝ,E) F.u z (1,0)))))
            ∂(volume.prod volume)).toReal := by
  exact actual_finite_hofer_halfStrip_positive_mean_end_has_positive_action α hα R hR J F hJ huSeam hE
    (actual_hofer_uniform_positive_end_mean_escape F.a F.smooth_a hEscape)

#print axioms actual_positive_native_end_has_signed_action_limit_with_exact_tail_deficit
end ActualHoferNativePositiveMeanEndActionRaw
