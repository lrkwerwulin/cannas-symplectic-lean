import CannasHarness.Chapter11HoferNativeUnscaledAngularL1

set_option autoImplicit false
set_option warningAsError true
noncomputable section
open scoped ContDiff Manifold ENNReal Topology
open Set Filter MeasureTheory
open CannasHarness.Smooth CannasHarness.Smooth.Ch11HoferEnergy
namespace ActualHoferNativeUnscaledAngularConvergenceRaw

theorem literal_positive_hofer_end_has_unscaled_upper_excess_and_L1_decay
    {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
    (α : Form E M 1) (hα : α.IsSmooth) (R : SmoothVectorField E M)
    (hR : IsReebVectorField α R) (J : M→E→E) (F : NativeHalfStripCRMap α R J)
    (hJ : ∀ p v,Form.eval₁ α p v=0→0≤Form.eval₂ (Form.exteriorDerivative α) p v (J p v))
    (hSeam : ∀ s>0,F.u (s,1)=F.u (s,0))
    (hPer : ∀ s>0,∀ t : ℝ,F.a (s,t+1)=F.a (s,t))
    (hE : actualOpenDomainHoferEnergy α F.u F.a (Ioi (0:ℝ) ×ˢ Ioc (0:ℝ) 1)<(∞ : ℝ≥0∞))
    (hEscape : ∀ C : ℝ,∀ᶠ s in atTop,∀ t∈Icc (0:ℝ) 1,C≤F.a (s,t)) :
    let m := fun s : ℝ=>∫ t in (0:ℝ)..1,F.a (s,t)
    let D := fun s : ℝ=>sSup ((fun t : ℝ=>F.a (s,t)) '' Icc (0:ℝ) 1)-m s
    let H := fun z : ℝ×ℝ=>
      let v := reebProjection α R (F.u z) (mfderiv 𝓘(ℝ,ℝ×ℝ) 𝓘(ℝ,E) F.u z (1,0))
      Form.eval₂ (Form.exteriorDerivative α) (F.u z) v (J (F.u z) v)
    let T := fun r : ℝ=>(∫⁻ z in (Ioi r×ˢ Ioc (0:ℝ) 1),ENNReal.ofReal (H z) ∂(volume.prod volume)).toReal
    ∃ L : ℝ,0<L ∧
      Tendsto (fun s : ℝ=>∫ t in (0:ℝ)..1,
        Form.eval₁ α (F.u (s,t)) (mfderiv 𝓘(ℝ,ℝ×ℝ) 𝓘(ℝ,E) F.u (s,t) (0,1))) atTop (𝓝 L) ∧
      (∀ r>0,D (r+1)≤(1-Real.pi⁻¹)*D r+T r) ∧
      Tendsto D atTop (𝓝 0) ∧
      Tendsto (fun s : ℝ=>∫ t in (0:ℝ)..1,|F.a (s,t)-m s|) atTop (𝓝 0) :=
  actual_finite_hofer_periodic_positive_end_unscaled_angular_L1 α hα R hR J F hJ hSeam hPer hE hEscape

#print axioms literal_positive_hofer_end_has_unscaled_upper_excess_and_L1_decay
end ActualHoferNativeUnscaledAngularConvergenceRaw
