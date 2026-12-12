import CannasHarness.Chapter11HoferNativeMeanDriftFirstMoment

set_option autoImplicit false
set_option warningAsError true
noncomputable section
open scoped ContDiff Manifold ENNReal Topology
open Set Filter MeasureTheory
open CannasHarness.Smooth CannasHarness.Smooth.Ch11HoferEnergy
namespace ActualHoferNativeMeanDriftFirstMomentRaw

theorem literal_hofer_horizontal_first_moment_determines_actual_mean_intercept
    {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
    (α : Form E M 1) (hα : α.IsSmooth) (R : SmoothVectorField E M)
    (hR : IsReebVectorField α R) (J : M→E→E) (F : NativeHalfStripCRMap α R J)
    (hJ : ∀ p v, Form.eval₁ α p v=0 →
      0≤Form.eval₂ (Form.exteriorDerivative α) p v (J p v))
    (hSeam : ∀ s>0,F.u (s,1)=F.u (s,0))
    (hE : actualOpenDomainHoferEnergy α F.u F.a (Ioi (0:ℝ) ×ˢ Ioc (0:ℝ) 1)<(∞ : ℝ≥0∞))
    (r : ℝ) (hr : 0<r) :
    let m := fun s : ℝ=>∫ t in (0:ℝ)..1,F.a (s,t)
    let A := fun s : ℝ=>∫ t in (0:ℝ)..1,
      Form.eval₁ α (F.u (s,t)) (mfderiv 𝓘(ℝ,ℝ×ℝ) 𝓘(ℝ,E) F.u (s,t) (0,1))
    let H := fun z : ℝ×ℝ=>
      let v := reebProjection α R (F.u z) (mfderiv 𝓘(ℝ,ℝ×ℝ) 𝓘(ℝ,E) F.u z (1,0))
      Form.eval₂ (Form.exteriorDerivative α) (F.u z) v (J (F.u z) v)
    let moment := ∫⁻ z in (Ioi r ×ˢ Ioc (0:ℝ) 1), ENNReal.ofReal (z.1-r)*ENNReal.ofReal (H z)
      ∂(volume.prod volume)
    ∃ L : ℝ, Tendsto A atTop (𝓝 L) ∧
      (moment<(∞ : ℝ≥0∞) → Tendsto (fun s : ℝ=>m s-L*s) atTop (𝓝 (m r-L*r-moment.toReal))) ∧
      (moment=(∞ : ℝ≥0∞) → Tendsto (fun s : ℝ=>m s-L*s) atTop atBot) :=
  actual_finite_hofer_renormalized_mean_first_moment_dichotomy α hα R hR J F hJ hSeam hE r hr

#print axioms literal_hofer_horizontal_first_moment_determines_actual_mean_intercept
end ActualHoferNativeMeanDriftFirstMomentRaw
