import CannasHarness.Chapter11HoferNativeAffineUpperBarrier

set_option autoImplicit false
set_option warningAsError true
noncomputable section
open scoped ContDiff Manifold ENNReal Topology
open Set Filter MeasureTheory
open CannasHarness.Smooth CannasHarness.Smooth.Ch11HoferEnergy
namespace ActualHoferNativeAffineUpperBarrierRaw

theorem literal_positive_hofer_periodic_end_exact_affine_upper_bound_all_late_points
    {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
    (α : Form E M 1) (hα : α.IsSmooth) (R : SmoothVectorField E M)
    (hR : IsReebVectorField α R) (J : M→E→E) (F : NativeHalfStripCRMap α R J)
    (hJ : ∀ p v, Form.eval₁ α p v=0 →
      0≤Form.eval₂ (Form.exteriorDerivative α) p v (J p v))
    (hSeam : ∀ s>0,F.u (s,1)=F.u (s,0))
    (hPer : ∀ s>0,∀ t : ℝ,F.a (s,t+1)=F.a (s,t))
    (hE : actualOpenDomainHoferEnergy α F.u F.a (Ioi (0:ℝ) ×ˢ Ioc (0:ℝ) 1)<(∞ : ℝ≥0∞))
    (hEscape : ∀ C : ℝ,∀ᶠ s in atTop,∀ t∈Icc (0:ℝ) 1,C≤F.a (s,t)) :
    let B := fun s : ℝ=>sSup ((fun t : ℝ=>F.a (s,t)) '' Icc (0:ℝ) 1)
    ∃ L : ℝ,0<L ∧
      Tendsto (fun s : ℝ=>∫ t in (0:ℝ)..1,
        Form.eval₁ α (F.u (s,t)) (mfderiv 𝓘(ℝ,ℝ×ℝ) 𝓘(ℝ,E) F.u (s,t) (0,1))) atTop (𝓝 L) ∧
      Tendsto (fun s : ℝ=>(∫ t in (0:ℝ)..1,F.a (s,t))/s) atTop (𝓝 L) ∧
      (∀ r>0,∀ s≥r,B s-L*s≤B r-L*r) ∧
      ∀ r>0,∀ s≥r,∀ t : ℝ,F.a (s,t)≤B r+L*(s-r) := by
  obtain ⟨L,hL,hA,hMean,hB,hF⟩ :=
    actual_finite_hofer_periodic_positive_end_affine_upper_barrier α hα R hR J F hJ hSeam hPer hE hEscape
  exact ⟨L,hL,hA,hMean,fun r hr s hs=>hB hr (hr.trans_le hs) hs,hF⟩

#print axioms literal_positive_hofer_periodic_end_exact_affine_upper_bound_all_late_points
end ActualHoferNativeAffineUpperBarrierRaw
