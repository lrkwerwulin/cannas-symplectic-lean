import CannasHarness.Chapter11HoferNativeStrictPositiveEndPeriodicOrbit

set_option autoImplicit false
set_option warningAsError true
noncomputable section
open scoped ContDiff Manifold ENNReal Topology
open Set Filter MeasureTheory Manifold Bundle
open CannasHarness.Smooth CannasHarness.Smooth.Ch11HoferEnergy
namespace ActualHoferNativeStrictJGivenEndOrbitRaw

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
  [T2Space M] [CompactSpace M] [FiniteDimensional ℝ E]
local notation "IE" => 𝓘(ℝ,E)
local notation "TB" => TangentBundle IE M

theorem literal_hofer_exact_action_period_of_given_positive_end
    (α : Form E M 1) (hα : α.IsSmooth) (R : SmoothVectorField E M)
    (hR : IsReebVectorField α R) (J : M→E→L[ℝ]E)
    (hJC : Continuous (fun w : TB=>(⟨w.proj,J w.proj w.2⟩ : TB)))
    (hJPos : ∀ (p : M) (v : E),Form.eval₁ α p v=0→v≠0→
      0<Form.eval₂ (Form.exteriorDerivative α) p v (J p v))
    (F : NativeHalfStripCRMap α R (fun p v=>J p v))
    (hSeam : ∀ s>0,F.u (s,1)=F.u (s,0))
    (hPer : ∀ s>0,∀ t : ℝ,F.a (s,t+1)=F.a (s,t))
    (hE : actualOpenDomainHoferEnergy α F.u F.a (Ioi (0:ℝ) ×ˢ Ioc (0:ℝ) 1)<(∞ : ℝ≥0∞))
    (hEscape : ∀ C : ℝ,∀ᶠ s in atTop,∀ t∈Icc (0:ℝ) 1,C≤F.a (s,t)) :
    ∃ (L : ℝ) (η : ℝ→M),0<L ∧
      Tendsto (fun r : ℝ=>∫ t in (0:ℝ)..1,
        Form.eval₁ α (F.u (r,t)) (mfderiv 𝓘(ℝ,ℝ×ℝ) IE F.u (r,t) (0,1))) atTop (𝓝 L) ∧
      IsMIntegralCurve (I:=IE) η R.atPoint ∧
      (∀ t : ℝ,η (t+L)=η t) ∧ (∃ t,η t≠η 0) :=
  actual_finite_hofer_strict_J_periodic_escaping_end_exact_action_orbit
    α hα R hR J hJC hJPos F hSeam hPer hE hEscape

#print axioms literal_hofer_exact_action_period_of_given_positive_end
end ActualHoferNativeStrictJGivenEndOrbitRaw
