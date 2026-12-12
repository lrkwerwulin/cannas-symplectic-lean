import CannasHarness.Chapter11HoferNativeTrivialCylinderExactEnergy

set_option autoImplicit false
set_option warningAsError true
noncomputable section
open scoped ContDiff Manifold ENNReal
open Set Function Manifold MeasureTheory CannasHarness.Smooth CannasHarness.Smooth.Ch11HoferEnergy

/-- The actual cutoff supremum on a fundamental strip is exactly
the given period, with the two maps explicitly (Ts,γ(Tt)). -/
theorem actual_hofer_native_literal_trivial_cylinder_energy_raw
    {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace M] [T2Space M] [CompactSpace M] [ChartedSpace E M]
    [IsManifold 𝓘(ℝ,E) ∞ M]
    (α : Form E M 1) (hα : α.IsSmooth) (R : SmoothVectorField E M)
    (hR : IsReebVectorField α R) (γ : ℝ→M) (hγ : IsMIntegralCurve (I:=𝓘(ℝ,E)) γ R.atPoint)
    (T : ℝ) (hT : 0<T) (hPer : Function.Periodic γ T) :
    (⨆ c : AdmissibleHoferCutoff, ∫⁻ z in ((univ:Set ℝ) ×ˢ Ioc (0:ℝ) 1),
      ENNReal.ofReal (Form.eval₂ (Form.exteriorDerivative (fun x : ℝ×ℝ =>
        c.toFun (T*x.1) • (Form.pullback (E:=ℝ×ℝ) (fun y : ℝ×ℝ=>γ (T*y.2)) α) x))
        z (1,0) (0,1)) ∂(volume.prod volume))=ENNReal.ofReal T := by
  exact actual_native_trivial_cylinder_hofer_energy_eq_period α hα R hR γ hγ T hT hPer

#print axioms actual_hofer_native_literal_trivial_cylinder_energy_raw
