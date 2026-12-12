import CannasHarness.Chapter11HoferNativeUniformReturnTimeBound
set_option autoImplicit false
set_option warningAsError true
open Set Function Manifold
open scoped ContDiff Manifold
open CannasHarness.Smooth Ch11HoferNativeUniformReturnTimeBound

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
  [FiniteDimensional ℝ E] [T2Space M] [CompactSpace M]

theorem auditActualHoferTrueReebPositivePeriodBound
    (α : Form E M 1) (R : SmoothVectorField E M) (hR : IsReebVectorField α R) :
    ∃ δ>0,∀(γ : ℝ→M),IsMIntegralCurve (I:=𝓘(ℝ,E)) γ R.atPoint→
      ∀ T : ℝ,0<T→Periodic γ T→δ≤T :=
  actual_hofer_native_reeb_periods_have_positive_uniform_lower_bound α R hR

#print axioms auditActualHoferTrueReebPositivePeriodBound
#print axioms actual_hofer_native_nonsingular_positive_return_times_lower_bound
