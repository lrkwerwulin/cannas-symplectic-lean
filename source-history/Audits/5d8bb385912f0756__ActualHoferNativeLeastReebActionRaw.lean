import CannasHarness.Chapter11HoferNativeReebActionSpectrum

set_option autoImplicit false
set_option warningAsError true
noncomputable section
open scoped ContDiff Manifold
open Set Function Manifold MeasureTheory CannasHarness.Smooth CannasHarness.Smooth.Ch11HoferActionSpectrum

/-- The least actual contact integral is attained by a genuine Reeb
trajectory with an actual positive period, if any such witness exists. -/
theorem actual_hofer_native_least_reeb_action_raw
    {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace M] [T2Space M] [CompactSpace M] [ChartedSpace E M]
    [IsManifold 𝓘(ℝ,E) ∞ M]
    (α : Form E M 1) (R : SmoothVectorField E M) (hR : IsReebVectorField α R)
    (γ₀ : ℝ→M) (T₀ : ℝ) (hT₀ : 0<T₀)
    (hγ₀ : IsMIntegralCurve (I:=𝓘(ℝ,E)) γ₀ R.atPoint) (hPer₀ : Function.Periodic γ₀ T₀) :
    ∃ (γ : ℝ→M) (A : ℝ), 0<A ∧ IsMIntegralCurve (I:=𝓘(ℝ,E)) γ R.atPoint ∧
      Function.Periodic γ A ∧
      (∫ t in (0:ℝ)..A, Form.eval₁ α (γ t) (mfderiv 𝓘(ℝ,ℝ) 𝓘(ℝ,E) γ t (1:ℝ)))=A ∧
      ∀ (η : ℝ→M) (T : ℝ), 0<T → IsMIntegralCurve (I:=𝓘(ℝ,E)) η R.atPoint →
        Function.Periodic η T →
          A≤∫ t in (0:ℝ)..T, Form.eval₁ α (η t) (mfderiv 𝓘(ℝ,ℝ) 𝓘(ℝ,E) η t (1:ℝ)) := by
  have hN : (nativePositiveContactActionSpectrum α R).Nonempty :=
    ⟨nativeTrajectoryContactAction α γ₀ T₀,γ₀,T₀,hT₀,hγ₀,hPer₀,rfl⟩
  obtain ⟨A,hA,hLeast⟩ := actual_native_reeb_action_spectrum_attains_least_if_nonempty α R hR hN
  obtain ⟨γ,B,_,hγ,hPer,hAct⟩ := hLeast.1
  have hB : B=A := (actual_native_reeb_segment_action_eq_elapsed α R hR γ hγ B).symm.trans hAct
  subst B
  refine ⟨γ,A,hA,hγ,hPer,hAct,?_⟩
  intro η T hT hη hηPer
  exact hLeast.2 ⟨η,T,hT,hη,hηPer,rfl⟩

#print axioms actual_hofer_native_least_reeb_action_raw
