import CannasHarness.Chapter27ActualSmoothRealOrbitFixedCurve

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 19000000

noncomputable section
open Set Function Topology
open scoped ContDiff Manifold

namespace CannasHarness.Smooth.Ch27ActualRealClosureCritical
open Ch27ClosedLiftLattice Ch27GeneralConvexity Ch27NativeMomentRegularity
open Ch27ActualClosureTorus Ch27IntegerSubtorus
open CannasHarness.Chapter29StandardCircleProductManifold

variable {I E M : Type*} [Fintype I] [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M] [T2Space M]

/-- Zero genuine fundamental direction iff the entire LITERAL
original torus closure fixes the same original point. The closed
stabilizer is obtained by continuity and Hausdorffness; fixation on
the actual entire real trajectory was established by its exact jet. -/
theorem actual_native_infinitesimal_zero_iff_real_closure_fixes :
    letI := standardCircleProductChartedSpace I
    ∀ (ψ : SmoothAction (CircleProductModel I) (I → Circle) E M)
      (p : M) (x : I → ℝ),
      ψ.fundamental (actualNativePeriodizationJet x) p=0 ↔
        ∀ g∈originalRealOneParameterClosure x, ψ.action g p=p := by
  letI := standardCircleProductChartedSpace I
  intro ψ p x
  rw [actual_native_real_torus_curve_fixed_iff ψ p x]
  constructor
  · intro h g hg
    have hO : Continuous (fun z => ψ.action z p) :=
      (ψ.smooth.comp (contMDiff_id.prodMk contMDiff_const)).continuous
    have hFix : IsClosed {z | ψ.action z p=p} := isClosed_eq hO continuous_const
    have hSub : range (fun t : ℝ => actualTorusPeriodization (t • x)) ⊆ {z | ψ.action z p=p} := by
      rintro _ ⟨t,rfl⟩
      exact h t
    have hg' : g∈closure (range (fun t : ℝ => actualTorusPeriodization (t • x))) := hg
    exact closure_minimal hSub hFix hg'
  · intro h t
    exact h (actualTorusPeriodization (t • x)) (subset_closure (mem_range_self t))

variable [FiniteDimensional ℝ E]

/-- The original real moment scalar function, for ANY original real
native direction, is the SAME scalar of an actual native compact
torus restriction. Its true native critical points are EXACTLY the
fixed points of that shorter-rank parametrized actual compact group.
The original domain, moment values, and manifold derivative are
unchanged. No supplied group fixation or dense direction premise. -/
theorem actual_original_real_moment_critical_iff_parameter_torus_fixed :
    letI := standardCircleProductChartedSpace I
    ∀ (ψ : SmoothAction (CircleProductModel I) (I → Circle) E M)
      (w : SymplecticForm E M) (μ : M → CircleProductModel I →L[ℝ] ℝ),
      IsMomentMap ψ w μ → ∀ X : CircleProductModel I,
      ∃ (x : I → ℝ) (n : ℕ) (k : Fin n → I → ℤ) (Y : CircleProductModel (Fin n)),
        actualNativePeriodizationJet x=X ∧
        range (integerTorusHom (fun i j => k j i)) =
          closure (range (fun t : ℝ => actualTorusPeriodization (t • x))) ∧
        integerMatrixCLM (fun i j => k j i) Y=X ∧
        (∀ p : M, integerTransposeCovector (fun i j => k j i) (μ p) Y=μ p X) ∧
        (∀ p : M, mfderiv 𝓘(ℝ,E) 𝓘(ℝ,ℝ) (fun q => μ q X) p=0 ↔
          ∀ a : Fin n → Circle, ψ.action (integerTorusHom (fun i j => k j i) a) p=p) ∧
        (letI := standardCircleProductChartedSpace (Fin n)
         IsMomentMap (restrictedAction ψ
            (integerTorusHom (fun i j => k j i)) (integerTorusHom_smooth (fun i j => k j i))) w
              (fun p => integerTransposeCovector (fun i j => k j i) (μ p))) := by
  letI := standardCircleProductChartedSpace I
  intro ψ w μ hμ X
  obtain ⟨x,n,k,Y,hx,_hInd,hK,hY,hEval⟩ := actual_original_native_direction_closure_and_generator_lift X
  let A : I → Fin n → ℤ := fun i j => k j i
  refine ⟨x,n,k,Y,hx,hK,hY,fun p => hEval (μ p),?_,?_⟩
  · intro p
    have h0 := moment_component_critical_iff ψ w μ hμ X p
    have h1 : ψ.fundamental X p=0 ↔
        ∀ g∈originalRealOneParameterClosure x, ψ.action g p=p := by
      rw [← hx]
      exact actual_native_infinitesimal_zero_iff_real_closure_fixes ψ p x
    have h2 : (∀ g∈originalRealOneParameterClosure x, ψ.action g p=p) ↔
        ∀ a : Fin n → Circle, ψ.action (integerTorusHom A a) p=p := by
      constructor
      · intro h a
        apply h
        change integerTorusHom A a∈closure (range (fun t : ℝ => actualTorusPeriodization (t • x)))
        rw [← hK]
        exact mem_range_self a
      · intro h g hg
        change g∈closure (range (fun t : ℝ => actualTorusPeriodization (t • x))) at hg
        rw [← hK] at hg
        obtain ⟨a,rfl⟩ := hg
        exact h a
    exact h0.trans (h1.trans h2)
  · exact actual_integer_transpose_isMomentMap A ψ w μ hμ

#print axioms actual_native_infinitesimal_zero_iff_real_closure_fixes
#print axioms actual_original_real_moment_critical_iff_parameter_torus_fixed
end CannasHarness.Smooth.Ch27ActualRealClosureCritical
