import CannasHarness.Chapter27ActualRealMomentFiniteCriticalValues

set_option autoImplicit false
set_option warningAsError true

noncomputable section
open Set Function
open scoped Manifold ContDiff
open CannasHarness.Smooth
open CannasHarness.Smooth.Ch27ClosedLiftLattice
open CannasHarness.Smooth.Ch27ActualClosureTorus
open CannasHarness.Smooth.Ch27NativeMomentRegularity
open CannasHarness.Smooth.Ch27ActualRealClosureCritical
open CannasHarness.Chapter29StandardCircleProductManifold
namespace IndependentOriginalArbitraryCriticalGate

theorem actual_one_parameter_zero_jet_all_real_time
    {D E G M : Type*} [NormedAddCommGroup D] [NormedSpace ℝ D]
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [Group G] [TopologicalSpace G] [ChartedSpace D G]
    [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
    (ψ : SmoothAction D G E M) (p : M) (γ : ℝ → G)
    (hγ : ContMDiff 𝓘(ℝ,ℝ) 𝓘(ℝ,D) ∞ γ) (hγ₀ : γ 0=1)
    (hγAdd : ∀ t s : ℝ, γ (t+s)=γ t*γ s)
    (hD₀ : (show ℝ →L[ℝ] E from
      mfderiv 𝓘(ℝ,ℝ) 𝓘(ℝ,E) (fun t => ψ.action (γ t) p) 0) (1 : ℝ)=0) :
    ∀ t : ℝ, ψ.action (γ t) p=p :=
  actual_smooth_one_parameter_orbit_fixed_of_zero_jet ψ p γ hγ hγ₀ hγAdd hD₀

theorem native_real_zero_fundamental_iff_actual_whole_irrational_closure_fixes
    {I E M : Type*} [Fintype I] [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M] [T2Space M] :
    letI := standardCircleProductChartedSpace I
    ∀ (ψ : SmoothAction (CircleProductModel I) (I → Circle) E M)
      (p : M) (x : I → ℝ),
      ψ.fundamental (actualNativePeriodizationJet x) p=0 ↔
        ∀ g∈closure (range (fun t : ℝ => actualTorusPeriodization (t • x))), ψ.action g p=p :=
  actual_native_infinitesimal_zero_iff_real_closure_fixes

section Original
open CannasHarness.Smooth.Ch27IntegerSubtorus
open CannasHarness.Smooth.Ch27GeneralConvexity
variable {I : Type*} [Fintype I] {E : Type} {M : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [CompleteSpace E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M] [T2Space M]

omit [CompleteSpace E] in
theorem original_real_moment_scalar_and_exact_critical_fixed_set_match :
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
          ∀ a : Fin n → Circle, ψ.action (integerTorusHom (fun i j => k j i) a) p=p) := by
  letI := standardCircleProductChartedSpace I
  intro ψ w μ hμ X
  obtain ⟨x,n,k,Y,hx,hRan,hY,hH,hC,_hR⟩ :=
    actual_original_real_moment_critical_iff_parameter_torus_fixed ψ w μ hμ X
  exact ⟨x,n,k,Y,hx,hRan,hY,hH,hC⟩

theorem actual_open_linear_model_of_the_original_real_critical_locus :
    letI := standardCircleProductChartedSpace I
    ∀ (ψ : SmoothAction (CircleProductModel I) (I → Circle) E M)
      (w : SymplecticForm E M) (μ : M → CircleProductModel I →L[ℝ] ℝ),
      IsMomentMap ψ w μ → ∀ (X : CircleProductModel I) (p : M),
        mfderiv 𝓘(ℝ,E) 𝓘(ℝ,ℝ) (fun q => μ q X) p=0 →
        ∃ (F : Submodule ℝ E) (c : OpenPartialHomeomorph M E),
          p∈c.source ∧ c p=0 ∧
          ContMDiffOn 𝓘(ℝ,E) 𝓘(ℝ,E) ∞ c c.source ∧
          ContMDiffOn 𝓘(ℝ,E) 𝓘(ℝ,E) ∞ c.symm c.target ∧
          ∀ q∈c.source, mfderiv 𝓘(ℝ,E) 𝓘(ℝ,ℝ) (fun z => μ z X) q=0 ↔ c q∈F :=
  actual_original_real_critical_locus_has_open_linear_model

theorem exact_original_real_critical_height_with_inherited_locally_constant_topology :
    letI := standardCircleProductChartedSpace I
    ∀ (ψ : SmoothAction (CircleProductModel I) (I → Circle) E M)
      (w : SymplecticForm E M) (μ : M → CircleProductModel I →L[ℝ] ℝ),
      IsMomentMap ψ w μ → ∀ X : CircleProductModel I,
        IsLocallyConstant (fun q : {p : M | mfderiv 𝓘(ℝ,E) 𝓘(ℝ,ℝ) (fun z => μ z X) p=0} =>
          μ (q : M) X) :=
  actual_original_real_moment_critical_height_locallyConstant

theorem actual_finite_original_critical_values_for_every_real_direction [CompactSpace M] :
    letI := standardCircleProductChartedSpace I
    ∀ (ψ : SmoothAction (CircleProductModel I) (I → Circle) E M)
      (w : SymplecticForm E M) (μ : M → CircleProductModel I →L[ℝ] ℝ),
      IsMomentMap ψ w μ → ∀ X : CircleProductModel I,
        ((fun p => μ p X) '' {p : M | mfderiv 𝓘(ℝ,E) 𝓘(ℝ,ℝ) (fun z => μ z X) p=0}).Finite :=
  actual_original_real_moment_critical_values_finite
end Original

#print axioms actual_one_parameter_zero_jet_all_real_time
#print axioms native_real_zero_fundamental_iff_actual_whole_irrational_closure_fixes
#print axioms original_real_moment_scalar_and_exact_critical_fixed_set_match
#print axioms actual_open_linear_model_of_the_original_real_critical_locus
#print axioms exact_original_real_critical_height_with_inherited_locally_constant_topology
#print axioms actual_finite_original_critical_values_for_every_real_direction
end IndependentOriginalArbitraryCriticalGate
