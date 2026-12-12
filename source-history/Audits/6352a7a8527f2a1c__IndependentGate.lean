import CannasHarness.Chapter27ActualNativeMomentRegularValues

set_option autoImplicit false
set_option warningAsError true

noncomputable section
open Set Function
open scoped Manifold ContDiff
open CannasHarness.Smooth
open CannasHarness.Smooth.Ch27ActualIntegerLine
open CannasHarness.Smooth.Ch27ActualLatticeCensor
open CannasHarness.Smooth.Ch27IntegerSubtorus
open CannasHarness.Smooth.Ch27NativeMomentRegularity
open CannasHarness.Chapter29StandardCircleProductManifold
namespace IndependentOriginalRegularValueGate

theorem actual_native_identity_torus_jet_is_bijective {I : Type*} [Fintype I] :
    Bijective (actualNativePeriodizationJet (I := I)) :=
  actual_native_periodization_jet_bijective

theorem actual_symplectic_moment_derivative_full_iff_native_jet_injective
    {D E G M : Type*} [NormedAddCommGroup D] [NormedSpace ℝ D] [FiniteDimensional ℝ D]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [Group G] [TopologicalSpace G] [ChartedSpace D G]
    [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
    (ψ : SmoothAction D G E M) (w : SymplecticForm E M) (μ : M → D →L[ℝ] ℝ)
    (hμ : IsMomentMap ψ w μ) (p : M) :
    Surjective (mfderiv 𝓘(ℝ,E) 𝓘(ℝ,D →L[ℝ] ℝ) μ p) ↔
      ∀ X : D, X≠0 → ψ.fundamental X p≠0 :=
  actual_native_moment_surjective_iff_no_infinitesimal_stabilizer ψ w μ hμ p

theorem native_nonzero_infinitesimal_stabilizer_full_original_integer_circle
    {I E M : Type*} [Fintype I]
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M] [T2Space M] :
    letI := standardCircleProductChartedSpace I
    ∀ (ψ : SmoothAction (CircleProductModel I) (I → Circle) E M) (p : M)
      (v : CircleProductModel I), v≠0 → ψ.fundamental v p=0 →
        ∃ k : I → ℤ, k≠0 ∧ ∀ z : Circle, ψ.action (fun i => z^(k i)) p=p :=
  actual_native_nonzero_infinitesimal_stabilizer_integer_circle

section Original
variable {I : Type*} [Fintype I] [DecidableEq I]
variable {E : Type} {M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [CompleteSpace E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
  [T2Space M] [CompactSpace M]

omit [CompleteSpace E] [CompactSpace M] in
theorem actual_singular_native_rank_forces_original_integer_circle_critical :
    letI := standardCircleProductChartedSpace I
    ∀ (ψ : SmoothAction (CircleProductModel I) (I → Circle) E M)
      (w : SymplecticForm E M) (μ : M → CircleProductModel I →L[ℝ] ℝ),
      IsMomentMap ψ w μ → ∀ p : M,
        ¬Surjective (mfderiv 𝓘(ℝ,E) 𝓘(ℝ,CircleProductModel I →L[ℝ] ℝ) μ p) →
        ∃ k : I → ℤ, k≠0 ∧ mfderiv 𝓘(ℝ,E) 𝓘(ℝ,ℝ) (originalIntegerCircleHeight μ k) p=0 :=
  actual_singular_moment_point_is_critical_for_integer_height

theorem density_of_true_original_native_regular_values :
    letI := standardCircleProductChartedSpace I
    ∀ (ψ : SmoothAction (CircleProductModel I) (I → Circle) E M)
      (w : SymplecticForm E M) (μ : M → CircleProductModel I →L[ℝ] ℝ),
      IsMomentMap ψ w μ →
      Dense {ξ | ∀ p : M, μ p=ξ →
        Surjective (mfderiv 𝓘(ℝ,E) 𝓘(ℝ,CircleProductModel I →L[ℝ] ℝ) μ p)} :=
  actual_original_native_regular_moment_values_dense

theorem actual_common_projection_native_jets_surjective_on_entire_fiber [Nonempty I]
    (U V : Set M) (A B : Set (I → ℝ)) (hA : IsOpen A) (hB : IsOpen B)
    (hAn : A.Nonempty) (hBn : B.Nonempty) :
    letI := standardCircleProductChartedSpace I
    ∀ (ψ : SmoothAction (CircleProductModel I) (I → Circle) E M)
      (w : SymplecticForm E M) (μ : M → CircleProductModel I →L[ℝ] ℝ),
      IsMomentMap ψ w μ →
      A ⊆ (fun p => nativeCircleDualCoordinates (μ p)) '' U →
      B ⊆ (fun p => nativeCircleDualCoordinates (μ p)) '' V →
      ∃ (k : I → ℤ) (j : I), k j≠0 ∧
        let μ' : M → CircleProductModel (OffPivot j) →L[ℝ] ℝ :=
          fun p => integerTransposeCovector (integerPivotColumn k j) (μ p)
        ∃ ξ : CircleProductModel (OffPivot j) →L[ℝ] ℝ,
          (∀ p, μ' p=ξ → Surjective
            (mfderiv 𝓘(ℝ,E) 𝓘(ℝ,CircleProductModel (OffPivot j) →L[ℝ] ℝ) μ' p)) ∧
          ∃ (p q : M) (t : ℝ), p∈U ∧ q∈V ∧ μ' p=ξ ∧ μ' q=ξ ∧
            nativeCircleDualCoordinates (μ q)=nativeCircleDualCoordinates (μ p)+
              t • integerRealDirection k :=
  actual_original_open_patches_share_regular_lower_fiber U V A B hA hB hAn hBn
end Original

#print axioms actual_native_identity_torus_jet_is_bijective
#print axioms actual_symplectic_moment_derivative_full_iff_native_jet_injective
#print axioms native_nonzero_infinitesimal_stabilizer_full_original_integer_circle
#print axioms actual_singular_native_rank_forces_original_integer_circle_critical
#print axioms density_of_true_original_native_regular_values
#print axioms actual_common_projection_native_jets_surjective_on_entire_fiber
end IndependentOriginalRegularValueGate
