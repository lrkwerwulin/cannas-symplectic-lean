import CannasHarness.Chapter27ActualCommonProjectionLatticeSafe

set_option autoImplicit false
set_option warningAsError true

noncomputable section
open Set Function
open scoped Manifold ContDiff
open CannasHarness.Smooth
open CannasHarness.Smooth.Ch27ActualIntegerLine
open CannasHarness.Smooth.Ch27ActualLatticeCensor
open CannasHarness.Smooth.Ch27IntegerSubtorus
open CannasHarness.Chapter29StandardCircleProductManifold
namespace IndependentActualCensorGate

theorem actual_baire_finite_value_exclusion {I : Type*} [Fintype I]
    (V : (I → ℤ) → Set ℝ) (hV : ∀ k : I → ℤ, k≠0 → (V k).Finite) :
    Dense {x : I → ℝ | ∀ k : I → ℤ, k≠0 → integerCovectorPairing k x∉V k} :=
  all_actual_lattice_censors_have_dense_complement V hV

section Original
variable {I : Type*} [Fintype I] [DecidableEq I]
variable {E : Type} {M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [CompleteSpace E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
  [CompactSpace M] [T2Space M]

theorem actual_original_finite_values_without_supplied_morse_data (k : I → ℤ) :
    letI := standardCircleProductChartedSpace I
    ∀ (ψ : SmoothAction (CircleProductModel I) (I → Circle) E M)
      (w : SymplecticForm E M) (μ : M → CircleProductModel I →L[ℝ] ℝ),
      IsMomentMap ψ w μ → (originalLatticeCriticalValues (E := E) μ k).Finite :=
  actual_integer_circle_critical_values_finite k

omit [CompleteSpace E] [CompactSpace M] [T2Space M] in
theorem actual_original_integer_height_critical_fixed_iff (k : I → ℤ) :
    letI := standardCircleProductChartedSpace I
    ∀ (ψ : SmoothAction (CircleProductModel I) (I → Circle) E M)
      (w : SymplecticForm E M) (μ : M → CircleProductModel I →L[ℝ] ℝ),
      IsMomentMap ψ w μ → ∀ p : M,
        mfderiv 𝓘(ℝ,E) 𝓘(ℝ,ℝ) (originalIntegerCircleHeight μ k) p=0 ↔
          ∀ z : Fin 1 → Circle, ψ.action (integerTorusHom (integerCircleColumn k) z) p=p :=
  original_lattice_critical_iff_actual_integer_circle_fixed k

theorem actual_original_dense_native_dual_censor_complement :
    letI := standardCircleProductChartedSpace I
    ∀ (ψ : SmoothAction (CircleProductModel I) (I → Circle) E M)
      (w : SymplecticForm E M) (μ : M → CircleProductModel I →L[ℝ] ℝ),
      IsMomentMap ψ w μ → Dense (latticeSafeMomentValues (E := E) μ) :=
  actual_native_lattice_safe_values_dense

omit [CompleteSpace E] [CompactSpace M] [T2Space M] in
theorem actual_lattice_safe_entire_fiber_has_no_integer_fixed_circle :
    letI := standardCircleProductChartedSpace I
    ∀ (ψ : SmoothAction (CircleProductModel I) (I → Circle) E M)
      (w : SymplecticForm E M) (μ : M → CircleProductModel I →L[ℝ] ℝ),
      IsMomentMap ψ w μ → ∀ ξ∈latticeSafeMomentValues (E := E) μ,
        ∀ p : M, μ p=ξ → ∀ k : I → ℤ, k≠0 →
          mfderiv 𝓘(ℝ,E) 𝓘(ℝ,ℝ) (originalIntegerCircleHeight μ k) p≠0 ∧
          ∃ z : Fin 1 → Circle, ψ.action (integerTorusHom (integerCircleColumn k) z) p≠p :=
  actual_lattice_safe_fiber_excludes_integer_circles

theorem actual_two_original_open_image_patches_share_safe_fiber [Nonempty I]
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
          ξ∈latticeSafeMomentValues (E := E) μ' ∧
          (∀ p : M, μ' p=ξ → ∀ l : OffPivot j → ℤ, l≠0 →
            mfderiv 𝓘(ℝ,E) 𝓘(ℝ,ℝ) (originalIntegerCircleHeight μ' l) p≠0) ∧
          ∃ (p q : M) (t : ℝ), p∈U ∧ q∈V ∧ μ' p=ξ ∧ μ' q=ξ ∧
            nativeCircleDualCoordinates (μ q)=nativeCircleDualCoordinates (μ p)+
              t • integerRealDirection k :=
  actual_common_projected_fiber_is_lattice_safe U V A B hA hB hAn hBn
end Original

#print axioms actual_baire_finite_value_exclusion
#print axioms actual_original_finite_values_without_supplied_morse_data
#print axioms actual_original_integer_height_critical_fixed_iff
#print axioms actual_original_dense_native_dual_censor_complement
#print axioms actual_lattice_safe_entire_fiber_has_no_integer_fixed_circle
#print axioms actual_two_original_open_image_patches_share_safe_fiber
end IndependentActualCensorGate
