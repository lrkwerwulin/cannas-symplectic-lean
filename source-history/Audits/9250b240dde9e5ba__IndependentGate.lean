import CannasHarness.Chapter27ActualNativeMomentPatchProjection

set_option autoImplicit false
set_option warningAsError true

noncomputable section
open Set Function
open scoped Manifold ContDiff
open CannasHarness.Smooth
open CannasHarness.Smooth.Ch27ActualIntegerLine
open CannasHarness.Smooth.Ch27IntegerSubtorus
open CannasHarness.Chapter29StandardCircleProductManifold

namespace IndependentActualIntegerLineGate

theorem actual_native_right_inverse_no_witness {I : Type*} [DecidableEq I]
    (k : I → ℤ) (j : I) (hj : k j ≠ 0) :
    (∀ u, integerPivotProjection k j (integerPivotSection k j u) = u) ∧
      IsOpenMap (integerPivotProjection k j) :=
  ⟨integerPivotProjection_section k j hj,(integerPivotProjection_surjective_open k j hj).2⟩

theorem exact_nonprimitive_affine_line_fibers {I : Type*} [DecidableEq I]
    (k : I → ℤ) (j : I) (hj : k j≠0) (x y : I → ℝ) :
    integerPivotProjection k j y = integerPivotProjection k j x ↔
      ∃ t : ℝ, y=x+t • integerRealDirection k :=
  integerPivotProjection_eq_iff k j hj x y

theorem direct_scaled_integer_density {I : Type*} [Fintype I]
    (d : I → ℝ) (r : ℝ) (hr : 0<r) :
    ∃ (k : I → ℤ) (s : ℝ), 0<s ∧ ‖s • integerRealDirection k-d‖<r :=
  actual_scaled_integer_vector_approx d r hr

theorem actual_open_intersection_of_transverse_projections {I : Type*}
    [Fintype I] [DecidableEq I] [Nonempty I] (U V : Set (I → ℝ))
    (hU : IsOpen U) (hV : IsOpen V) (hun : U.Nonempty) (hvn : V.Nonempty) :
    ∃ (k : I → ℤ) (j : I), k j≠0 ∧
      IsOpen (integerPivotProjection k j '' U ∩ integerPivotProjection k j '' V) ∧
      (integerPivotProjection k j '' U ∩ integerPivotProjection k j '' V).Nonempty := by
  obtain ⟨k,j,hj,hO,hn,_⟩ :=
    actual_open_patches_share_integer_line_projection U V hU hV hun hvn
  exact ⟨k,j,hj,hO,hn⟩

theorem faithful_native_lie_differential_not_group_injectivity {I : Type*}
    [Fintype I] [DecidableEq I] (k : I → ℤ) (j : I) (hj : k j≠0) :
    Injective (integerMatrixCLM (integerPivotColumn k j)) :=
  native_pivot_integer_matrix_injective k j hj

theorem literal_native_dual_transpose_formula {I : Type*} [Fintype I] [DecidableEq I]
    (k : I → ℤ) (j : I) (μ : CircleProductModel I →L[ℝ] ℝ) :
    nativeCircleDualCoordinates (integerTransposeCovector (integerPivotColumn k j) μ) =
      integerPivotProjection k j (nativeCircleDualCoordinates μ) :=
  native_pivot_transpose_coordinate_exact k j μ

theorem actual_native_shared_patch_directly_in_original_map {I M : Type*}
    [Fintype I] [DecidableEq I] [Nonempty I]
    (μ : M → CircleProductModel I →L[ℝ] ℝ) (U V : Set M)
    (A B : Set (I → ℝ)) (hA : IsOpen A) (hB : IsOpen B)
    (ha : A.Nonempty) (hb : B.Nonempty)
    (hAU : A ⊆ (fun x => nativeCircleDualCoordinates (μ x)) '' U)
    (hBV : B ⊆ (fun x => nativeCircleDualCoordinates (μ x)) '' V) :
    ∃ (k : I → ℤ) (j : I), k j≠0 ∧
      ∃ W : Set (CircleProductModel (OffPivot j) →L[ℝ] ℝ), IsOpen W ∧ W.Nonempty ∧
        ∀ ξ∈W, ∃ (p q : M) (t : ℝ), p∈U ∧ q∈V ∧
          integerTransposeCovector (integerPivotColumn k j) (μ p)=ξ ∧
          integerTransposeCovector (integerPivotColumn k j) (μ q)=ξ ∧
          nativeCircleDualCoordinates (μ q)=nativeCircleDualCoordinates (μ p)+
            t • integerRealDirection k :=
  actual_native_covector_open_patch_bridge μ U V A B hA hB ha hb hAU hBV

theorem original_restricted_moment_not_a_coordinate_surrogate {I E M : Type*}
    [Fintype I] [DecidableEq I] [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
    (k : I → ℤ) (j : I) :
    letI := standardCircleProductChartedSpace (OffPivot j)
    letI := standardCircleProductChartedSpace I
    ∀ (ψ : SmoothAction (CircleProductModel I) (I → Circle) E M)
      (w : SymplecticForm E M) (μ : M → CircleProductModel I →L[ℝ] ℝ),
      IsMomentMap ψ w μ →
        IsMomentMap (Ch27GeneralConvexity.restrictedAction ψ (integerTorusHom (integerPivotColumn k j))
            (integerTorusHom_smooth (integerPivotColumn k j))) w
          (fun p => integerTransposeCovector (integerPivotColumn k j) (μ p)) :=
  actual_pivot_restriction_isMomentMap k j

#print axioms actual_native_right_inverse_no_witness
#print axioms exact_nonprimitive_affine_line_fibers
#print axioms direct_scaled_integer_density
#print axioms actual_open_intersection_of_transverse_projections
#print axioms faithful_native_lie_differential_not_group_injectivity
#print axioms literal_native_dual_transpose_formula
#print axioms actual_native_shared_patch_directly_in_original_map
#print axioms original_restricted_moment_not_a_coordinate_surrogate
end IndependentActualIntegerLineGate
