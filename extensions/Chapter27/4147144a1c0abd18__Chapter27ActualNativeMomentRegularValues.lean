import CannasHarness.Chapter27ActualNativeInfinitesimalStabilizer
import CannasHarness.Chapter27ActualMomentRankInfinitesimalKernel
import CannasHarness.Chapter27ActualCommonProjectionLatticeSafe

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 20000000

noncomputable section
open Set Function Topology
open scoped ContDiff Manifold
namespace CannasHarness.Smooth.Ch27NativeMomentRegularity
open Ch27ActualLatticeCensor Ch27ActualIntegerLine Ch27IntegerSubtorus Ch27GeneralConvexity
open CannasHarness.Chapter29StandardCircleProductManifold
variable {I : Type*} [Fintype I] [DecidableEq I]
variable {E : Type} {M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [CompleteSpace E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M] [T2Space M]

/-- Literal regular values of the ORIGINAL native moment map:
its true manifold differential is surjective at every point of
the original fiber. Empty fibers follow the standard convention. -/
def actualRegularNativeMomentValues (μ : M → CircleProductModel I →L[ℝ] ℝ) :
    Set (CircleProductModel I →L[ℝ] ℝ) :=
  {ξ | ∀ p : M, μ p=ξ →
    Surjective (mfderiv 𝓘(ℝ,E) 𝓘(ℝ,CircleProductModel I →L[ℝ] ℝ) μ p)}

omit [CompleteSpace E] in
/-- Exact missing rank bridge: if the true moment derivative is not
surjective, the ORIGINAL point is critical for some true nonzero
integer circle component. No assumed structure of the stabilizer. -/
theorem actual_singular_moment_point_is_critical_for_integer_height :
    letI := standardCircleProductChartedSpace I
    ∀ (ψ : SmoothAction (CircleProductModel I) (I → Circle) E M)
      (w : SymplecticForm E M) (μ : M → CircleProductModel I →L[ℝ] ℝ),
      IsMomentMap ψ w μ → ∀ p : M,
        ¬Surjective (mfderiv 𝓘(ℝ,E) 𝓘(ℝ,CircleProductModel I →L[ℝ] ℝ) μ p) →
        ∃ k : I → ℤ, k≠0 ∧ mfderiv 𝓘(ℝ,E) 𝓘(ℝ,ℝ) (originalIntegerCircleHeight μ k) p=0 := by
  letI := standardCircleProductChartedSpace I
  intro ψ w μ hμ p hn
  have hNot : ¬ (∀ v : CircleProductModel I, v≠0 → ψ.fundamental v p≠0) :=
    fun hh => hn ((actual_native_moment_surjective_iff_no_infinitesimal_stabilizer ψ w μ hμ p).mpr hh)
  have hSome : ∃ v : CircleProductModel I, v≠0 ∧ ψ.fundamental v p=0 := by
    by_contra! hNone
    exact hNot hNone
  obtain ⟨v,hv,hFix⟩ := hSome
  obtain ⟨k,hk,hCircle⟩ := actual_native_nonzero_infinitesimal_stabilizer_integer_circle ψ p v hv hFix
  refine ⟨k,hk,(original_lattice_critical_iff_actual_integer_circle_fixed k ψ w μ hμ p).mpr ?_⟩
  intro z
  have hParam : integerTorusHom (integerCircleColumn k) z = fun i => (z 0)^(k i) := by
    funext i
    change (∏ a : Fin 1, (z a)^(k i)) = (z 0)^(k i)
    rw [Fin.prod_univ_one]
  rw [hParam]
  exact hCircle (z 0)

omit [CompleteSpace E] in
/-- Every proved lattice-safe ORIGINAL moment value is genuinely
regular. This is now a direct statement about the actual original
manifold derivative, not merely integer-direction avoidance. -/
theorem actual_lattice_safe_values_are_regular :
    letI := standardCircleProductChartedSpace I
    ∀ (ψ : SmoothAction (CircleProductModel I) (I → Circle) E M)
      (w : SymplecticForm E M) (μ : M → CircleProductModel I →L[ℝ] ℝ),
      IsMomentMap ψ w μ →
      latticeSafeMomentValues (E := E) μ ⊆ actualRegularNativeMomentValues (E := E) μ := by
  letI := standardCircleProductChartedSpace I
  intro ψ w μ hμ ξ hξ p hp
  by_contra hn
  obtain ⟨k,hk,hD⟩ := actual_singular_moment_point_is_critical_for_integer_height ψ w μ hμ p hn
  exact (actual_lattice_safe_fiber_excludes_integer_circles ψ w μ hμ ξ hξ p hp k hk).1 hD

/-- Density of genuine regular values in the ORIGINAL native torus
dual, proved by actual countable circle critical-value avoidance rather
than adopting Sard as an additional premise. -/
theorem actual_original_native_regular_moment_values_dense [CompactSpace M] :
    letI := standardCircleProductChartedSpace I
    ∀ (ψ : SmoothAction (CircleProductModel I) (I → Circle) E M)
      (w : SymplecticForm E M) (μ : M → CircleProductModel I →L[ℝ] ℝ),
      IsMomentMap ψ w μ → Dense (actualRegularNativeMomentValues (E := E) μ) := by
  letI := standardCircleProductChartedSpace I
  intro ψ w μ hμ
  exact (actual_native_lattice_safe_values_dense ψ w μ hμ).mono
    (actual_lattice_safe_values_are_regular ψ w μ hμ)

variable [Nonempty I] [CompactSpace M]

/-- True regular lower moment fiber through both original windows.
The genuine open coordinate image patches are still explicit input.
One identical actual integer-restricted action gives the original
lower moment, its selected value is attained and genuinely regular,
and the actual endpoint difference follows the exact integer line. -/
theorem actual_original_open_patches_share_regular_lower_fiber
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
          ξ∈actualRegularNativeMomentValues (E := E) μ' ∧
          ∃ (p q : M) (t : ℝ), p∈U ∧ q∈V ∧ μ' p=ξ ∧ μ' q=ξ ∧
            nativeCircleDualCoordinates (μ q)=nativeCircleDualCoordinates (μ p)+
              t • integerRealDirection k := by
  letI := standardCircleProductChartedSpace I
  intro ψ w μ hμ hAU hBV
  obtain ⟨k,j,hj,ξ,hS,_hD,hP⟩ :=
    actual_common_projected_fiber_is_lattice_safe U V A B hA hB hAn hBn ψ w μ hμ hAU hBV
  letI := standardCircleProductChartedSpace (OffPivot j)
  let C := integerPivotColumn k j
  let ψ' := restrictedAction ψ (integerTorusHom C) (integerTorusHom_smooth C)
  let μ' := fun (p : M) => integerTransposeCovector C (μ p)
  have hμ' : IsMomentMap ψ' w μ' := actual_pivot_restriction_isMomentMap k j ψ w μ hμ
  have hR := (actual_lattice_safe_values_are_regular ψ' w μ' hμ') hS
  exact ⟨k,j,hj,ξ,hR,hP⟩

#print axioms actual_singular_moment_point_is_critical_for_integer_height
#print axioms actual_lattice_safe_values_are_regular
#print axioms actual_original_native_regular_moment_values_dense
#print axioms actual_original_open_patches_share_regular_lower_fiber
end CannasHarness.Smooth.Ch27NativeMomentRegularity
