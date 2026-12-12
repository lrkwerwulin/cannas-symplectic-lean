import CannasHarness.Chapter27ActualNativeLatticeCensorDensity
import CannasHarness.Chapter27ActualNativeMomentPatchProjection

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 13000000

noncomputable section
open Set Function Topology
open scoped ContDiff Manifold
namespace CannasHarness.Smooth.Ch27ActualLatticeCensor
open Ch27ActualIntegerLine Ch27IntegerSubtorus Ch27GeneralConvexity
open CannasHarness.Chapter29StandardCircleProductManifold
variable {I : Type*} [Fintype I] [DecidableEq I] [Nonempty I]
variable {E : Type} {M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [CompleteSpace E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
  [CompactSpace M] [T2Space M]

/-- The actual shared projection between two genuine open image patches
can be chosen to avoid EVERY nonzero integral circle degeneracy on the
whole original projected fiber. In particular it is attained, in both
original windows, under a single actual restricted native moment map.
No connectedness or genuine regular-value claim is made here. -/
theorem actual_common_projected_fiber_is_lattice_safe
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
              t • integerRealDirection k := by
  letI := standardCircleProductChartedSpace I
  intro ψ w μ hμ hAU hBV
  obtain ⟨k,j,hj,W,hW,hWN,hP⟩ :=
    actual_native_covector_open_patch_bridge μ U V A B hA hB hAn hBn hAU hBV
  letI := standardCircleProductChartedSpace (OffPivot j)
  let A' := integerPivotColumn k j
  let ψ' := restrictedAction ψ (integerTorusHom A') (integerTorusHom_smooth A')
  let μ' := fun (p : M) => integerTransposeCovector A' (μ p)
  have hμ' : IsMomentMap ψ' w μ' := actual_pivot_restriction_isMomentMap k j ψ w μ hμ
  obtain ⟨ξ,hξW,hξ⟩ := actual_native_open_patch_contains_lattice_safe_value ψ' w μ' hμ'
    W hW hWN
  have hNo (p : M) (hp : μ' p=ξ) (l : OffPivot j → ℤ) (hl : l≠0) :
      mfderiv 𝓘(ℝ,E) 𝓘(ℝ,ℝ) (originalIntegerCircleHeight μ' l) p≠0 :=
    (actual_lattice_safe_fiber_excludes_integer_circles ψ' w μ' hμ' ξ hξ p hp l hl).1
  exact ⟨k,j,hj,ξ,hξ,hNo,hP ξ hξW⟩

#print axioms actual_common_projected_fiber_is_lattice_safe
end CannasHarness.Smooth.Ch27ActualLatticeCensor
