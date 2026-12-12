import CannasHarness.Chapter27ActualOpenPatchesIntegerLine
import CannasHarness.Chapter27ActualIntegerPivotNativeCalibration

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 13000000

noncomputable section
open Set Function Topology
open scoped Manifold ContDiff
namespace CannasHarness.Smooth.Ch27ActualIntegerLine
open CannasHarness.Chapter29StandardCircleProductManifold
open CannasHarness.Smooth.Ch27IntegerSubtorus
variable {I : Type*} [Fintype I] [DecidableEq I]

/-- The exact native covector transpose of the actual integer pivot
matrix is itself surjective and open, via the proved coordinate
conjugacy and the actual continuous right inverse in coordinates. -/
theorem actual_pivot_native_dual_surjective_open (k : I → ℤ) (j : I) (hj : k j≠0) :
    Surjective (integerTransposeCovector (integerPivotColumn k j)) ∧
      IsOpenMap (integerTransposeCovector (integerPivotColumn k j)) := by
  let E := nativeCircleDualCoordinates (I := I)
  let K := nativeCircleDualCoordinates (I := OffPivot j)
  let P := integerPivotProjection k j
  have hEq : integerTransposeCovector (integerPivotColumn k j) = K.symm ∘ P ∘ E := by
    funext ℓ
    apply K.injective
    change K (integerTransposeCovector (integerPivotColumn k j) ℓ) = K (K.symm (P (E ℓ)))
    rw [K.apply_symm_apply]
    exact native_pivot_transpose_coordinate_exact k j ℓ
  rw [hEq]
  have hP := integerPivotProjection_surjective_open k j hj
  exact ⟨K.symm.surjective.comp (hP.1.comp E.surjective),
    K.symm.toHomeomorph.isOpenMap.comp (hP.2.comp E.toHomeomorph.isOpenMap)⟩

/-- Exact original native rational-line bridge. From genuine open
coordinate image patches inside the images of U and V, we construct
one actual integer restriction and a nonempty OPEN set of original
LOWER NATIVE dual values. Each such value is attained in both U and V
under that same exact A-transpose moment map. The original native
endpoint differences are on the identical integer line in coordinates.
Regularity of a projected value is a separate theorem, not assumed. -/
theorem actual_native_covector_open_patch_bridge [Nonempty I] {M : Type*}
    (μ : M → CircleProductModel I →L[ℝ] ℝ) (U V : Set M)
    (A B : Set (I → ℝ)) (hA : IsOpen A) (hB : IsOpen B)
    (hAn : A.Nonempty) (hBn : B.Nonempty)
    (hAU : A ⊆ (fun p => nativeCircleDualCoordinates (μ p)) '' U)
    (hBV : B ⊆ (fun p => nativeCircleDualCoordinates (μ p)) '' V) :
    ∃ (k : I → ℤ) (j : I), k j≠0 ∧
      ∃ W : Set (CircleProductModel (OffPivot j) →L[ℝ] ℝ), IsOpen W ∧ W.Nonempty ∧
        ∀ ξ∈W, ∃ (p q : M) (t : ℝ), p∈U ∧ q∈V ∧
          integerTransposeCovector (integerPivotColumn k j) (μ p)=ξ ∧
          integerTransposeCovector (integerPivotColumn k j) (μ q)=ξ ∧
          nativeCircleDualCoordinates (μ q) = nativeCircleDualCoordinates (μ p)+
            t • integerRealDirection k := by
  obtain ⟨k,j,hj,hOpen,hne,hPts⟩ :=
    actual_open_patches_share_integer_line_projection A B hA hB hAn hBn
  let E := nativeCircleDualCoordinates (I := I)
  let K := nativeCircleDualCoordinates (I := OffPivot j)
  let P := integerPivotProjection k j
  let W := K ⁻¹' (P '' A ∩ P '' B)
  obtain ⟨v,hv⟩ := hne
  have hV : K.symm v∈W := by
    change K (K.symm v)∈P '' A ∩ P '' B
    simpa only [K.apply_symm_apply] using hv
  refine ⟨k,j,hj,W,hOpen.preimage K.continuous,⟨_,hV⟩,?_⟩
  intro ξ hξ
  obtain ⟨a,b,t,ha,hb,haξ,hbξ,hab⟩ := hPts (K ξ) hξ
  obtain ⟨p,hp,hpa⟩ := hAU ha
  obtain ⟨q,hq,hqb⟩ := hBV hb
  change E (μ p) = a at hpa
  change E (μ q) = b at hqb
  refine ⟨p,q,t,hp,hq,K.injective ?_,K.injective ?_,?_⟩
  · calc
      K (integerTransposeCovector (integerPivotColumn k j) (μ p)) = P (E (μ p)) :=
        native_pivot_transpose_coordinate_exact k j (μ p)
      _ = P a := congrArg P hpa
      _ = K ξ := haξ
  · calc
      K (integerTransposeCovector (integerPivotColumn k j) (μ q)) = P (E (μ q)) :=
        native_pivot_transpose_coordinate_exact k j (μ q)
      _ = P b := congrArg P hqb
      _ = K ξ := hbξ
  · calc
      E (μ q) = b := hqb
      _ = a+t • integerRealDirection k := hab
      _ = E (μ p)+t • integerRealDirection k := by rw [hpa]

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]

/-- No invented abstract restricted moment map: the SAME pivot
covectors just constructed are a genuine native moment map for the
actual smooth integer-parametrized restricted torus action. -/
theorem actual_pivot_restriction_isMomentMap (k : I → ℤ) (j : I) :
    letI := standardCircleProductChartedSpace (OffPivot j)
    letI := standardCircleProductChartedSpace I
    ∀ (ψ : SmoothAction (CircleProductModel I) (I → Circle) E M)
      (w : SymplecticForm E M) (μ : M → CircleProductModel I →L[ℝ] ℝ),
      IsMomentMap ψ w μ →
        IsMomentMap (Ch27GeneralConvexity.restrictedAction ψ (integerTorusHom (integerPivotColumn k j))
            (integerTorusHom_smooth (integerPivotColumn k j))) w
          (fun p => integerTransposeCovector (integerPivotColumn k j) (μ p)) :=
  actual_integer_transpose_isMomentMap (integerPivotColumn k j)

#print axioms actual_pivot_native_dual_surjective_open
#print axioms actual_native_covector_open_patch_bridge
#print axioms actual_pivot_restriction_isMomentMap
end CannasHarness.Smooth.Ch27ActualIntegerLine
