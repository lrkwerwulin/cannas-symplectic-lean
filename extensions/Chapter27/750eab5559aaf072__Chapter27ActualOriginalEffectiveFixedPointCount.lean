import CannasHarness.Chapter27ActualEffectiveTorusFullRank
import CannasHarness.Chapter27ActualAffineFixedImageSubbasis
import CannasHarness.Chapter27ActualNativeTorusConvexityFull
import CannasHarness.Chapter27ActualNativeRegularSourceImagePatch

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 18200000

noncomputable section
open Set Function Topology
open scoped Manifold ContDiff
namespace CannasHarness.Smooth.Ch27HigherRank
open Ch27ActualIntegerLine
open CannasHarness.Chapter29StandardCircleProductManifold

universe u
variable {E : Type} {M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [CompleteSpace E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
  [CompactSpace M] [T2Space M] [ConnectedSpace M]

/-- Original effective action gives dimension plus one actual fixed
points with pairwise distinct original moment images. The chosen
points lift a genuine affine subbasis of the true original fixed
image, proved from a genuine full-rank original source chart. -/
theorem actual_original_27_2_distinct_fixed_moment_values (I : Type u) [Fintype I] :
    letI := standardCircleProductChartedSpace I
    ∀ (ψ : SmoothAction (CircleProductModel I) (I → Circle) E M)
      (w : SymplecticForm E M) (μ : M → CircleProductModel I →L[ℝ] ℝ),
      IsMomentMap ψ w μ →
      (∀ g : I → Circle, (∀ p : M, ψ.action g p=p) → g=1) →
      ∃ j : Fin (Module.finrank ℝ (CircleProductModel I)+1) ↪
          {p : M | ∀ g : I → Circle, ψ.action g p=p},
        Injective (fun i => μ (j i : M)) := by
  classical
  letI := standardCircleProductChartedSpace I
  intro ψ w μ hμ hEff
  let D := CircleProductModel I
  let K := {p : M | ∀ g : I → Circle, ψ.action g p=p}
  let F := μ '' K
  have hF : F.Finite := actual_original_full_fixed_moment_image_finite ψ w μ hμ
  have hHull : range μ=convexHull ℝ F := actual_original_native_torus_fixed_moment_hull I ψ w μ hμ
  obtain ⟨p,hR⟩ := actual_effective_native_torus_has_full_rank_source ψ w μ hμ hEff
  obtain ⟨U,hU,hpU,hUR⟩ := actual_open_native_image_patch_at_regular_source μ hμ.smooth p hR
    univ isOpen_univ (mem_univ p)
  have hUF : U⊆convexHull ℝ F := by
    rw [← hHull]
    intro y hy
    obtain ⟨q,_hq,hqy⟩ := hUR hy
    exact ⟨q,hqy⟩
  have hD : Module.finrank ℝ D=Fintype.card I := by
    simp [D,CircleProductModel,Module.finrank_pi_fintype]
  have hDual : Module.finrank ℝ (D →L[ℝ] ℝ)=Fintype.card I :=
    (nativeCircleDualCoordinates (I := I)).toLinearEquiv.finrank_eq.trans (by
      simp)
  have hDim : Module.finrank ℝ (D →L[ℝ] ℝ)=Module.finrank ℝ D :=
    hDual.trans hD.symm
  obtain ⟨j⟩ := actual_affine_fixed_image_subbasis_embedding F U hF hU ⟨μ p,hpU⟩ hUF
  have hLift (a : F) : ∃ q : K, μ (q : M)=a.1 := by
    obtain ⟨q,hq,hqa⟩ := a.property
    exact ⟨⟨q,hq⟩,hqa⟩
  choose lift hLiftEq using hLift
  have hinj : Injective lift := by
    intro a b hab
    apply Subtype.ext
    exact (hLiftEq a).symm.trans ((congrArg (fun q : K => μ (q : M)) hab).trans (hLiftEq b))
  let L : F ↪ K := ⟨lift,hinj⟩
  have hLit : ∃ j : Fin (Module.finrank ℝ (D →L[ℝ] ℝ)+1) ↪ K,
      Injective (fun i => μ (j i : M)) := by
    refine ⟨j.trans L,?_⟩
    intro a b h
    apply j.injective
    apply Subtype.ext
    exact (hLiftEq (j a)).symm.trans (h.trans (hLiftEq (j b)))
  rw [hDim] at hLit
  exact hLit

/-- Entire printed Corollary 27.2: an actual embedding of the native
torus dimension plus one into the true fixed points, with no chosen
vertices, strong orbit assumption or postulated cardinal comparison. -/
theorem actual_original_cannas_corollary_27_2 (I : Type u) [Fintype I] :
    letI := standardCircleProductChartedSpace I
    ∀ (ψ : SmoothAction (CircleProductModel I) (I → Circle) E M)
      (w : SymplecticForm E M) (μ : M → CircleProductModel I →L[ℝ] ℝ),
      IsMomentMap ψ w μ →
      (∀ g : I → Circle, (∀ p : M, ψ.action g p=p) → g=1) →
      Nonempty (Fin (Module.finrank ℝ (CircleProductModel I)+1) ↪
        {p : M | ∀ g : I → Circle, ψ.action g p=p}) := by
  letI := standardCircleProductChartedSpace I
  intro ψ w μ hμ hEff
  obtain ⟨j,_⟩ := actual_original_27_2_distinct_fixed_moment_values I ψ w μ hμ hEff
  exact ⟨j⟩

#print axioms actual_original_27_2_distinct_fixed_moment_values
#print axioms actual_original_cannas_corollary_27_2
end CannasHarness.Smooth.Ch27HigherRank
