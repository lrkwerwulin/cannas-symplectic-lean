import CannasHarness.Chapter27OriginalCircleA1ConnectedMomentFibers
import CannasHarness.Chapter27NativeCriticalFixedCircle
import Mathlib.Analysis.Convex.Hull
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 9600000
noncomputable section
open Set Function Filter Topology
open scoped ContDiff Manifold
namespace CannasHarness.Smooth.Ch27ActualFiniteLevelStack
open Ch27GeneralConvexity Ch27ActualRegularChart
variable {D E G : Type} [NormedAddCommGroup D] [NormedSpace ℝ D]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [CompleteSpace E]
  [CommGroup G] [TopologicalSpace G] [ChartedSpace D G]
  [LieGroup 𝓘(ℝ,D) ∞ G] [IsTopologicalGroup G] [CompactSpace G] [PreconnectedSpace G]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
  [CompactSpace M] [T2Space M] [ConnectedSpace M]

omit [CompleteSpace E] [LieGroup 𝓘(ℝ,D) ∞ G] [IsTopologicalGroup G] [CompactSpace G]
  [PreconnectedSpace G] [CompactSpace M] [T2Space M] in
/-- Original B1: the circle moment image is genuinely convex in its
native dual, not merely after a non-injective scalar projection. -/
theorem actual_original_circle_B1_image_convex
    (ψ : SmoothAction D G E M) (w : SymplecticForm E M)
    (μ : M → D →L[ℝ] ℝ) (hμ : IsMomentMap ψ w μ)
    (hdim : Module.finrank ℝ D = 1) (X : D) (hX : X≠0) :
    Convex ℝ (range μ) := by
  let f : M → ℝ := fun x => μ x X
  have hsm : ContMDiff 𝓘(ℝ,E) 𝓘(ℝ,ℝ) ∞ f := hμ.smooth.clm_apply contMDiff_const
  have hcv : Convex ℝ (range f) :=
    convex_iff_ordConnected.mpr (isConnected_range hsm.continuous).isPreconnected.ordConnected
  have hinj := actual_circle_covectors_eval_injective hdim X hX
  rintro A ⟨x,rfl⟩ B ⟨y,rfl⟩ a b ha hb hab
  obtain ⟨z,hz⟩ := hcv (mem_range_self x) (mem_range_self y) ha hb hab
  refine ⟨z,hinj ?_⟩
  change f z = a*f x+b*f y
  exact hz

omit [IsTopologicalGroup G] [CompactSpace G] [CompactSpace M] [T2Space M] [ConnectedSpace M] in
/-- The actual top and bottom scalar extremizers on the original
manifold are true whole-circle fixed points. An actual regular chart
would produce both higher and lower values arbitrarily nearby. -/
theorem actual_original_circle_extremizers_are_fixed
    (ψ : SmoothAction D G E M) (w : SymplecticForm E M)
    (μ : M → D →L[ℝ] ℝ) (hμ : IsMomentMap ψ w μ)
    (hdim : Module.finrank ℝ D = 1) (X : D) (hX : X≠0)
    (p : M) (hExt : (∀ q : M, μ p X≤μ q X) ∨ (∀ q : M, μ q X≤μ p X)) :
    ∀ g : G, ψ.action g p=p := by
  apply (one_dimensional_critical_iff_fixed ψ w μ hμ hdim X hX p).mp
  by_contra! hn
  let f : M → ℝ := fun q => μ q X
  have hsm : ContMDiff 𝓘(ℝ,E) 𝓘(ℝ,ℝ) ∞ f := hμ.smooth.clm_apply contMDiff_const
  obtain ⟨W,_hW,hWp,_hWU,hBoth,_δ,_hδ,_H⟩ :=
    exists_actual_regular_local_level_topology f hsm p hn univ isOpen_univ (mem_univ _)
  obtain ⟨hL,hR⟩ := hBoth p hWp
  rcases hExt with hMin | hMax
  · obtain ⟨q,_hU,hq⟩ := mem_closure_iff_nhds.mp hL univ univ_mem
    exact (not_lt.mpr (hMin q)) hq
  · obtain ⟨q,_hU,hq⟩ := mem_closure_iff_nhds.mp hR univ univ_mem
    exact (not_lt.mpr (hMax q)) hq

omit [IsTopologicalGroup G] [CompactSpace G] [T2Space M] in
/-- One-dimensional case of the original fixed-point convex hull
claim. The actual extrema give fixed point covectors. Evaluation
injectivity and explicit convex interpolation put every ORIGINAL
moment covector between these fixed point covectors. -/
theorem actual_original_circle_image_eq_fixed_moment_hull
    (ψ : SmoothAction D G E M) (w : SymplecticForm E M)
    (μ : M → D →L[ℝ] ℝ) (hμ : IsMomentMap ψ w μ)
    (hdim : Module.finrank ℝ D = 1) (X : D) (hX : X≠0) :
    range μ = convexHull ℝ (μ '' {p : M | ∀ g : G, ψ.action g p=p}) := by
  let f : M → ℝ := fun p => μ p X
  let F := {p : M | ∀ g : G, ψ.action g p=p}
  let A := convexHull ℝ (μ '' F)
  have hsm : ContMDiff 𝓘(ℝ,E) 𝓘(ℝ,ℝ) ∞ f := hμ.smooth.clm_apply contMDiff_const
  obtain ⟨p,_hp,hpMin⟩ := isCompact_univ.exists_isMinOn univ_nonempty hsm.continuous.continuousOn
  obtain ⟨q,_hq,hqMax⟩ := isCompact_univ.exists_isMaxOn univ_nonempty hsm.continuous.continuousOn
  have hMin (x : M) : f p≤f x := hpMin (mem_univ x)
  have hMax (x : M) : f x≤f q := hqMax (mem_univ x)
  have hpF : p ∈ F := actual_original_circle_extremizers_are_fixed ψ w μ hμ hdim X hX p (Or.inl hMin)
  have hqF : q ∈ F := actual_original_circle_extremizers_are_fixed ψ w μ hμ hdim X hX q (Or.inr hMax)
  have hpA : μ p∈A := subset_convexHull ℝ (μ '' F) ⟨p,hpF,rfl⟩
  have hqA : μ q∈A := subset_convexHull ℝ (μ '' F) ⟨q,hqF,rfl⟩
  have hinj := actual_circle_covectors_eval_injective hdim X hX
  apply Subset.antisymm
  · rintro _ ⟨x,rfl⟩
    by_cases hEq : f p=f q
    · have he : μ x=μ p := hinj (le_antisymm ((hMax x).trans hEq.ge) (hMin x))
      exact he.symm ▸ hpA
    · have hpq : f p<f q := lt_of_le_of_ne (hMax p) hEq
      have hden : 0<f q-f p := sub_pos.mpr hpq
      let t := (f x-f p)/(f q-f p)
      have ht0 : 0≤t := div_nonneg (sub_nonneg.mpr (hMin x)) hden.le
      have ht1 : t≤1 := (div_le_iff₀ hden).mpr (by linarith [hMax x])
      have hPoint : (1-t) • μ p + t • μ q ∈ A :=
        convex_convexHull ℝ (μ '' F) hpA hqA (sub_nonneg.mpr ht1) ht0 (sub_add_cancel _ _)
      have he : μ x=(1-t) • μ p + t • μ q := by
        apply hinj
        change f x = (1-t)*(f p)+t*(f q)
        have ht : t*(f q-f p)=f x-f p := div_mul_cancel₀ _ hden.ne'
        calc
          f x = f p+t*(f q-f p) := by rw [ht]; ring
          _ = (1-t)*f p+t*f q := by ring
      exact he.symm ▸ hPoint
  · have hs : μ '' F ⊆ range μ := by
      rintro t ⟨x,_hx,hxt⟩
      exact ⟨x,hxt⟩
    exact convexHull_min hs (actual_original_circle_B1_image_convex ψ w μ hμ hdim X hX)

#print axioms actual_original_circle_B1_image_convex
#print axioms actual_original_circle_extremizers_are_fixed
#print axioms actual_original_circle_image_eq_fixed_moment_hull
end CannasHarness.Smooth.Ch27ActualFiniteLevelStack
