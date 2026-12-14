import CannasHarness.Chapter28ActualNativeCalibratedAdjacentExtension

set_option autoImplicit false
set_option quotPrecheck false
set_option warningAsError true
set_option maxHeartbeats 13000000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Function Metric
open scoped ContDiff Manifold Topology
namespace CannasHarness.Chapter28ActualNativeFixedGaugeFrontier
open CannasHarness.Smooth
open CannasHarness.Chapter29StandardCircleProductManifold
open CannasHarness.Chapter28ActualNativeSaturatedComparisonAlgebra
open CannasHarness.Chapter28ActualNativeTargetSupportedComposition
open CannasHarness.Chapter28ActualNativeIncumbentAttachment
open CannasHarness.Chapter28ActualReachedPhysicalSeam
open CannasHarness.Chapter28ActualReachedAdjacentCut
open CannasHarness.Chapter28ActualNativeFiniteBallRefinement
open CannasHarness.Chapter28ActualNativeCalibratedAdjacentExtension

variable {N E F M P : Type} [Fintype N]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace M] [ChartedSpace E M]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  [TopologicalSpace P] [ChartedSpace F P] [IsManifold 𝓘(ℝ,F) ∞ P]
local notation "D" => CircleProductModel N
local notation "G" => (N → Circle)
local notation "V" => (D →L[ℝ] ℝ)
local notation "T" => PartialDiffeomorph 𝓘(ℝ,E) 𝓘(ℝ,F) M P ∞
local instance ambientAtlas : ChartedSpace D G := standardCircleProductChartedSpace N
local instance ambientManifold : IsManifold 𝓘(ℝ,D) ∞ G := standardCircleProductIsManifold N

/-- Keep an already constructed true supported gauge unchanged
when attaching a smaller frontier cut. In contrast to building a
new bump from a supplied scalar, the exact same inverse remains
available at later acquired points on its full original plateau. -/
theorem exists_actualNativeFixedGaugeFrontier [CompactSpace P]
    (φ : SmoothAction D G F P) (ζ : SymplecticForm F P) (ν : P → V) (hν : IsMomentMap φ ζ ν)
    {a : G → M → M} {μ : M → V} {Ω : Form E M 2} {L R : Set V}
    (e f : T) (he : ActualNativeSaturatedComparison a φ.action μ ν Ω ζ.form L e)
    (hf : ActualNativeSaturatedComparison a φ.action μ ν Ω ζ.form R f)
    (q : V) (hqP : q ∈ range ν) (hqL : q ∉ L) (hqCl : q ∈ closure (range ν ∩ L)) (hqR : q ∈ R)
    (W : Set V) (hW : IsOpen W) (hqW : q ∈ W)
    (B : ActualNativeTargetSupportedGauge φ.action ν ζ.form)
    (hMove : EqOn (B.gauge ∘ e) f ((e.source ∩ f.source) ∩ μ ⁻¹' W)) :
    ∃ J : ActualNativeCalibratedAdjacentExtension φ ζ ν a μ Ω e f L R (W ∪ B.physicalSupport) q,
      J.gauge = B ∧ closedBall q J.radius ⊆ W := by
  obtain ⟨r,hr,hqB,hS,hB,hK,hBound⟩ := exists_actualReachedAdjacentBall
    (isCompact_range hν.smooth.continuous) hf.window_open hW hqP hqL hqCl hqR hqW
  let U := ball q r
  let f₀ := actualStockComparisonPhysicalRestrict ν hν.smooth.continuous f U isOpen_ball
  have hU : U ⊆ R := fun _ hv ↦ (hB (ball_subset_closedBall hv)).1
  have hf₀ : ActualNativeSaturatedComparison a φ.action μ ν Ω ζ.form U f₀ := by
    have h := actualStockComparisonPhysicalRestrict_checked φ ζ ν hν f hf U isOpen_ball
    simpa only [f₀,inter_eq_right.mpr hU] using h
  have hAlign : EqOn (B.gauge ∘ e) f₀ (e.source ∩ f₀.source) := by
    intro x hx
    have hV := (hf₀.source_iff x).mp hx.2
    exact hMove ⟨⟨hx.1,(hf.source_iff x).mpr (hU hV)⟩,(hB (ball_subset_closedBall hV)).2⟩
  obtain ⟨g,hg,hEq,hFix,hOut,hSrc,hTgt⟩ := exists_actualNativeIncumbentAttachment e f₀ he hf₀ B hAlign
  obtain ⟨y,hy⟩ := hqP
  let x := f.symm y
  have hx : μ x = q := (hf.inverse_moment y ((hf.target_iff y).mpr (hy.symm ▸ hqR))).trans hy
  have hxg : x ∈ g.source := (hg.source_iff x).mpr (Or.inr (hx.symm ▸ hqB.2.1))
  have hyg : y ∈ g.target := (hg.target_iff y).mpr (Or.inr (hy.symm ▸ hqB.2.1))
  have hxe : x ∉ e.source := fun hh ↦ hqL (hx ▸ (he.source_iff x).mp hh)
  have hye : y ∉ e.target := fun hh ↦ hqL (hy ▸ (he.target_iff y).mp hh)
  have hImg := actualSaturatedOverlap_seam_image he hf₀
  have hSreal : (e.source ∩ f₀.source).Nonempty := by
    have ht : (μ '' (e.source ∩ f₀.source)).Nonempty := by rw [hImg]; exact hS
    obtain ⟨_,z,hz,_⟩ := ht
    exact ⟨z,hz⟩
  have hClip : closure (μ '' (e.source ∩ f₀.source)) ⊆ range ν ∩ closedBall q r := by
    rw [hImg]
    exact hBound
  have hFr : q ∈ closure (μ '' (e.source ∩ f₀.source)) := by
    rw [hImg]
    exact actualFrontier_mem_closure_cut hqCl isOpen_ball hqB.2.1
  let J : ActualNativeCalibratedAdjacentExtension φ ζ ν a μ Ω e f L R (W ∪ B.physicalSupport) q :=
    ⟨r,hr,fun _ h ↦ ⟨(hB h).1,Or.inl (hB h).2⟩,f₀,hf₀,fun _ _ ↦ rfl,hSreal,hK,hClip,hFr,B,
    subset_union_right,hAlign,g,hg,hEq,hFix,hOut,
    (ssubset_iff_of_subset hSrc).mpr ⟨x,hxg,hxe⟩,(ssubset_iff_of_subset hTgt).mpr ⟨y,hyg,hye⟩,
    ⟨x,⟨hxg,hxe⟩,y,⟨hyg,hye⟩,hx,hy⟩⟩
  exact ⟨J,rfl,fun _ h ↦ (hB h).2⟩

#print axioms exists_actualNativeFixedGaugeFrontier
end CannasHarness.Chapter28ActualNativeFixedGaugeFrontier
