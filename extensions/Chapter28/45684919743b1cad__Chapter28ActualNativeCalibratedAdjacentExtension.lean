import CannasHarness.Chapter28ActualNativeFiniteBallRefinement
import CannasHarness.Chapter28ActualNativeIncumbentAttachment
import CannasHarness.Chapter28ActualOriginalProtectedSeamAdapter

set_option autoImplicit false
set_option quotPrecheck false
set_option warningAsError true
set_option maxHeartbeats 15000000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Function Metric
open scoped ContDiff Manifold Topology
namespace CannasHarness.Chapter28ActualNativeCalibratedAdjacentExtension
open CannasHarness.Smooth
open CannasHarness.Chapter29StandardCircleProductManifold
open CannasHarness.Chapter28ActualNativeSaturatedComparisonAlgebra
open CannasHarness.Chapter28ActualNativePhysicalGaugeDiffeomorph
open CannasHarness.Chapter28ActualNativeSupportedPhysicalGauge
open CannasHarness.Chapter28ActualNativeTargetSupportedComposition
open CannasHarness.Chapter28ActualNativeIncumbentAttachment
open CannasHarness.Chapter28ActualOriginalProtectedSeamAdapter
open CannasHarness.Chapter28ActualReachedPhysicalSeam
open CannasHarness.Chapter28ActualReachedAdjacentCut
open CannasHarness.Chapter28ActualNativeFiniteBallRefinement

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

/-- Results of one whole incumbent-preserving native attachment.
The added value is attained on both real domains, and the seam
closure and cutoff support are tracked by different actual sets. -/
structure ActualNativeCalibratedAdjacentExtension
    (φ : SmoothAction D G F P) (ζ : SymplecticForm F P) (ν : P → V)
    (a : G → M → M) (μ : M → V) (Ω : Form E M 2) (e f : T)
    (L R W : Set V) (q : V) where
  radius : ℝ
  radius_pos : 0 < radius
  carrier_in : closedBall q radius ⊆ R ∩ W
  cut : T
  cut_checked : ActualNativeSaturatedComparison a φ.action μ ν Ω ζ.form (ball q radius) cut
  cut_same : EqOn cut f cut.source
  true_seam : (e.source ∩ cut.source).Nonempty
  compact_carrier : IsCompact (range ν ∩ closedBall q radius)
  seam_closure : closure (μ '' (e.source ∩ cut.source)) ⊆ range ν ∩ closedBall q radius
  frontier_in_seam_closure : q ∈ closure (μ '' (e.source ∩ cut.source))
  gauge : ActualNativeTargetSupportedGauge φ.action ν ζ.form
  support_in : gauge.physicalSupport ⊆ W
  aligns : EqOn (gauge.gauge ∘ e) cut (e.source ∩ cut.source)
  result : T
  checked : ActualNativeSaturatedComparison a φ.action μ ν Ω ζ.form (L ∪ ball q radius) result
  preserves : EqOn result e e.source
  corrected : EqOn result (gauge.gauge.symm ∘ f) cut.source
  outside_support : EqOn result f (cut.source ∩ μ ⁻¹' gauge.physicalSupportᶜ)
  bigger_source : e.source ⊂ result.source
  bigger_target : e.target ⊂ result.target
  new_attainment : ∃ x ∈ result.source \ e.source, ∃ y ∈ result.target \ e.target, μ x = q ∧ ν y = q

/-- A physical potential must already calibrate the actual maps
on a window that reaches across the chosen attained frontier
value. With that genuine input the new radius, the compact whole
seam carrier, the original cutoff gauge, and the strict extension
of both real domains are all constructed. -/
theorem exists_actualNativeCalibratedAdjacentExtension [CompactSpace P]
    (φ : SmoothAction D G F P) (ζ : SymplecticForm F P) (ν : P → V)
    (hφ : φ.IsSymplectic ζ) (hν : IsMomentMap φ ζ ν)
    (hP : Convex ℝ (range ν)) (hi : (interior (range ν)).Nonempty)
    {a : G → M → M} {μ : M → V} {Ω : Form E M 2} {L R : Set V}
    (e f : T) (he : ActualNativeSaturatedComparison a φ.action μ ν Ω ζ.form L e)
    (hf : ActualNativeSaturatedComparison a φ.action μ ν Ω ζ.form R f)
    (q : V) (hqP : q ∈ range ν) (hqL : q ∉ L) (hqCl : q ∈ closure (range ν ∩ L)) (hqR : q ∈ R)
    (W : Set V) (hW : IsOpen W) (hqW : q ∈ W)
    (p : V → ℝ) (C : G) (hp : ContDiffOn ℝ ∞ p (range ν ∩ W))
    (hMove : EqOn (actualNativePhysicalGaugeMap φ ν (range ν ∩ W) p C ∘ e) f
      ((e.source ∩ f.source) ∩ μ ⁻¹' W)) :
    Nonempty (ActualNativeCalibratedAdjacentExtension φ ζ ν a μ Ω e f L R W q) := by
  obtain ⟨H⟩ := exists_actualNativeSupportedPhysicalGauge φ ζ ν hφ hν (range ν) (range ν ∩ W) W
    hP hi ((uniqueDiffOn_convex hP hi).inter hW) hW Subset.rfl p hp C q hqW
    univ isOpen_univ (fun _ _ _ ↦ mem_univ _) (fun y _ ↦ mem_range_self y)
  obtain ⟨r,hr,hqB,hS,hB,hK,hBound⟩ := exists_actualReachedAdjacentBall
    (isCompact_range hν.smooth.continuous) hf.window_open H.plateau_open hqP hqL hqCl hqR H.center_mem
  let U := ball q r
  let f₀ := actualStockComparisonPhysicalRestrict ν hν.smooth.continuous f U isOpen_ball
  have hU₁ : U ⊆ R := fun _ hv ↦ (hB (ball_subset_closedBall hv)).1
  have hU₂ : U ⊆ H.plateau := fun _ hv ↦ (hB (ball_subset_closedBall hv)).2
  have hf₀ : ActualNativeSaturatedComparison a φ.action μ ν Ω ζ.form U f₀ := by
    have h := actualStockComparisonPhysicalRestrict_checked φ ζ ν hν f hf U isOpen_ball
    simpa only [f₀,inter_eq_right.mpr hU₁] using h
  have hSame (x : M) : f₀ x = f x := rfl
  let B := actualNativeTargetSupportOfPhysicalGauge φ ζ ν H
  have hAlign : EqOn (B.gauge ∘ e) f₀ (e.source ∩ f₀.source) := by
    intro x hx
    have hv := hU₂ ((hf₀.source_iff x).mp hx.2)
    have hv' : ν (e x) ∈ H.plateau := (he.physical_moment x hx.1).symm ▸ hv
    have hOld : x ∈ f.source := (hf.source_iff x).mpr (hU₁ ((hf₀.source_iff x).mp hx.2))
    exact (H.agrees_on_plateau _ (mem_univ _) hv').trans
      ((hMove ⟨⟨hx.1,hOld⟩,H.plateau_inside hv⟩).trans (hSame x).symm)
  obtain ⟨g,hg,hEq,hFix,hOut,hSrc,hTgt⟩ := exists_actualNativeIncumbentAttachment e f₀ he hf₀ B hAlign
  obtain ⟨y,hy⟩ := hqP
  have hyR := (hf.target_iff y).mpr (hy.symm ▸ hqR)
  let x := f.symm y
  have hx : μ x = q := (hf.inverse_moment y hyR).trans hy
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
  refine ⟨⟨r,hr,fun _ h ↦ ⟨(hB h).1,H.plateau_inside (hB h).2⟩,f₀,hf₀,fun _ _ ↦ rfl,
    hSreal,hK,hClip,hFr,B,H.support_inside,hAlign,g,hg,hEq,?_,?_,
    (ssubset_iff_of_subset hSrc).mpr ⟨x,hxg,hxe⟩,(ssubset_iff_of_subset hTgt).mpr ⟨y,hyg,hye⟩,
    ⟨x,⟨hxg,hxe⟩,y,⟨hyg,hye⟩,hx,hy⟩⟩⟩
  · exact fun z hz ↦ (hFix hz).trans (congrArg (B.gauge.symm : P → P) (hSame z))
  · exact fun z hz ↦ (hOut hz).trans (hSame z)

#print axioms exists_actualNativeCalibratedAdjacentExtension
end CannasHarness.Chapter28ActualNativeCalibratedAdjacentExtension
