import CannasHarness.Chapter28ActualReachedPhysicalSeam

set_option autoImplicit false
set_option quotPrecheck false
set_option warningAsError true
set_option maxHeartbeats 6000000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set
open scoped ContDiff Manifold Topology
namespace CannasHarness.Chapter28ActualSmallReachedConvexSeam
open CannasHarness.Smooth
open CannasHarness.Chapter28ActualNativeSaturatedComparisonAlgebra
open CannasHarness.Chapter28ActualConvexPhysicalCutTopology
open CannasHarness.Chapter28ActualReachedPhysicalSeam

variable {E F M P G V : Type}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace M] [ChartedSpace E M]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [TopologicalSpace P] [ChartedSpace F P]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
local notation "T" => PartialDiffeomorph 𝓘(ℝ,E) 𝓘(ℝ,F) M P ∞
variable {a : G → M → M} {b : G → P → P} {μ : M → V} {ν : P → V}
  {Ω : Form E M 2} {Λ : Form F P 2} {L R : Set V}

/-- Around any genuinely shared target point choose a smaller open
ball in physical space. The actual moment image of the cut seam is
exactly the convex range cut, is preconnected and has a compact
carrier inside both comparison windows and the specified open W.
The chosen seam is a restriction of the original one. -/
theorem exists_actualSmallerReachedConvexSeam
    {e f : T}
    (he : ActualNativeSaturatedComparison a b μ ν Ω Λ L e)
    (hf : ActualNativeSaturatedComparison a b μ ν Ω Λ R f)
    (hP : Convex ℝ (range ν)) {W : Set V} (hW : IsOpen W)
    {y : P} (hy : y ∈ e.target ∩ f.target) (hyW : ν y ∈ W) :
    ∃ r : ℝ, 0 < r ∧
      (let B := Metric.ball (ν y) r
       let K := Metric.closedBall (ν y) r
       let X := (e.source ∩ f.source) ∩ μ ⁻¹' B
       e.symm y ∈ X ∧ e (e.symm y) = y ∧
       μ '' X = range ν ∩ B ∧ IsPreconnected (μ '' X) ∧
       IsCompact K ∧ closure (μ '' X) ⊆ K ∧ K ⊆ (L ∩ R) ∩ W ∧
       ν ⁻¹' B ⊆ e.target ∩ f.target) := by
  have hWin : ν y ∈ L ∩ R := ⟨(he.target_iff y).mp hy.1,(hf.target_iff y).mp hy.2⟩
  obtain ⟨r,hr,hq,hPc,hCl,hK,hIn⟩ := exists_actualNestedConvexPhysicalCut
    hP ((he.window_open.inter hf.window_open).inter hW) ⟨⟨y,rfl⟩,hWin,hyW⟩
  let B := Metric.ball (ν y) r
  let X := (e.source ∩ f.source) ∩ μ ⁻¹' B
  have hB : B ⊆ L ∩ R := fun _ xB ↦ (hIn (Metric.ball_subset_closedBall xB)).1
  have hh := actualSaturatedOverlap_commonPoint he hf hWin
  have hImage : μ '' X = range ν ∩ B := by
    rw [show X = (e.source ∩ f.source) ∩ μ ⁻¹' B from rfl,
      image_inter_preimage,actualSaturatedOverlap_seam_image he hf]
    exact Subset.antisymm (fun _ h ↦ ⟨h.1.1,h.2⟩) (fun _ h ↦ ⟨⟨h.1,hB h.2⟩,h.2⟩)
  refine ⟨r,hr,⟨hh.1,?_⟩,hh.2.1,hImage,hImage.symm ▸ hPc,hK,hImage.symm ▸ hCl,hIn,
    actualSaturatedOverlap_target_cut he hf (inter_subset_right.trans hB)⟩
  exact hh.2.2.1.symm ▸ hq.2

#print axioms exists_actualSmallerReachedConvexSeam
end CannasHarness.Chapter28ActualSmallReachedConvexSeam
