import CannasHarness.Chapter28ActualOriginalSupportedTwoWindowGlue
import CannasHarness.Chapter28ActualReachedPhysicalSeam
import CannasHarness.Chapter28ActualReachedAdjacentCut

set_option autoImplicit false
set_option quotPrecheck false
set_option warningAsError true
set_option maxHeartbeats 12500000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Function Metric
open scoped ContDiff Manifold Topology
namespace CannasHarness.Chapter28ActualNativeFiniteBallRefinement
open CannasHarness.Smooth
open CannasHarness.Chapter29StandardCircleProductManifold
open CannasHarness.Chapter28ActualNativeOriginalAffineSignedChart
open CannasHarness.Chapter28ActualNativeSaturatedComparisonAlgebra
open CannasHarness.Chapter28ActualNativeComparisonAtlas
open CannasHarness.Chapter28ActualOriginalSupportedTwoWindowGlue
open CannasHarness.Chapter28ActualReachedPhysicalSeam
open CannasHarness.Chapter28ActualClosedLebesgueRefinement
open CannasHarness.Chapter28ActualReachedAdjacentCut

variable {N E F M P : Type} [Fintype N]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace M] [ChartedSpace E M]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [TopologicalSpace P] [ChartedSpace F P]
local notation "D" => CircleProductModel N
local notation "G" => (N → Circle)
local notation "V" => (D →L[ℝ] ℝ)
local notation "T" => PartialDiffeomorph 𝓘(ℝ,E) 𝓘(ℝ,F) M P ∞
local notation "I₁" => PartialDiffeomorph 𝓘(ℝ,F) 𝓘(ℝ,F) P P ∞
local instance ambientAtlas : ChartedSpace D G := standardCircleProductChartedSpace N
local instance ambientManifold : IsManifold 𝓘(ℝ,D) ∞ G := standardCircleProductIsManifold N

/-- Genuine restriction of the same forward and inverse native
maps via the stock moment-window identity. -/
def actualStockComparisonPhysicalRestrict (ν : P → V) (hν : Continuous ν)
    (e : T) (U : Set V) (hU : IsOpen U) : T :=
  e.trans (show I₁ from actualNativeMomentWindowIdentity ν U (hU.preimage hν))

omit [Fintype N] in
theorem actualStockComparisonPhysicalRestrict_apply (ν : P → V) (hν : Continuous ν)
    (e : T) (U : Set V) (hU : IsOpen U) (x : M) :
    actualStockComparisonPhysicalRestrict ν hν e U hU x = e x := rfl

variable [FiniteDimensional ℝ F] [IsManifold 𝓘(ℝ,F) ∞ P]

theorem actualStockComparisonPhysicalRestrict_checked
    (φ : SmoothAction D G F P) (ζ : SymplecticForm F P) (ν : P → V)
    (hν : IsMomentMap φ ζ ν) {a : G → M → M} {μ : M → V} {Ω : Form E M 2}
    {L : Set V} (e : T) (he : ActualNativeSaturatedComparison a φ.action μ ν Ω ζ.form L e)
    (U : Set V) (hU : IsOpen U) :
    ActualNativeSaturatedComparison a φ.action μ ν Ω ζ.form (L ∩ U)
      (actualStockComparisonPhysicalRestrict ν hν.smooth.continuous e U hU) :=
  he.actualTrans (actualNativeMomentWindowIdentity_checked φ ζ ν hν.smooth.continuous
    (actualOriginalMoment_invariant_of_abelian φ ζ ν hν) U hU)

/-- Actual refinement of both maps of an original local comparison
atlas. Its attained pair seam closures land in the original parents;
actual source-overlap chains are separate from gauge gluing. -/
structure ActualNativeFiniteBallRefinement {ι : Type}
    (φ : SmoothAction D G F P) (ζ : SymplecticForm F P) (ν : P → V)
    {a : G → M → M} {μ : M → V} {Ω : Form E M 2}
    (A : ActualNativeComparisonAtlas ι a φ.action μ ν Ω ζ.form) where
  radius : ℝ
  centers : Finset (range ν)
  owner : ↥centers → ι
  pos : 0 < radius
  larger : ∀ i : ↥centers, closedBall (i.val.val : V) (3 * radius) ⊆ A.windows (owner i)
  atlas : ActualNativeComparisonAtlas ↥centers a φ.action μ ν Ω ζ.form
  windows : ∀ i : ↥centers, atlas.windows i = ball (i.val.val : V) radius
  same_forward : ∀ i : ↥centers, EqOn (atlas.arrows i) (A.arrows (owner i)) (atlas.arrows i).source
  target_covers : ∀ y : P, ∃ i : ↥centers, y ∈ (atlas.arrows i).target
  pair_seam : ∀ i j : ↥centers,
    closure (μ '' ((atlas.arrows i).source ∩ (atlas.arrows j).source)) ⊆ A.windows (owner i) ∩ A.windows (owner j)
  directed_chain : ∀ i j : ↥centers,
    Relation.ReflTransGen (fun i j ↦ ((atlas.arrows i).source ∩ (atlas.arrows j).source).Nonempty) i j

/-- Only original coverage of the actual target range is needed.
Both original actions and forms are kept, and each chosen chain
edge is a true common source point. No transition gauge is
constructed merely by compactness and convexity. -/
theorem exists_actualNativeFiniteBallRefinement {ι : Type} [CompactSpace P]
    (φ : SmoothAction D G F P) (ζ : SymplecticForm F P) (ν : P → V)
    (hν : IsMomentMap φ ζ ν) (hP : Convex ℝ (range ν))
    {a : G → M → M} {μ : M → V} {Ω : Form E M 2}
    (A : ActualNativeComparisonAtlas ι a φ.action μ ν Ω ζ.form)
    (hc : range ν ⊆ ⋃ i, A.windows i) :
    Nonempty (ActualNativeFiniteBallRefinement φ ζ ν A) := by
  obtain ⟨r,c,own,hr,hCover,hBig⟩ := exists_actualFiniteClosedLebesgueRefinement
    (isCompact_range hν.smooth.continuous) A.windows (fun i ↦ (A.checked i).window_open) hc
  let U : ↥c → Set V := fun i ↦ ball (i.val.val : V) r
  let f : ↥c → T := fun i ↦ actualStockComparisonPhysicalRestrict ν hν.smooth.continuous
    (A.arrows (own i)) (U i) isOpen_ball
  have hSub (i : ↥c) : U i ⊆ A.windows (own i) := by
    intro y hy
    apply hBig i
    exact closedBall_subset_closedBall (by linarith only [hr]) (ball_subset_closedBall hy)
  have hf (i : ↥c) : ActualNativeSaturatedComparison a φ.action μ ν Ω ζ.form (U i) (f i) := by
    have h := actualStockComparisonPhysicalRestrict_checked φ ζ ν hν _ (A.checked (own i)) (U i) isOpen_ball
    simpa only [inter_eq_right.mpr (hSub i),f] using h
  let B : ActualNativeComparisonAtlas ↥c a φ.action μ ν Ω ζ.form := ⟨U,f,hf⟩
  refine ⟨⟨r,c,own,hr,hBig,B,fun _ ↦ rfl,fun _ _ _ ↦ rfl,?_,?_,?_⟩⟩
  · intro y
    obtain ⟨i,hi⟩ := mem_iUnion.mp (hCover (mem_range_self y))
    exact ⟨i,(hf i).target_iff y |>.mpr hi⟩
  · intro i j
    change closure (μ '' ((f i).source ∩ (f j).source)) ⊆ _
    rw [actualSaturatedOverlap_seam_image (hf i) (hf j)]
    exact actualClosedRefinement_pair_seam_closure hr (hBig i) (hBig j)
  · intro i j
    have h := actualReachedOpenCover_has_overlapChain U hP.isPreconnected (fun _ ↦ isOpen_ball) hCover
      (fun k ↦ ⟨k.val.val,k.val.property,mem_ball_self hr⟩) i j
    exact Relation.ReflTransGen.mono (fun x y hh ↦ by
      have hXY : (μ '' ((f x).source ∩ (f y).source)).Nonempty := by
        rw [actualSaturatedOverlap_seam_image (hf x) (hf y)]
        exact hh
      obtain ⟨_,p,hp,_⟩ := hXY
      exact ⟨p,hp⟩) h

#print axioms actualStockComparisonPhysicalRestrict_apply
#print axioms actualStockComparisonPhysicalRestrict_checked
#print axioms exists_actualNativeFiniteBallRefinement
end CannasHarness.Chapter28ActualNativeFiniteBallRefinement
