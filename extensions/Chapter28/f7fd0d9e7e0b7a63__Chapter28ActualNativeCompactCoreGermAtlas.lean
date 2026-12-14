import CannasHarness.Chapter28ActualCompactCorePairFineCover
import CannasHarness.Chapter28ActualNativeLocalGermReadout
import CannasHarness.Chapter28ActualNativeFiniteBallRefinement

set_option autoImplicit false
set_option quotPrecheck false
set_option warningAsError true
set_option maxHeartbeats 16500000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Metric Function
open scoped ContDiff Topology Manifold
namespace CannasHarness.Chapter28ActualNativeCompactCoreGermAtlas
open CannasHarness.Smooth
open CannasHarness.Chapter29StandardCircleProductManifold
open CannasHarness.Chapter28ActualPhysicalRadialCover
open CannasHarness.Chapter28ActualCompactCorePairLebesgue
open CannasHarness.Chapter28ActualCompactCorePairFineCover
open CannasHarness.Chapter28ActualPhysicalCechTripleIntegralDefect
open CannasHarness.Chapter28ActualPhysicalGaugeAnchorLift
open CannasHarness.Chapter28ActualNativeComparisonAtlas
open CannasHarness.Chapter28ActualNativeSaturatedComparisonAlgebra
open CannasHarness.Chapter28ActualNativePhysicalCechReadout
open CannasHarness.Chapter28ActualNativeLocalGermReadout
open CannasHarness.Chapter28ActualNativePhysicalGaugeDiffeomorph
open CannasHarness.Chapter28ActualNativeFiniteBallRefinement

variable {ι N E F M P : Type} [Fintype N]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace M] [ChartedSpace E M]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  [TopologicalSpace P] [ChartedSpace F P] [IsManifold 𝓘(ℝ,F) ∞ P]
local notation "D" => CircleProductModel N
local notation "G" => (N → Circle)
local notation "V" => (D →L[ℝ] ℝ)
local notation "T" => PartialDiffeomorph 𝓘(ℝ,E) 𝓘(ℝ,F) M P ∞
local instance ambientAtlas : ChartedSpace D G := standardCircleProductChartedSpace N
local instance ambientManifold : IsManifold 𝓘(ℝ,D) ∞ G := standardCircleProductIsManifold N

variable (φ : SmoothAction (CircleProductModel N) (N → Circle) F P) (ζ : SymplecticForm F P)
  (ν : P → (CircleProductModel N →L[ℝ] ℝ))
  {a : (N → Circle) → M → M} {μ : M → (CircleProductModel N →L[ℝ] ℝ)} {Ω : Form E M 2}
  (S : ActualNativeComparisonAtlas ι a φ.action μ ν Ω ζ.form)

/-- A finite native atlas obtained by restricting the very same
parent maps. Every true pair has a single actual parent germ
covering its entire ambient intersection, and its stated scalar
is exactly the derivative-normalized scalar of that germ. -/
structure ActualNativeCompactCoreGermRefinement where
  index : Type
  finite_index : Finite index
  atlas : ActualNativeComparisonAtlas index a φ.action μ ν Ω ζ.form
  parent : index → ι
  cover : range ν ⊆ ⋃ i, atlas.windows i
  convex_window : ∀ i, Convex ℝ (atlas.windows i)
  in_parent : ∀ i, atlas.windows i ⊆ S.windows (parent i)
  same_forward : ∀ i x, atlas.arrows i x = S.arrows (parent i) x
  same_transition : ∀ i j y, atlas.transition i j y = S.transition (parent i) (parent j) y
  whole_readout : ActualNativePhysicalCechReadout φ ζ ν atlas
  germ_exact : ∀ i j, (actualPair (range ν) atlas.windows i j).Nonempty →
    ∃ q : V, ∃ H : ActualNativePhysicalPotentialGerm φ ζ ν S (parent i) (parent j) q,
      q ∈ actualPair (range ν) S.windows (parent i) (parent j) ∧
      atlas.windows i ∩ atlas.windows j ⊆ H.window ∧
      whole_readout.scalar i j = actualPhysicalGaugeAbsorbedScalar H.scalar q H.constant

theorem exists_actualNativeCompactCoreGermRefinement [CompactSpace P]
    (hν : IsMomentMap φ ζ ν) (hP : Convex ℝ (range ν)) (hi : (interior (range ν)).Nonempty)
    (hCover : range ν ⊆ ⋃ i, S.windows i)
    (hGerm : ActualNativePhysicalCechGerms φ ζ ν S) :
    Nonempty (ActualNativeCompactCoreGermRefinement φ ζ ν S) := by
  classical
  have hK := isCompact_range hν.smooth.continuous
  obtain ⟨B⟩ := exists_actualPhysicalLebesgueBallCover (range ν) S.windows hK
    (fun i ↦ (S.checked i).window_open) hCover
  obtain ⟨parent,hParent⟩ := exists_actualPhysicalCompactCoreParents B
  have hx (i j : ↥B.centers) (q : ↥(actualPhysicalCompactPairCore B i j)) :
      q.val ∈ actualPair (range ν) S.windows (parent i) (parent j) := by
    have hqi := actualPhysicalCompactCore_subset_parent B parent hParent i q.property.1
    have hqj := actualPhysicalCompactCore_subset_parent B parent hParent j q.property.2
    exact ⟨hqi.1,hqi.2,hqj.2⟩
  let H (i j : ↥B.centers) (q : ↥(actualPhysicalCompactPairCore B i j)) :
      ActualNativePhysicalPotentialGerm φ ζ ν S (parent i) (parent j) q.val :=
    Classical.choice (hGerm (parent i) (parent j) q.val (hx i j q))
  let W (i j : ↥B.centers) (q : ↥(actualPhysicalCompactPairCore B i j)) := (H i j q).window
  obtain ⟨A⟩ := exists_actualPhysicalCompactCoreFineCover B hK parent hParent W
    (fun i j q ↦ (H i j q).window_open) (fun i j q ↦ (H i j q).anchor)
  let o : ↥A.centers → ι := fun i ↦ parent (A.owner i)
  let e (i : ↥A.centers) : T := actualStockComparisonPhysicalRestrict ν hν.smooth.continuous
    (S.arrows (o i)) (A.window i) isOpen_ball
  have hE (i : ↥A.centers) :
      ActualNativeSaturatedComparison a φ.action μ ν Ω ζ.form (A.window i) (e i) := by
    have hh := actualStockComparisonPhysicalRestrict_checked φ ζ ν hν _ (S.checked (o i))
      (A.window i) isOpen_ball
    have heq : S.windows (o i) ∩ A.window i = A.window i := inter_eq_right.mpr (A.original i)
    simpa only [heq,e] using hh
  let T' : ActualNativeComparisonAtlas ↥A.centers a φ.action μ ν Ω ζ.form :=
    ⟨A.window,e,hE⟩
  have ex (i j : ↥A.centers) : ∃ f : V → ℝ,
      ContDiffOn ℝ ∞ f (actualPair (range ν) T'.windows i j) ∧
      EqOn (actualNativePhysicalGaugeMap φ ν (actualPair (range ν) T'.windows i j) f 1)
        (T'.transition i j) (ν ⁻¹' (T'.windows i ∩ T'.windows j)) ∧
      ((actualPair (range ν) T'.windows i j).Nonempty →
        ∃ q : V, ∃ K : ActualNativePhysicalPotentialGerm φ ζ ν S (o i) (o j) q,
          q ∈ actualPair (range ν) S.windows (o i) (o j) ∧
          T'.windows i ∩ T'.windows j ⊆ K.window ∧
          f = actualPhysicalGaugeAbsorbedScalar K.scalar q K.constant) := by
    by_cases hne : (actualPair (range ν) T'.windows i j).Nonempty
    · obtain ⟨q,hq⟩ := A.pair_one_germ i j hne
      let K := H (A.owner i) (A.owner j) q
      let O := A.window i ∩ A.window j
      have hg := K.readoutOn φ ζ ν S hP hi
        ((isOpen_ball : IsOpen (A.window i)).inter isOpen_ball) (show O ⊆ K.window from hq)
      refine ⟨actualPhysicalGaugeAbsorbedScalar K.scalar q.val K.constant,hg.1,?_,?_⟩
      · intro y hy
        change actualNativePhysicalGaugeMap φ ν (range ν ∩ O)
          (actualPhysicalGaugeAbsorbedScalar K.scalar q.val K.constant) 1 y =
          S.transition (o i) (o j) y
        exact hg.2 hy
      · intro _
        exact ⟨q.val,K,hx _ _ q,hq,rfl⟩
    · refine ⟨fun _ ↦ 0,contDiffOn_const,?_,fun h ↦ (hne h).elim⟩
      exact fun y hy ↦ (hne ⟨ν y,mem_range_self y,hy⟩).elim
  choose f hf hp hG using ex
  let Q : ActualNativePhysicalCechReadout φ ζ ν T' := ⟨f,hf,hp⟩
  exact ⟨⟨↥A.centers,inferInstance,T',o,A.covers,
    fun i ↦ convex_ball (i.val.val : V) A.radius,A.original,fun _ _ ↦ rfl,
    fun _ _ _ ↦ rfl,Q,hG⟩⟩

#print axioms exists_actualNativeCompactCoreGermRefinement
end CannasHarness.Chapter28ActualNativeCompactCoreGermAtlas
