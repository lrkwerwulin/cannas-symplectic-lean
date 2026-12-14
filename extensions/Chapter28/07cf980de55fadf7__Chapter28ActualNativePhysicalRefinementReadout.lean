import CannasHarness.Chapter28ActualPhysicalRadialCechNormalization
import CannasHarness.Chapter28ActualNativePhysicalCechReadout
import CannasHarness.Chapter28ActualNativeFiniteBallRefinement

set_option autoImplicit false
set_option quotPrecheck false
set_option warningAsError true
set_option maxHeartbeats 12500000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Metric Function
open scoped ContDiff Topology Manifold
namespace CannasHarness.Chapter28ActualNativePhysicalRefinementReadout
open CannasHarness.Smooth
open CannasHarness.Chapter29StandardCircleProductManifold
open CannasHarness.Chapter28ActualPhysicalRadialCover
open CannasHarness.Chapter28ActualPhysicalCechTripleIntegralDefect
open CannasHarness.Chapter28ActualPhysicalRadialCechNormalization
open CannasHarness.Chapter28ActualNativeComparisonAtlas
open CannasHarness.Chapter28ActualRepeatedSaturatedComparison
open CannasHarness.Chapter28ActualNativeSaturatedComparisonAlgebra
open CannasHarness.Chapter28ActualNativePhysicalCechReadout
open CannasHarness.Chapter28ActualNativeFiniteBallRefinement
open CannasHarness.Chapter28ActualNativePhysicalGaugeDiffeomorph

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
  (ν : P → (CircleProductModel N →L[ℝ] ℝ)) (hν : IsMomentMap φ ζ ν)
  {a : (N → Circle) → M → M} {μ : M → (CircleProductModel N →L[ℝ] ℝ)} {Ω : Form E M 2}
  (S : ActualNativeComparisonAtlas ι a φ.action μ ν Ω ζ.form)
  {B : ActualPhysicalLebesgueBallCover (range ν) S.windows} {b : CircleProductModel N →L[ℝ] ℝ}
  (L : ActualPhysicalRadialLabels B b)

/-- The time-zero labels restrict the two sides of the actual
original comparisons. No new local comparison is supplied. -/
def actualNativeRefinedPhysicalAtlas :
    ActualNativeComparisonAtlas ↥B.centers a φ.action μ ν Ω ζ.form where
  windows := B.window
  arrows i := actualStockComparisonPhysicalRestrict ν hν.smooth.continuous (S.arrows (L.label 0 i))
    (B.window i) isOpen_ball
  checked i := by
    have h := actualStockComparisonPhysicalRestrict_checked φ ζ ν hν _ (S.checked (L.label 0 i))
      (B.window i) isOpen_ball
    simpa only [inter_eq_right.mpr (L.window_into_initial_parent i)] using h

theorem actualNativeRefinedPhysicalAtlas_arrow (i : ↥B.centers) (x : M) :
    (actualNativeRefinedPhysicalAtlas φ ζ ν hν S L).arrows i x = S.arrows (L.label 0 i) x := rfl

theorem actualNativeRefinedPhysicalAtlas_transition (i j : ↥B.centers) (y : P) :
    (actualNativeRefinedPhysicalAtlas φ ζ ν hν S L).transition i j y =
      S.transition (L.label 0 i) (L.label 0 j) y := rfl

/-- The identical parent potential reads each actual refined
transition, including the boundary, where the literal within
differential is shown unchanged. -/
def actualNativeRefinedPhysicalReadout (hP : Convex ℝ (range ν)) (hi : (interior (range ν)).Nonempty)
    (F₀ : ActualNativePhysicalCechReadout φ ζ ν S) :
    ActualNativePhysicalCechReadout φ ζ ν (actualNativeRefinedPhysicalAtlas φ ζ ν hν S L) where
  scalar i j := F₀.scalar (L.label 0 i) (L.label 0 j)
  smooth i j := (F₀.smooth (L.label 0 i) (L.label 0 j)).mono (actualRadialPair_subset_initial_parent L i j)
  reads i j := by
    intro y hy
    change ν y ∈ B.window i ∩ B.window j at hy
    have hSmall : ν y ∈ actualPair (range ν) B.window i j := ⟨mem_range_self y,hy⟩
    have hOld := actualRadialPair_subset_initial_parent L i j hSmall
    have hτ := actualPhysicalPotentialPhase_withinRestrict_eq (actualRadialPair_subset_initial_parent L i j)
      ((uniqueDiffOn_convex hP hi).inter ((isOpen_ball : IsOpen (B.window i)).inter isOpen_ball))
      _ (F₀.smooth (L.label 0 i) (L.label 0 j)) (1:G) hSmall
    have hMap := congrArg (fun g : G ↦ φ.action g y) hτ
    exact hMap.trans ((F₀.reads (L.label 0 i) (L.label 0 j) hOld.2).trans
      (actualNativeRefinedPhysicalAtlas_transition φ ζ ν hν S L i j y).symm)

#print axioms actualNativeRefinedPhysicalAtlas_arrow
#print axioms actualNativeRefinedPhysicalAtlas_transition
#print axioms actualNativeRefinedPhysicalReadout
end CannasHarness.Chapter28ActualNativePhysicalRefinementReadout
