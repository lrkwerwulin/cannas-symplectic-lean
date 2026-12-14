import CannasHarness.Chapter28ActualNativeCalibratedAdjacentExtension

set_option autoImplicit false
set_option quotPrecheck false
set_option warningAsError true
set_option maxHeartbeats 13500000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Function Metric
open scoped ContDiff Manifold Topology
namespace CannasHarness.Chapter28ActualNativeAdjacentCalibrationTransfer
open CannasHarness.Smooth
open CannasHarness.Chapter29StandardCircleProductManifold
open CannasHarness.Chapter28ActualNativeSaturatedComparisonAlgebra
open CannasHarness.Chapter28ActualNativePhysicalGaugeDiffeomorph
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

/-- After an actual first attachment the next calibration on
the old portion is unchanged. Its genuinely new condition is
the triangle with the corrected incoming arrow, restricted to the
newly acquired part of the real second seam. -/
theorem actualNativeAdjacent_nextCalibration_iff
    {φ : SmoothAction D G F P} {ζ : SymplecticForm F P} {ν : P → V}
    {a : G → M → M} {μ : M → V} {Ω : Form E M 2} {L R W : Set V} {q : V}
    (e f u : T) (he : ActualNativeSaturatedComparison a φ.action μ ν Ω ζ.form L e)
    (J : ActualNativeCalibratedAdjacentExtension φ ζ ν a μ Ω e f L R W q)
    (W' : Set V) (p : V → ℝ) (C : G)
    (hOld : EqOn (actualNativePhysicalGaugeMap φ ν (range ν ∩ W') p C ∘ e) u
      ((e.source ∩ u.source) ∩ μ ⁻¹' W')) :
    EqOn (actualNativePhysicalGaugeMap φ ν (range ν ∩ W') p C ∘ J.result) u
      ((J.result.source ∩ u.source) ∩ μ ⁻¹' W') ↔
    EqOn (actualNativePhysicalGaugeMap φ ν (range ν ∩ W') p C ∘ (J.gauge.gauge.symm ∘ f)) u
      (((J.cut.source \ e.source) ∩ u.source) ∩ μ ⁻¹' W') := by
  let B := actualNativePhysicalGaugeMap φ ν (range ν ∩ W') p C
  constructor
  · intro h x hx
    have hxJ := (J.checked.source_iff x).mpr (Or.inr ((J.cut_checked.source_iff x).mp hx.1.1.1))
    exact (congrArg B (J.corrected hx.1.1.1).symm).trans (h ⟨⟨hxJ,hx.1.2⟩,hx.2⟩)
  · intro h x hx
    by_cases hxE : x ∈ e.source
    · exact (congrArg B (J.preserves hxE)).trans (hOld ⟨⟨hxE,hx.1.2⟩,hx.2⟩)
    · have hxC : x ∈ J.cut.source := by
        apply (J.cut_checked.source_iff x).mpr
        rcases (J.checked.source_iff x).mp hx.1.1 with hxL | hxB
        · exact False.elim (hxE ((he.source_iff x).mpr hxL))
        · exact hxB
      exact (congrArg B (J.corrected hxC)).trans (h ⟨⟨⟨hxC,hxE⟩,hx.1.2⟩,hx.2⟩)

/-- Separation from the added window is one concrete sufficient
condition for the new triangle. No condition is vacuously
discarded when the second calibration actually meets that window. -/
theorem actualNativeAdjacent_nextCalibration_of_separated
    {φ : SmoothAction D G F P} {ζ : SymplecticForm F P} {ν : P → V}
    {a : G → M → M} {μ : M → V} {Ω : Form E M 2} {L R W : Set V} {q : V}
    (e f u : T) (he : ActualNativeSaturatedComparison a φ.action μ ν Ω ζ.form L e)
    (J : ActualNativeCalibratedAdjacentExtension φ ζ ν a μ Ω e f L R W q)
    (W' : Set V) (p : V → ℝ) (C : G) (hSep : Disjoint W W')
    (hOld : EqOn (actualNativePhysicalGaugeMap φ ν (range ν ∩ W') p C ∘ e) u
      ((e.source ∩ u.source) ∩ μ ⁻¹' W')) :
    EqOn (actualNativePhysicalGaugeMap φ ν (range ν ∩ W') p C ∘ J.result) u
      ((J.result.source ∩ u.source) ∩ μ ⁻¹' W') := by
  apply (actualNativeAdjacent_nextCalibration_iff e f u he J W' p C hOld).mpr
  intro x hx
  have hU := (J.cut_checked.source_iff x).mp hx.1.1.1
  exact False.elim (Set.disjoint_left.mp hSep (J.carrier_in (ball_subset_closedBall hU)).2 hx.2)

/-- Two genuine controlled attachments, where the second may meet
the first new cut. The exact triangle, rather than an assumption
about connected covers, gives calibration on the enlarged
incumbent. Both entire prior maps are preserved on their domains. -/
theorem exists_actualNativeSecondCalibratedAdjacentExtension [CompactSpace P]
    (φ : SmoothAction D G F P) (ζ : SymplecticForm F P) (ν : P → V)
    (hφ : φ.IsSymplectic ζ) (hν : IsMomentMap φ ζ ν)
    (hP : Convex ℝ (range ν)) (hi : (interior (range ν)).Nonempty)
    {a : G → M → M} {μ : M → V} {Ω : Form E M 2} {L R W R' : Set V} {q : V}
    (e f u : T) (he : ActualNativeSaturatedComparison a φ.action μ ν Ω ζ.form L e)
    (hu : ActualNativeSaturatedComparison a φ.action μ ν Ω ζ.form R' u)
    (J : ActualNativeCalibratedAdjacentExtension φ ζ ν a μ Ω e f L R W q)
    (q' : V) (hqP : q' ∈ range ν) (hqL : q' ∉ L ∪ ball q J.radius)
    (hqCl : q' ∈ closure (range ν ∩ (L ∪ ball q J.radius))) (hqR : q' ∈ R')
    (W' : Set V) (hW' : IsOpen W') (hqW : q' ∈ W')
    (p : V → ℝ) (C : G) (hp : ContDiffOn ℝ ∞ p (range ν ∩ W'))
    (hOld : EqOn (actualNativePhysicalGaugeMap φ ν (range ν ∩ W') p C ∘ e) u
      ((e.source ∩ u.source) ∩ μ ⁻¹' W'))
    (hTriangle : EqOn (actualNativePhysicalGaugeMap φ ν (range ν ∩ W') p C ∘ (J.gauge.gauge.symm ∘ f)) u
      (((J.cut.source \ e.source) ∩ u.source) ∩ μ ⁻¹' W')) :
    ∃ K : ActualNativeCalibratedAdjacentExtension φ ζ ν a μ Ω J.result u (L ∪ ball q J.radius) R' W' q',
      EqOn K.result e e.source ∧ EqOn K.result J.result J.result.source ∧
      e.source ⊂ K.result.source ∧ e.target ⊂ K.result.target := by
  have hMove := (actualNativeAdjacent_nextCalibration_iff e f u he J W' p C hOld).mpr hTriangle
  obtain ⟨K⟩ := exists_actualNativeCalibratedAdjacentExtension φ ζ ν hφ hν hP hi J.result u J.checked hu
    q' hqP hqL hqCl hqR W' hW' hqW p C hp hMove
  exact ⟨K,fun x hx ↦ (K.preserves (J.bigger_source.le hx)).trans (J.preserves hx),K.preserves,
    J.bigger_source.trans K.bigger_source,J.bigger_target.trans K.bigger_target⟩

#print axioms actualNativeAdjacent_nextCalibration_iff
#print axioms actualNativeAdjacent_nextCalibration_of_separated
#print axioms exists_actualNativeSecondCalibratedAdjacentExtension
end CannasHarness.Chapter28ActualNativeAdjacentCalibrationTransfer
