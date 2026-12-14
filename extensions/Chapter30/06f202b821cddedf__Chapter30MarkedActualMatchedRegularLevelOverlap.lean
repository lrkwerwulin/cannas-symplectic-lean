import CannasHarness.Chapter30MarkedNativeLevelCoordinateOverlap

/-! Two independent choices of center in the already constructed
retained same-map comparison give actual coincident transition
domains, coordinate representatives, and smooth maps on the two
original sides, even when the two normal kernel types are different. -/

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 3200000
set_option maxRecDepth 2048
set_option Elab.async false

noncomputable section
namespace Cannas.ActualCoisotropicAffine
open Set Function Filter
open scoped ContDiff Manifold Topology

section Pair
variable {X Y F K : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup K] [NormedSpace ℝ K]

/-- Two actual ambient moment charts using a common product coordinate
through the same open comparison. The fiber model K can depend on
the center in the application; it is kept explicit to make the
native overlap type independent of an elaborator's kernel reductions. -/
structure MarkedActualMomentOverlapPair
    (e : OpenPartialHomeomorph X Y) (μ₀ : X → F) (μ₁ : Y → F) (c : F)
    (a : OpenPartialHomeomorph X (F × K)) (b : OpenPartialHomeomorph Y (F × K)) : Prop where
  sourceIn : a.source ⊆ e.source
  actualSourceImage : b.source = e '' a.source
  sameChartTarget : b.target = a.target
  sourceChartSmooth : ContDiffOn ℝ ∞ a a.source
  sourceChartInverseSmooth : ContDiffOn ℝ ∞ a.symm a.target
  targetChartSmooth : ContDiffOn ℝ ∞ b b.source
  targetChartInverseSmooth : ContDiffOn ℝ ∞ b.symm b.target
  sourceMomentCoordinate : ∀ y ∈ a.source, μ₀ y = c+(a y).1
  targetMomentCoordinate : ∀ z ∈ b.source, μ₁ z = c+(b z).1
  sourceComparisonCoordinate : ∀ y ∈ a.source, b (e y) = a y
  inverseChartComparison : (b.symm : F × K → Y) = e ∘ a.symm

end Pair

variable {X Y F K₀ K₁ : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup K₀] [NormedSpace ℝ K₀]
  [NormedAddCommGroup K₁] [NormedSpace ℝ K₁]
variable {e : OpenPartialHomeomorph X Y} {μ₀ : X → F} {μ₁ : Y → F} {c₀ c₁ : F}
variable {a₀ : OpenPartialHomeomorph X (F × K₀)} {b₀ : OpenPartialHomeomorph Y (F × K₀)}
variable {a₁ : OpenPartialHomeomorph X (F × K₁)} {b₁ : OpenPartialHomeomorph Y (F × K₁)}

/-- Actual equality of the overlap sets on the two original sides,
with no saturated or invariant slice hypothesis. Ambient injectivity
is used only on the true source of the retained comparison. -/
theorem actual_matched_regular_level_overlap_source
    (C₀ : MarkedActualMomentOverlapPair e μ₀ μ₁ c₀ a₀ b₀)
    (C₁ : MarkedActualMomentOverlapPair e μ₀ μ₁ c₁ a₁ b₁)
    {t _s : F} (h : c₀+t = c₁+_s) :
    (markedNativeLevelCoordinateOverlap a₀ a₁ μ₀ C₀.sourceMomentCoordinate C₁.sourceMomentCoordinate h).source =
      (markedNativeLevelCoordinateOverlap b₀ b₁ μ₁ C₀.targetMomentCoordinate C₁.targetMomentCoordinate h).source :=
  show markedLevelCoordinateOverlapDomain a₀ a₁ t = markedLevelCoordinateOverlapDomain b₀ b₁ t from
    Set.ext fun u =>
      let hp : markedLevelPoint b₀ t u = e (markedLevelPoint a₀ t u) :=
        congrFun C₀.inverseChartComparison (t,u)
      Iff.intro
        (fun hu =>
          let ht : (t,u) ∈ b₀.target := C₀.sameChartTarget.symm ▸ hu.1
          let hx : e (markedLevelPoint a₀ t u) ∈ e '' a₁.source := mem_image_of_mem e hu.2
          let hy : markedLevelPoint b₀ t u ∈ e '' a₁.source := hp.symm ▸ hx
          ⟨ht,C₁.actualSourceImage.symm ▸ hy⟩)
        (fun hv =>
          let ht : (t,u) ∈ a₀.target := C₀.sameChartTarget ▸ hv.1
          let hy : markedLevelPoint b₀ t u ∈ e '' a₁.source := C₁.actualSourceImage ▸ hv.2
          let hx : e (markedLevelPoint a₀ t u) ∈ e '' a₁.source := hp ▸ hy
          ⟨ht,Exists.elim hx (fun w hw =>
            let hW : w = markedLevelPoint a₀ t u :=
              e.injOn (C₁.sourceIn hw.1) (C₀.sourceIn (a₀.map_target ht)) hw.2
            hW ▸ hw.1)⟩)

/-- The exact equality includes the reverse chart's entry domain. -/
theorem actual_matched_regular_level_overlap_target
    (C₀ : MarkedActualMomentOverlapPair e μ₀ μ₁ c₀ a₀ b₀)
    (C₁ : MarkedActualMomentOverlapPair e μ₀ μ₁ c₁ a₁ b₁)
    {t _s : F} (h : c₀+t = c₁+_s) :
    (markedNativeLevelCoordinateOverlap a₀ a₁ μ₀ C₀.sourceMomentCoordinate C₁.sourceMomentCoordinate h).target =
      (markedNativeLevelCoordinateOverlap b₀ b₁ μ₁ C₀.targetMomentCoordinate C₁.targetMomentCoordinate h).target :=
  actual_matched_regular_level_overlap_source C₁ C₀ h.symm

/-- At a shared source kernel coordinate the actual transition is
identical whether it is computed in the source or target ambient model. -/
theorem actual_matched_regular_level_overlap_forward
    (C₀ : MarkedActualMomentOverlapPair e μ₀ μ₁ c₀ a₀ b₀)
    (C₁ : MarkedActualMomentOverlapPair e μ₀ μ₁ c₁ a₁ b₁)
    {t _s : F} (h : c₀+t = c₁+_s) :
    EqOn (markedNativeLevelCoordinateOverlap a₀ a₁ μ₀ C₀.sourceMomentCoordinate C₁.sourceMomentCoordinate h) (markedNativeLevelCoordinateOverlap b₀ b₁ μ₁ C₀.targetMomentCoordinate C₁.targetMomentCoordinate h) (markedNativeLevelCoordinateOverlap a₀ a₁ μ₀ C₀.sourceMomentCoordinate C₁.sourceMomentCoordinate h).source :=
  fun u hu =>
    let hp : markedLevelPoint b₀ t u = e (markedLevelPoint a₀ t u) :=
      congrFun C₀.inverseChartComparison (t,u)
    (congrArg Prod.snd (C₁.sourceComparisonCoordinate _ hu.2)).symm.trans
      (congrArg (fun y : Y => (b₁ y).2) hp.symm)

theorem actual_matched_regular_level_overlap_inverse
    (C₀ : MarkedActualMomentOverlapPair e μ₀ μ₁ c₀ a₀ b₀)
    (C₁ : MarkedActualMomentOverlapPair e μ₀ μ₁ c₁ a₁ b₁)
    {t _s : F} (h : c₀+t = c₁+_s) :
    EqOn (markedNativeLevelCoordinateOverlap a₀ a₁ μ₀ C₀.sourceMomentCoordinate C₁.sourceMomentCoordinate h).symm (markedNativeLevelCoordinateOverlap b₀ b₁ μ₁ C₀.targetMomentCoordinate C₁.targetMomentCoordinate h).symm (markedNativeLevelCoordinateOverlap a₀ a₁ μ₀ C₀.sourceMomentCoordinate C₁.sourceMomentCoordinate h).target :=
  actual_matched_regular_level_overlap_forward C₁ C₀ h.symm

/-- These are two true smooth chart changes in both directions on
their own exact domains; all forward and inverse maps are the
literal insert–decode–encode–project maps of the two level pairs. -/
theorem actual_matched_regular_level_overlap_smooth
    (C₀ : MarkedActualMomentOverlapPair e μ₀ μ₁ c₀ a₀ b₀)
    (C₁ : MarkedActualMomentOverlapPair e μ₀ μ₁ c₁ a₁ b₁)
    {t _s : F} (h : c₀+t = c₁+_s) :
    ContDiffOn ℝ ∞ (markedNativeLevelCoordinateOverlap a₀ a₁ μ₀ C₀.sourceMomentCoordinate C₁.sourceMomentCoordinate h) (markedNativeLevelCoordinateOverlap a₀ a₁ μ₀ C₀.sourceMomentCoordinate C₁.sourceMomentCoordinate h).source ∧ ContDiffOn ℝ ∞ (markedNativeLevelCoordinateOverlap a₀ a₁ μ₀ C₀.sourceMomentCoordinate C₁.sourceMomentCoordinate h).symm (markedNativeLevelCoordinateOverlap a₀ a₁ μ₀ C₀.sourceMomentCoordinate C₁.sourceMomentCoordinate h).target ∧
    ContDiffOn ℝ ∞ (markedNativeLevelCoordinateOverlap b₀ b₁ μ₁ C₀.targetMomentCoordinate C₁.targetMomentCoordinate h) (markedNativeLevelCoordinateOverlap b₀ b₁ μ₁ C₀.targetMomentCoordinate C₁.targetMomentCoordinate h).source ∧ ContDiffOn ℝ ∞ (markedNativeLevelCoordinateOverlap b₀ b₁ μ₁ C₀.targetMomentCoordinate C₁.targetMomentCoordinate h).symm (markedNativeLevelCoordinateOverlap b₀ b₁ μ₁ C₀.targetMomentCoordinate C₁.targetMomentCoordinate h).target :=
  ⟨marked_native_level_overlap_forward_smooth _ _ h C₀.sourceChartInverseSmooth C₁.sourceChartSmooth,
   marked_native_level_overlap_inverse_smooth _ _ h C₀.sourceChartSmooth C₁.sourceChartInverseSmooth,
   marked_native_level_overlap_forward_smooth _ _ h C₀.targetChartInverseSmooth C₁.targetChartSmooth,
   marked_native_level_overlap_inverse_smooth _ _ h C₀.targetChartSmooth C₁.targetChartInverseSmooth⟩

end Cannas.ActualCoisotropicAffine
