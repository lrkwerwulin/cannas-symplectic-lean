import CannasHarness.Chapter30MarkedActualLevelTransitionSecondChain

/-! The signed second derivative of the literal common-level
transition selected by two true independent original charts. -/

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1150000
set_option maxRecDepth 2048
set_option Elab.async false

noncomputable section
namespace Cannas.ActualCoisotropicAffine
open Set Function Filter
open scoped ContDiff Topology

variable {X Y F K₀ K₁ : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y] [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup K₀] [NormedSpace ℝ K₀] [NormedAddCommGroup K₁] [NormedSpace ℝ K₁]
variable {e : OpenPartialHomeomorph X Y} {μ₀ : X → F} {μ₁ : Y → F} {c₀ c₁ : F} {q : X}
variable {a₀ : OpenPartialHomeomorph X (F × K₀)} {b₀ : OpenPartialHomeomorph Y (F × K₀)}
variable {a₁ : OpenPartialHomeomorph X (F × K₁)} {b₁ : OpenPartialHomeomorph Y (F × K₁)}
local notation "Kq" => (LinearMap.ker (ContinuousLinearMap.toLinearMap (fderiv ℝ μ₀ q)))

/-- The literal level transition is the prior open coordinate
overlap after the actual native recenterings. -/
def markedActualNativeLevelChoiceOverlap
    (C₀ : MarkedActualMomentOverlapPair e μ₀ μ₁ c₀ a₀ b₀)
    (C₁ : MarkedActualMomentOverlapPair e μ₀ μ₁ c₁ a₁ b₁)
    (hq₀ : q ∈ a₀.source) (hq₁ : q ∈ a₁.source) :
    OpenPartialHomeomorph Kq Kq :=
  let A₀ := markedActualNativeChoiceSource C₀ hq₀
  let A₁ := markedActualNativeChoiceSource C₁ hq₁
  let N₀ := (marked_actual_native_choice_recenter_data C₀ hq₀).1
  let N₁ := (marked_actual_native_choice_recenter_data C₁ hq₁).1
  markedNativeLevelCoordinateOverlap A₀ A₁ μ₀ (t:=0) (s:=0)
    N₀.momentCoordinate N₁.momentCoordinate rfl

/-- Actual forward and reverse transition second jets lift exactly
the signed difference of the two physical level decoder second jets.
Reverse also negates the forward jet inside the literal kernel, not
merely after passing to any quotient. -/
theorem marked_actual_native_level_choice_overlap_second_jet
    (C₀ : MarkedActualMomentOverlapPair e μ₀ μ₁ c₀ a₀ b₀)
    (C₁ : MarkedActualMomentOverlapPair e μ₀ μ₁ c₁ a₁ b₁)
    (hq₀ : q ∈ a₀.source) (hq₁ : q ∈ a₁.source) :
    let τ := markedActualNativeLevelChoiceOverlap C₀ C₁ hq₀ hq₁
    MarkedNativeLevelSecondTransitionFacts τ
        (markedActualNativeLevelDecode C₀ hq₀) (markedActualNativeLevelDecode C₁ hq₁)
        (fderiv ℝ μ₀ q).toLinearMap.ker.subtypeL ∧
      ∀ k l : Kq, markedAffineSecondJet τ.symm 0 k l = -markedAffineSecondJet τ 0 k l := by
  let τ := markedActualNativeLevelChoiceOverlap C₀ C₁ hq₀ hq₁
  let j := (fderiv ℝ μ₀ q).toLinearMap.ker.subtypeL
  let Δ := markedActualChartLiftDifference C₀ C₁ hq₀ hq₁
  have hΔ (w : F) : j (Δ w) =
      markedActualChartMomentRightInverse a₀ q w-markedActualChartMomentRightInverse a₁ q w :=
    marked_actual_chart_lift_difference_value C₀ C₁ hq₀ hq₁ w
  have H : MarkedNativeLevelSecondTransitionFacts τ
      (markedActualNativeLevelDecode C₀ hq₀) (markedActualNativeLevelDecode C₁ hq₁) j :=
    marked_actual_normalized_level_second_transition
      (marked_actual_native_choice_recenter_data C₀ hq₀).1
      (marked_actual_native_choice_recenter_data C₁ hq₁).1 Δ hΔ
  refine ⟨H,fun k l => Subtype.ext ?_⟩
  change j (markedAffineSecondJet τ.symm 0 k l) = j (-markedAffineSecondJet τ 0 k l)
  rw [map_neg,H.forwardAcceleration,H.inverseAcceleration,neg_sub]

end Cannas.ActualCoisotropicAffine
