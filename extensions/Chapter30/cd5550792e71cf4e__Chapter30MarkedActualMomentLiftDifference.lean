import CannasHarness.Chapter30MarkedActualRecenteredLevelOverlap

/-! Two actual chart-selected right lifts need not be equal. Compare
them by their uniquely determined continuous linear difference in
the literal original moment kernel. The direction is lift₀ minus
lift₁, corresponding to old coordinates 0 into new coordinates 1. -/

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 850000
set_option maxRecDepth 2048
set_option Elab.async false

noncomputable section
namespace Cannas.ActualCoisotropicAffine
open Set Function
open scoped ContDiff Topology

section Linear
variable {V F : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- The exact difference of two bounded right splittings with its
codomain restricted to the original derivative kernel. -/
def markedMomentLiftDifference
    (D : V →L[ℝ] F) (R₀ R₁ : F →L[ℝ] V)
    (h₀ : D.comp R₀ = ContinuousLinearMap.id ℝ F)
    (h₁ : D.comp R₁ = ContinuousLinearMap.id ℝ F) :
    F →L[ℝ] D.toLinearMap.ker :=
  (R₀-R₁).codRestrict D.toLinearMap.ker (by
    intro w
    change D (R₀ w-R₁ w) = 0
    have h₀w : D (R₀ w) = w := congrArg (fun A : F →L[ℝ] F => A w) h₀
    have h₁w : D (R₁ w) = w := congrArg (fun A : F →L[ℝ] F => A w) h₁
    rw [map_sub,h₀w,h₁w,sub_self])

theorem marked_moment_lift_difference_value
    (D : V →L[ℝ] F) (R₀ R₁ : F →L[ℝ] V)
    (h₀ : D.comp R₀ = ContinuousLinearMap.id ℝ F)
    (h₁ : D.comp R₁ = ContinuousLinearMap.id ℝ F) (w : F) :
    (markedMomentLiftDifference D R₀ R₁ h₀ h₁ w : V) = R₀ w-R₁ w :=
  rfl

/-- The ambient comparison is a factorization, not only a pointwise
membership assertion; the factor is unique as a continuous linear map. -/
theorem marked_moment_lift_difference_factorization
    (D : V →L[ℝ] F) (R₀ R₁ : F →L[ℝ] V)
    (h₀ : D.comp R₀ = ContinuousLinearMap.id ℝ F)
    (h₁ : D.comp R₁ = ContinuousLinearMap.id ℝ F) :
    D.toLinearMap.ker.subtypeL.comp (markedMomentLiftDifference D R₀ R₁ h₀ h₁) = R₀-R₁ ∧
      ∀ T : F →L[ℝ] D.toLinearMap.ker, D.toLinearMap.ker.subtypeL.comp T = R₀-R₁ →
        T = markedMomentLiftDifference D R₀ R₁ h₀ h₁ := by
  refine ⟨rfl,?_⟩
  intro T hT
  apply ContinuousLinearMap.ext
  intro w
  exact Subtype.ext (congrArg (fun A : F →L[ℝ] V => A w) hT)

/-- Reversing the two choices reverses the actual kernel-valued
difference, with the exact sign used for the inverse transition. -/
theorem marked_moment_lift_difference_reverse
    (D : V →L[ℝ] F) (R₀ R₁ : F →L[ℝ] V)
    (h₀ : D.comp R₀ = ContinuousLinearMap.id ℝ F)
    (h₁ : D.comp R₁ = ContinuousLinearMap.id ℝ F) :
    markedMomentLiftDifference D R₁ R₀ h₁ h₀ = -markedMomentLiftDifference D R₀ R₁ h₀ h₁ := by
  apply ContinuousLinearMap.ext
  intro w
  apply Subtype.ext
  change R₁ w-R₀ w = -(R₀ w-R₁ w)
  abel

/-- Changing lifts through a third actual choice adds the two
kernel-valued changes; this is the literal linear change of lift. -/
theorem marked_moment_lift_difference_add
    (D : V →L[ℝ] F) (R₀ R₁ R₂ : F →L[ℝ] V)
    (h₀ : D.comp R₀ = ContinuousLinearMap.id ℝ F)
    (h₁ : D.comp R₁ = ContinuousLinearMap.id ℝ F)
    (h₂ : D.comp R₂ = ContinuousLinearMap.id ℝ F) :
    markedMomentLiftDifference D R₀ R₂ h₀ h₂ =
      markedMomentLiftDifference D R₀ R₁ h₀ h₁ + markedMomentLiftDifference D R₁ R₂ h₁ h₂ := by
  apply ContinuousLinearMap.ext
  intro w
  apply Subtype.ext
  change R₀ w-R₂ w = (R₀ w-R₁ w)+(R₁ w-R₂ w)
  abel

end Linear

variable {X Y F K₀ K₁ : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y] [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup K₀] [NormedSpace ℝ K₀] [NormedAddCommGroup K₁] [NormedSpace ℝ K₁]
variable {e : OpenPartialHomeomorph X Y} {μ₀ : X → F} {μ₁ : Y → F} {c₀ c₁ : F} {q : X}
variable {a₀ : OpenPartialHomeomorph X (F × K₀)} {b₀ : OpenPartialHomeomorph Y (F × K₀)}
variable {a₁ : OpenPartialHomeomorph X (F × K₁)} {b₁ : OpenPartialHomeomorph Y (F × K₁)}

/-- For the actual two old choices this is the literal kernel-valued
difference of the inverse-coordinate derivatives after inserting
the same moment direction. No right lift is an extra input. -/
def markedActualChartLiftDifference
    (C₀ : MarkedActualMomentOverlapPair e μ₀ μ₁ c₀ a₀ b₀)
    (C₁ : MarkedActualMomentOverlapPair e μ₀ μ₁ c₁ a₁ b₁)
    (_hq₀ : q ∈ a₀.source) (_hq₁ : q ∈ a₁.source) :
    F →L[ℝ] (fderiv ℝ μ₀ q).toLinearMap.ker :=
  markedMomentLiftDifference (fderiv ℝ μ₀ q)
    (markedActualChartMomentRightInverse a₀ q) (markedActualChartMomentRightInverse a₁ q)
    (marked_actual_chart_moment_right_inverse a₀ μ₀ c₀ C₀.sourceMomentCoordinate
      C₀.sourceChartSmooth C₀.sourceChartInverseSmooth _hq₀)
    (marked_actual_chart_moment_right_inverse a₁ μ₀ c₁ C₁.sourceMomentCoordinate
      C₁.sourceChartSmooth C₁.sourceChartInverseSmooth _hq₁)

theorem marked_actual_chart_lift_difference_value
    (C₀ : MarkedActualMomentOverlapPair e μ₀ μ₁ c₀ a₀ b₀)
    (C₁ : MarkedActualMomentOverlapPair e μ₀ μ₁ c₁ a₁ b₁)
    (hq₀ : q ∈ a₀.source) (hq₁ : q ∈ a₁.source) (w : F) :
    (markedActualChartLiftDifference C₀ C₁ hq₀ hq₁ w : X) =
      fderiv ℝ a₀.symm (a₀ q) (w,0)-fderiv ℝ a₁.symm (a₁ q) (w,0) :=
  rfl

theorem marked_actual_chart_lift_difference_reverse
    (C₀ : MarkedActualMomentOverlapPair e μ₀ μ₁ c₀ a₀ b₀)
    (C₁ : MarkedActualMomentOverlapPair e μ₀ μ₁ c₁ a₁ b₁)
    (hq₀ : q ∈ a₀.source) (hq₁ : q ∈ a₁.source) :
    markedActualChartLiftDifference C₁ C₀ hq₁ hq₀ = -markedActualChartLiftDifference C₀ C₁ hq₀ hq₁ :=
  marked_moment_lift_difference_reverse _ _ _ _ _

end Cannas.ActualCoisotropicAffine
