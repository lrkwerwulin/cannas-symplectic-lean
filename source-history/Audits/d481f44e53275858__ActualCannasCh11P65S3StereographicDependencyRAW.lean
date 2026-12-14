import CannasHarness.Chapter11ActualS3StereographicOverlap

/-! Literal checks on the original Euclidean unit sphere and the actual maps used
by its two stereographic charts, as geometry for the p.65 b011 de Rham step. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 2900000
noncomputable section
open Set
open scoped Manifold BigOperators ContDiff
open CannasHarness.Smooth.Ch11OriginalHopfPositive (Ambient)
open CannasHarness.Smooth.Ch11ActualS3Stereo

local instance : ChartedSpace X3 (Metric.sphere (0 : Ambient) 1) := actualS3TwoChartedSpace

theorem raw_actual_unit_sphere_has_two_chart_smooth_structure :
    IsManifold (𝓘(ℝ, (Fin 3 → ℝ))) ∞ (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :=
  actual_standard_s3_is_manifold_two_stereographic

theorem raw_two_real_charts_cover_true_s3 :
    actualNorth.source ∪ actualSouth.source =
      (Set.univ : Set (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)) :=
  actual_antipodal_stereo_cover

theorem raw_north_coordinate (p : Metric.sphere (0 : Ambient) 1) (i : Fin 3) :
    actualNorth p i = p.1 i.succ / (1 - p.1 0) := by
  change (actualStereoAmbient 1 p.1) i = p.1 i.succ / (1 - p.1 0)
  simp only [actualStereoAmbient, one_mul, actual_height_apply,
    Pi.smul_apply, smul_eq_mul, actual_horizontal_apply, div_eq_mul_inv]
  exact mul_comm _ _

theorem raw_north_inverse_components (x : Fin 3 → ℝ) (i : Fin 3) :
    (actualNorth.symm x).1 0 = ((∑ j, (x j)^2) - 1) / ((∑ j, (x j)^2) + 1) ∧
      (actualNorth.symm x).1 i.succ = 2 * x i / ((∑ j, (x j)^2) + 1) := by
  change
    actualHeight (actualStereoFrom 1 actualNorthSign x).1 =
      ((actualHorizontalSq x) - 1) / (actualHorizontalSq x + 1) ∧
    actualHorizontal (actualStereoFrom 1 actualNorthSign x).1 i =
      2 * x i / (actualHorizontalSq x + 1)
  rw [actual_stereo_from_height, one_mul, actual_stereo_from_horizontal]
  constructor
  · rfl
  · simp only [Pi.smul_apply, smul_eq_mul]
    exact div_mul_eq_mul_div₀ _ _ _

theorem raw_both_changes_have_literal_puncture :
    (actualNorth.symm.trans actualSouth).source = ({0}ᶜ : Set (Fin 3 → ℝ)) ∧
      (actualNorth.symm.trans actualSouth).target = ({0}ᶜ : Set (Fin 3 → ℝ)) :=
  ⟨actual_stereo_transition_source 1 actualNorthSign actualSouthSign,
    actual_stereo_transition_target 1 actualNorthSign actualSouthSign⟩

theorem raw_common_change_is_inversion_on_actual_nonzero_x
    (x : Fin 3 → ℝ) (hx : x ≠ 0) (i : Fin 3) :
    (actualNorth.symm.trans actualSouth) x i = x i / (∑ j, (x j)^2) ∧
      (actualSouth.symm.trans actualNorth) x i = x i / (∑ j, (x j)^2) := by
  have h := actual_stereo_opposite_transition_is_both_directions 1 actualNorthSign actualSouthSign x hx
  change (actualNorth.symm.trans actualSouth) x = actualInversion x ∧
    (actualSouth.symm.trans actualNorth) x = actualInversion x at h
  rw [h.1,h.2]
  constructor <;> exact mul_comm _ _

#print axioms raw_actual_unit_sphere_has_two_chart_smooth_structure
#print axioms raw_two_real_charts_cover_true_s3
#print axioms raw_north_coordinate
#print axioms raw_north_inverse_components
#print axioms raw_both_changes_have_literal_puncture
#print axioms raw_common_change_is_inversion_on_actual_nonzero_x

