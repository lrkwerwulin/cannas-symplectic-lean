import CannasHarness.Chapter16ActualHW12CP1StereographicOutward

set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false

noncomputable section
open scoped ContDiff Manifold
open CannasHarness.Ch16HW12Log CannasHarness.Ch16HW12Sphere
open CannasHarness.Chapter29LiteralBookCylinderSphere
open CannasHarness.Chapter29LiteralBookRoundSphereNorthChart
open CannasHarness.Chapter29LiteralBookRoundSphereNativeAtlas
open CannasHarness.Chapter29LiteralBookAuthorSphereFullArea
open CannasHarness.Chapter29LiteralBookRoundSphereNativeArea
open CannasHarness.Chapter29LiteralBookSphereOutwardArea

local notation "I" => 𝓘(ℝ,ℂ)
local notation "IB" => 𝓘(ℝ,BookCartesian3)
local instance : ChartedSpace ℂ BookRoundSphere := bookRoundSphereChartedSpace
local instance : IsManifold I ∞ BookRoundSphere := bookRoundSphere_real_isManifold

theorem raw_HW12_7_both_true_stereographic_native_pullbacks (z : ℂ) :
    ∀ i : Bool, (hw12ActualAmbientFS (fun _ : Fin 1 => z)).compContinuousLinearMap hw12CP1Line =
      (1/4 : ℝ) • (hw12ActualRoundStandardArea ((bookSphereTwoCharts i).symm z)).compContinuousLinearMap
        (mfderiv I I (bookSphereTwoCharts i).symm z) := by
  intro i
  exact hw12FS_actual_quarter_outward_on_both_stereographic_charts i z

theorem raw_HW12_7_outward_geometry_is_not_rescaled (p : BookRoundSphere)
    (u v : TangentSpace I p) :
    hw12ActualRoundStandardArea p ![u,v] =
      let b := bookSphereCartesian p
      let U := mfderiv I IB bookSphereCartesian p u
      let V := mfderiv I IB bookSphereCartesian p v
      b 0 * (U 1 * V 2 - U 2 * V 1) - b 1 * (U 0 * V 2 - U 2 * V 0) +
        b 2 * (U 0 * V 1 - U 1 * V 0) :=
  hw12ActualRoundStandardArea_eval p u v

theorem raw_HW12_7_ordered_plane_value_at_both_chart_centers (i : Bool) :
    bookSphereNativeAreaPullback hw12ActualRoundStandardArea i 0 ![(1:ℂ),Complex.I] = 4 := by
  rw [hw12ActualRoundStandardArea_inverse_chart_pairs,bookAuthorPlaneArea_dxdy]
  norm_num [bookRoundSphereDenominator]

#print axioms raw_HW12_7_both_true_stereographic_native_pullbacks
#print axioms raw_HW12_7_outward_geometry_is_not_rescaled
#print axioms raw_HW12_7_ordered_plane_value_at_both_chart_centers
