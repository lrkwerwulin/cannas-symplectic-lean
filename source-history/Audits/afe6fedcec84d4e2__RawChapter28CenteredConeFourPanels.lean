import CannasHarness.Chapter28CenteredConeFourPanelCounterexample

set_option autoImplicit false
set_option quotPrecheck false
set_option warningAsError true
noncomputable section

open Set Function Topology
open CannasHarness.Chapter28OriginalOrbitCenteredConeChart
open CannasHarness.Chapter28CenteredConeFourPanelGeometry
open CannasHarness.Chapter28CenteredConeFourPanelActualSpace
open CannasHarness.Chapter28CenteredConeFourPanelCounterexample

theorem raw_actual_fourPanel_coincident_centres :
    topCenter ≠ bottomCenter ∧ fourPanelProjection topCenter = 0 ∧
      fourPanelProjection bottomCenter = 0 :=
  ⟨fourPanel_centers_distinct,fourPanel_center_projections⟩

theorem raw_convex_literal_image :
    range fourPanelProjection = rectangle (-1) 1 (-1) 1 ∧
      Convex ℝ (range fourPanelProjection) := by
  have h := fourPanelProjection_range
  refine ⟨h,?_⟩
  rw [h]
  exact square_convex

theorem raw_each_literal_graph_point_has_a_chart :
    ∃ w : (x : FourPanelSpace) → OriginalOrbitCenteredConeChart fourPanelProjection x,
      ∀ (x : FourPanelSpace) (y : (w x).source),
        ((w x).chart y).val = fourPanelProjection y.val - fourPanelProjection x := by
  obtain ⟨w,_,_⟩ := exists_fourPanel_unsynchronized_chart_family
  exact ⟨w,fun x y => (w x).readout y⟩

theorem raw_two_actual_chart_signed_directions :
    ∃ w : (x : FourPanelSpace) → OriginalOrbitCenteredConeChart fourPanelProjection x,
       ((0,1) : Plane) ∈ (w topCenter).cone ∧
       ((0,1) : Plane) ∉ (w bottomCenter).cone := by
  obtain ⟨w,ha,hb⟩ := exists_fourPanel_unsynchronized_chart_family
  refine ⟨w,?_,?_⟩
  · rw [ha]
    change (0:ℝ) ≤ 1
    norm_num
  · rw [hb]
    change ¬ (1:ℝ) ≤ 0
    norm_num

theorem raw_actual_weak_chart_counterexample :
    IsCompact fourPanelCarrier ∧ IsConnected fourPanelCarrier ∧
      Convex ℝ (range fourPanelProjection) ∧
      ∃ w : (x : FourPanelSpace) → OriginalOrbitCenteredConeChart fourPanelProjection x,
        ∃ x y : FourPanelSpace, x ≠ y ∧ fourPanelProjection x = fourPanelProjection y ∧
          (w x).cone ≠ (w y).cone := by
  obtain ⟨hc,hn,hv,w,hxy,hd⟩ := fourPanel_compactConnected_convexRange_unsynchronized
  exact ⟨hc,hn,hv,w,topCenter,bottomCenter,fourPanel_centers_distinct,hxy,hd⟩

#print axioms raw_actual_fourPanel_coincident_centres
#print axioms raw_convex_literal_image
#print axioms raw_each_literal_graph_point_has_a_chart
#print axioms raw_two_actual_chart_signed_directions
#print axioms raw_actual_weak_chart_counterexample
