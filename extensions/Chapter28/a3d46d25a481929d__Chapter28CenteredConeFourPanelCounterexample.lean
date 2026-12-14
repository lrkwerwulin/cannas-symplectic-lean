import CannasHarness.Chapter28CenteredConeFourPanelActualSpace

set_option autoImplicit false
set_option quotPrecheck false
set_option warningAsError true
set_option maxHeartbeats 1300000
noncomputable section

open Set Function Topology
namespace CannasHarness.Chapter28CenteredConeFourPanelCounterexample
open CannasHarness.Chapter28OriginalOrbitCenteredConeChart
open CannasHarness.Chapter28FinitePolyhedralUnionCone
open CannasHarness.Chapter28FiniteGraphPanelLocalChart
open CannasHarness.Chapter28CenteredConeFourPanelGeometry
open CannasHarness.Chapter28CenteredConeFourPanelActualSpace

local notation "X" => FourPanelSpace
local notation "f" => fourPanelProjection
local notation "A" => graphPanelActiveTarget panelBase panelHeight
local notation "u" => graphPanelPoint panelBase panelHeight

private theorem every_fourPanel_center_has_cone_chart (x : X) :
    Nonempty (OriginalOrbitCenteredConeChart f x) := by
  let I := {i : Panel // x ∈ range (u i)}
  let B := fun j : I × Tile => tileBox j.1.val j.2
  let L := fun (_ : I × Tile) => rectangleNormal
  let b := fun j : I × Tile => rectangleBound (B j).1 (B j).2.1 (B j).2.2.1 (B j).2.2.2
  have hTile (i : I) (j : Tile) :
      tileRectangle i.val j = panelHalfspaceCarrier (L (i,j)) (b (i,j)) := by
    exact rectangle_eq_inequalities _ _ _ _
  have hEq : A x = ⋃ j : I × Tile, panelHalfspaceCarrier (L j) (b j) := by
    ext d
    change d ∈ (⋃ i : I, panelBase i.val) ↔ _
    rw [mem_iUnion,mem_iUnion]
    constructor
    · rintro ⟨i,hi⟩
      rw [panelBase_eq_tileUnion] at hi
      obtain ⟨j,hj⟩ := mem_iUnion.mp hi
      exact ⟨(i,j),hTile i j ▸ hj⟩
    · rintro ⟨⟨i,j⟩,hi⟩
      refine ⟨i,?_⟩
      rw [panelBase_eq_tileUnion]
      exact mem_iUnion.mpr ⟨j,(hTile i j).symm ▸ hi⟩
  obtain ⟨C,hC,ε,hε,hG⟩ := finiteHalfspaceUnion_exists_centeredPositiveCone L b (f x)
  have hCone (d : Plane) (hd : d ∈ Metric.ball 0 ε) : (f x+d ∈ A x ↔ d ∈ C) := by
    rw [hEq]
    exact hG d hd
  obtain ⟨w,_⟩ := exists_graphPanelCenteredConeChart panelBase panelHeight panelBase_compact
    panelHeight_continuous x (fourPanelProjection_locally_injOn x) C hC ε hε hCone
  exact ⟨w⟩

def topCenter : X := u .top ⟨0,by
  change ((-1:ℝ) ≤ 0 ∧ (0:ℝ) ≤ 1) ∧ ((0:ℝ) ≤ 0 ∧ (0:ℝ) ≤ 1)
  norm_num⟩
def bottomCenter : X := u .bottom ⟨0,by
  change ((-1:ℝ) ≤ 0 ∧ (0:ℝ) ≤ 1) ∧ ((-1:ℝ) ≤ 0 ∧ (0:ℝ) ≤ 0)
  norm_num⟩

def positiveHalfCone : Set Plane := {d | 0 ≤ d.2}
def negativeHalfCone : Set Plane := {d | d.2 ≤ 0}

theorem fourPanel_center_projections :
    f topCenter = 0 ∧ f bottomCenter = 0 := ⟨rfl,rfl⟩

theorem fourPanel_centers_distinct : topCenter ≠ bottomCenter := by
  intro h
  have h' := congrArg (fun p : X => p.val.2) h
  change panelHeight .top (0:Plane) = panelHeight .bottom (0:Plane) at h'
  norm_num [panelHeight,leftGap,rightGap,max_def] at h'

private theorem topCenter_in_panel_iff (i : Panel) : topCenter ∈ range (u i) ↔ i = .top := by
  constructor
  · intro h
    have hh := ((graphPanel_mem_exact topCenter.val i).mp
      ((graphPanelPoint_mem_range_iff panelBase panelHeight i topCenter).mp h)).2
    change panelHeight .top (0:Plane) = panelHeight i (0:Plane) at hh
    cases i <;> first | rfl | norm_num [panelHeight,leftGap,rightGap,max_def] at hh
  · rintro rfl
    exact mem_range_self _

private theorem bottomCenter_in_panel_iff (i : Panel) : bottomCenter ∈ range (u i) ↔ i = .bottom := by
  constructor
  · intro h
    have hh := ((graphPanel_mem_exact bottomCenter.val i).mp
      ((graphPanelPoint_mem_range_iff panelBase panelHeight i bottomCenter).mp h)).2
    change panelHeight .bottom (0:Plane) = panelHeight i (0:Plane) at hh
    cases i <;> first | rfl | norm_num [panelHeight,leftGap,rightGap,max_def] at hh
  · rintro rfl
    exact mem_range_self _

private theorem topCenter_active_target : A topCenter = upper := by
  ext d
  rw [graphPanelActiveTarget,mem_iUnion]
  constructor
  · rintro ⟨i,hi⟩
    have he : i.val = .top := (topCenter_in_panel_iff i.val).mp i.property
    rwa [he] at hi
  · intro hd
    exact ⟨⟨.top,(topCenter_in_panel_iff _).mpr rfl⟩,hd⟩

private theorem bottomCenter_active_target : A bottomCenter = lower := by
  ext d
  rw [graphPanelActiveTarget,mem_iUnion]
  constructor
  · rintro ⟨i,hi⟩
    have he : i.val = .bottom := (bottomCenter_in_panel_iff i.val).mp i.property
    rwa [he] at hi
  · intro hd
    exact ⟨⟨.bottom,(bottomCenter_in_panel_iff _).mpr rfl⟩,hd⟩

private theorem unitSmall_coordinates (d : Plane) (hd : d ∈ Metric.ball 0 1) :
    d.1 ∈ Icc (-1:ℝ) 1 ∧ d.2 ∈ Icc (-1:ℝ) 1 := by
  have hD := Metric.mem_ball.mp hd
  rw [Prod.dist_eq] at hD
  have h₁ : |d.1-0| < 1 := by
    rw [← Real.dist_eq]
    exact (le_max_left _ _).trans_lt hD
  have h₂ : |d.2-0| < 1 := by
    rw [← Real.dist_eq]
    exact (le_max_right _ _).trans_lt hD
  rw [sub_zero] at h₁ h₂
  exact ⟨⟨(abs_lt.mp h₁).1.le,(abs_lt.mp h₁).2.le⟩,
    ⟨(abs_lt.mp h₂).1.le,(abs_lt.mp h₂).2.le⟩⟩

theorem exists_topCenter_chart :
    ∃ w : OriginalOrbitCenteredConeChart f topCenter, w.cone = positiveHalfCone := by
  apply exists_graphPanelCenteredConeChart panelBase panelHeight panelBase_compact panelHeight_continuous
    topCenter (fourPanelProjection_locally_injOn topCenter) positiveHalfCone
    (by
      intro d hd t ht
      change 0 ≤ t * d.2
      exact mul_nonneg ht.le hd) 1 zero_lt_one
  intro d hd
  rw [topCenter_active_target]
  change (0 : Plane)+d ∈ upper ↔ d ∈ positiveHalfCone
  rw [zero_add]
  have h := unitSmall_coordinates d hd
  exact ⟨fun hm => hm.2.1,fun hc => ⟨h.1,hc,h.2.2⟩⟩

theorem exists_bottomCenter_chart :
    ∃ w : OriginalOrbitCenteredConeChart f bottomCenter, w.cone = negativeHalfCone := by
  apply exists_graphPanelCenteredConeChart panelBase panelHeight panelBase_compact panelHeight_continuous
    bottomCenter (fourPanelProjection_locally_injOn bottomCenter) negativeHalfCone
    (by
      intro d hd t ht
      change t * d.2 ≤ 0
      exact mul_nonpos_of_nonneg_of_nonpos ht.le hd) 1 zero_lt_one
  intro d hd
  rw [bottomCenter_active_target]
  change (0 : Plane)+d ∈ lower ↔ d ∈ negativeHalfCone
  rw [zero_add]
  have h := unitSmall_coordinates d hd
  exact ⟨fun hm => hm.2.2,fun hc => ⟨h.1,h.2.1,hc⟩⟩

/-- One actual family of true open centered cone charts, with the
opposite signed half-planes at the two distinct centre sheets. -/
theorem exists_fourPanel_unsynchronized_chart_family :
    ∃ w : (x : X) → OriginalOrbitCenteredConeChart f x,
      (w topCenter).cone = positiveHalfCone ∧ (w bottomCenter).cone = negativeHalfCone := by
  classical
  obtain ⟨w₀,h₀⟩ := exists_topCenter_chart
  obtain ⟨w₁,h₁⟩ := exists_bottomCenter_chart
  let w : (x : X) → OriginalOrbitCenteredConeChart f x := fun x =>
    if h : x = topCenter then h.symm ▸ w₀
    else if h : x = bottomCenter then h.symm ▸ w₁
    else Classical.choice (every_fourPanel_center_has_cone_chart x)
  refine ⟨w,?_,?_⟩
  · simpa [w] using h₀
  · simpa [w,Ne.symm fourPanel_centers_distinct] using h₁

theorem positiveHalfCone_ne_negativeHalfCone : positiveHalfCone ≠ negativeHalfCone := by
  intro h
  have hm : ((0,1) : Plane) ∈ positiveHalfCone := by
    change (0:ℝ) ≤ 1
    norm_num
  rw [h] at hm
  change (1:ℝ) ≤ 0 at hm
  norm_num at hm

/-- Genuine compact connected counterexample to synchronization from
the global convex range and positively homogeneous centered cone
charts alone. It is not a symplectic toric counterexample. -/
theorem fourPanel_compactConnected_convexRange_unsynchronized :
    IsCompact fourPanelCarrier ∧ IsConnected fourPanelCarrier ∧ Convex ℝ (range f) ∧
      ∃ w : (x : X) → OriginalOrbitCenteredConeChart f x,
        f topCenter = f bottomCenter ∧ (w topCenter).cone ≠ (w bottomCenter).cone := by
  obtain ⟨w,hup,hdown⟩ := exists_fourPanel_unsynchronized_chart_family
  refine ⟨fourPanelCarrier_compact,fourPanelCarrier_connected,?_,w,rfl,?_⟩
  · rw [fourPanelProjection_range]
    exact square_convex
  · rw [hup,hdown]
    exact positiveHalfCone_ne_negativeHalfCone

#print axioms fourPanel_center_projections
#print axioms fourPanel_centers_distinct
#print axioms exists_topCenter_chart
#print axioms exists_bottomCenter_chart
#print axioms exists_fourPanel_unsynchronized_chart_family
#print axioms positiveHalfCone_ne_negativeHalfCone
#print axioms fourPanel_compactConnected_convexRange_unsynchronized
end CannasHarness.Chapter28CenteredConeFourPanelCounterexample
