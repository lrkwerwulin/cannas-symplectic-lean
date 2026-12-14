import CannasHarness.Chapter28CenteredConeFourPanelGeometry
import CannasHarness.Chapter28FiniteGraphPanelLocalChart

set_option autoImplicit false
set_option quotPrecheck false
set_option warningAsError true
set_option maxHeartbeats 1250000
noncomputable section

open Set Function Topology
namespace CannasHarness.Chapter28CenteredConeFourPanelActualSpace
open CannasHarness.Chapter28CenteredConeFourPanelGeometry
open CannasHarness.Chapter28FiniteGraphPanelLocalChart

def leftGap (s : ℝ) : ℝ := max 0 (s+1/2)
def rightGap (s : ℝ) : ℝ := max 0 (1/2-s)

def panelHeight : Panel → Plane → ℝ
  | .top, _ => 0
  | .lowerBand, p => leftGap p.1
  | .upperBand, p => leftGap p.1 + rightGap p.1
  | .bottom, p => leftGap p.1 + rightGap p.1 + leftGap p.1

def fourPanelCarrier : Set (Plane × ℝ) :=
  graphPanelCarrier panelBase panelHeight

abbrev FourPanelSpace := ↥fourPanelCarrier

abbrev fourPanelProjection : FourPanelSpace → Plane :=
  graphPanelProjection panelBase panelHeight

local notation "X" => FourPanelSpace
local notation "f" => fourPanelProjection
local notation "Gₚ" => graphPanel panelBase panelHeight

theorem leftGap_eq_zero_iff (s : ℝ) : leftGap s = 0 ↔ s ≤ -(1/2) := by
  constructor
  · intro h
    have hle := le_max_right (0:ℝ) (s+1/2)
    change s+1/2 ≤ leftGap s at hle
    rw [h] at hle
    linarith
  · intro h
    exact max_eq_left (by linarith)

theorem rightGap_eq_zero_iff (s : ℝ) : rightGap s = 0 ↔ 1/2 ≤ s := by
  constructor
  · intro h
    have hle := le_max_right (0:ℝ) (1/2-s)
    change 1/2-s ≤ rightGap s at hle
    rw [h] at hle
    linarith
  · intro h
    exact max_eq_left (by linarith)

theorem leftGap_nonneg (s : ℝ) : 0 ≤ leftGap s := le_max_left _ _

theorem gap_sum_positive (s : ℝ) : 0 < leftGap s + rightGap s := by
  have hl : s+1/2 ≤ leftGap s := le_max_right _ _
  have hr : 1/2-s ≤ rightGap s := le_max_right _ _
  linarith

theorem panelHeight_continuous (i : Panel) : Continuous (panelHeight i) := by
  have hl : Continuous (fun p : Plane => leftGap p.1) :=
    continuous_const.max (continuous_fst.add continuous_const)
  have hr : Continuous (fun p : Plane => rightGap p.1) :=
    continuous_const.max (continuous_const.sub continuous_fst)
  cases i
  · exact continuous_const
  · exact hl
  · exact hl.add hr
  · exact (hl.add hr).add hl

theorem fourPanelCarrier_compact : IsCompact fourPanelCarrier :=
  graphPanelCarrier_compact panelBase panelHeight panelBase_compact panelHeight_continuous

theorem fourPanelProjection_range : range f = square :=
  (graphPanelProjection_range panelBase panelHeight).trans panelBase_union_eq_square

theorem graphPanel_mem_exact (p : Plane × ℝ) (i : Panel) :
    p ∈ Gₚ i ↔ p.1 ∈ panelBase i ∧ p.2 = panelHeight i p.1 := by
  constructor
  · rintro ⟨q,hq,rfl⟩
    exact ⟨hq,rfl⟩
  · intro h
    exact ⟨p.1,h.1,Prod.ext rfl h.2.symm⟩

private theorem graphConnected (i : Panel) : IsConnected (Gₚ i) :=
  (panelBase_connected i).image _ (continuous_id.prodMk (panelHeight_continuous i)).continuousOn

private theorem seamLeft_mem (i : Panel) : ((-1,0) : Plane) ∈ panelBase i := by
  rw [panelBase_eq_tileUnion]
  refine mem_iUnion.mpr ⟨.left,?_⟩
  cases i <;> norm_num [tileRectangle,tileBox,rectangle]

private theorem seamRight_mem (i : Panel) : ((1,0) : Plane) ∈ panelBase i := by
  rw [panelBase_eq_tileUnion]
  refine mem_iUnion.mpr ⟨.right,?_⟩
  cases i <;> norm_num [tileRectangle,tileBox,rectangle]

theorem fourPanelCarrier_connected : IsConnected fourPanelCarrier := by
  have hL : leftGap (-1) = 0 := (leftGap_eq_zero_iff _).mpr (by norm_num)
  have hR : rightGap 1 = 0 := (rightGap_eq_zero_iff _).mpr (by norm_num)
  have h₀ : (Gₚ .top ∩ Gₚ .lowerBand).Nonempty :=
    ⟨((-1,0),0),(graphPanel_mem_exact _ _).mpr ⟨seamLeft_mem .top,rfl⟩,
      (graphPanel_mem_exact _ _).mpr ⟨seamLeft_mem .lowerBand,hL.symm⟩⟩
  have h₁ : (((Gₚ .top ∪ Gₚ .lowerBand) ∩ Gₚ .upperBand)).Nonempty :=
    ⟨((1,0),leftGap 1),Or.inr ((graphPanel_mem_exact _ _).mpr ⟨seamRight_mem .lowerBand,rfl⟩),
      (graphPanel_mem_exact _ _).mpr ⟨seamRight_mem .upperBand,by simp [panelHeight,hR]⟩⟩
  have h₂ : ((((Gₚ .top ∪ Gₚ .lowerBand) ∪ Gₚ .upperBand) ∩ Gₚ .bottom)).Nonempty :=
    ⟨((-1,0),leftGap (-1)+rightGap (-1)),
      Or.inr ((graphPanel_mem_exact _ _).mpr ⟨seamLeft_mem .upperBand,rfl⟩),
      (graphPanel_mem_exact _ _).mpr ⟨seamLeft_mem .bottom,by simp [panelHeight,hL]⟩⟩
  have he : fourPanelCarrier = ((Gₚ .top ∪ Gₚ .lowerBand) ∪ Gₚ .upperBand) ∪ Gₚ .bottom := by
    ext z
    change z ∈ (⋃ i : Panel, Gₚ i) ↔ _
    rw [mem_iUnion]
    constructor
    · rintro ⟨i,hi⟩
      cases i with
      | top => exact Or.inl (Or.inl (Or.inl hi))
      | lowerBand => exact Or.inl (Or.inl (Or.inr hi))
      | upperBand => exact Or.inl (Or.inr hi)
      | bottom => exact Or.inr hi
    · rintro (((h | h) | h) | h)
      · exact ⟨.top,h⟩
      · exact ⟨.lowerBand,h⟩
      · exact ⟨.upperBand,h⟩
      · exact ⟨.bottom,h⟩
  rw [he]
  exact IsConnected.union h₂ (IsConnected.union h₁
    (IsConnected.union h₀ (graphConnected .top) (graphConnected .lowerBand))
    (graphConnected .upperBand)) (graphConnected .bottom)

private theorem x_abs_lt_of_dist_lt {p q : Plane} (h : dist q p < 1) : |q.1-p.1| < 1 := by
  rw [Prod.dist_eq] at h
  rw [← Real.dist_eq]
  exact (le_max_left _ _).trans_lt h

private theorem leftGap_preserved {p q : Plane} (hp : leftGap p.1 = 0)
    (h : dist q p < 1) (hq : q.1 ≤ -(1/2) ∨ 1/2 ≤ q.1) : leftGap q.1 = 0 := by
  have hpl := (leftGap_eq_zero_iff _).mp hp
  have hpos := (abs_lt.mp (x_abs_lt_of_dist_lt h)).2
  rcases hq with hq | hq
  · exact (leftGap_eq_zero_iff _).mpr hq
  · linarith

private theorem rightGap_preserved {p q : Plane} (hp : rightGap p.1 = 0)
    (h : dist q p < 1) (hq : q.1 ≤ -(1/2) ∨ 1/2 ≤ q.1) : rightGap q.1 = 0 := by
  have hpr := (rightGap_eq_zero_iff _).mp hp
  have hneg := (abs_lt.mp (x_abs_lt_of_dist_lt h)).1
  rcases hq with hq | hq
  · linarith
  · exact (rightGap_eq_zero_iff _).mpr hq

private theorem top_lower_height_preserved {p q : Plane}
    (h : panelHeight .top p = panelHeight .lowerBand p)
    (hqt : q ∈ panelBase .top) (hql : q ∈ panelBase .lowerBand) (hd : dist q p < 1) :
    panelHeight .top q = panelHeight .lowerBand q := by
  have hp : leftGap p.1 = 0 := h.symm
  have hy : q.2 = 0 := le_antisymm (lowerBand_subset_lower hql).2.2 hqt.2.1
  exact (leftGap_preserved hp hd (lowerBand_axis hql hy)).symm

private theorem lower_upper_height_preserved {p q : Plane}
    (h : panelHeight .lowerBand p = panelHeight .upperBand p)
    (hql : q ∈ panelBase .lowerBand) (hqu : q ∈ panelBase .upperBand) (hd : dist q p < 1) :
    panelHeight .lowerBand q = panelHeight .upperBand q := by
  have hp : rightGap p.1 = 0 := by
    change leftGap p.1 = leftGap p.1+rightGap p.1 at h
    linarith
  have hy : q.2 = 0 := le_antisymm (lowerBand_subset_lower hql).2.2 (upperBand_subset_upper hqu).2.1
  have hq := rightGap_preserved hp hd (lowerBand_axis hql hy)
  simp [panelHeight,hq]

private theorem upper_bottom_height_preserved {p q : Plane}
    (h : panelHeight .upperBand p = panelHeight .bottom p)
    (hqu : q ∈ panelBase .upperBand) (hqb : q ∈ panelBase .bottom) (hd : dist q p < 1) :
    panelHeight .upperBand q = panelHeight .bottom q := by
  have hp : leftGap p.1 = 0 := by
    change leftGap p.1+rightGap p.1 = leftGap p.1+rightGap p.1+leftGap p.1 at h
    linarith
  have hy : q.2 = 0 := le_antisymm hqb.2.2 (upperBand_subset_upper hqu).2.1
  have hq := leftGap_preserved hp hd (upperBand_axis hqu hy)
  simp [panelHeight,hq]

/-- If two panel graphs actually meet over p, then over any nearby
point lying in both base pieces they agree. Nonadjacent panels
are strictly separated in height. -/
theorem activePanelHeights_agree_near {i j : Panel} {p q : Plane}
    (he : panelHeight i p = panelHeight j p)
    (hqi : q ∈ panelBase i) (hqj : q ∈ panelBase j) (hd : dist q p < 1) :
    panelHeight i q = panelHeight j q := by
  cases i <;> cases j <;> try rfl
  all_goals
    first
    | exact top_lower_height_preserved he hqi hqj hd
    | exact (top_lower_height_preserved he.symm hqj hqi hd).symm
    | exact lower_upper_height_preserved he hqi hqj hd
    | exact (lower_upper_height_preserved he.symm hqj hqi hd).symm
    | exact upper_bottom_height_preserved he hqi hqj hd
    | exact (upper_bottom_height_preserved he.symm hqj hqi hd).symm
    | exfalso
      simp only [panelHeight] at he
      linarith [gap_sum_positive p.1,leftGap_nonneg p.1]

theorem fourPanelProjection_locally_injOn (x : X) :
    ∃ U : Set X, IsOpen U ∧ x ∈ U ∧ InjOn f U := by
  let K : Set X := ⋃ i : {i : Panel // x.val ∉ Gₚ i}, (Subtype.val : X → Plane × ℝ) ⁻¹' Gₚ i.val
  have hK : IsClosed K := isClosed_iUnion_of_finite fun i =>
    ((panelBase_compact i.val).image (continuous_id.prodMk (panelHeight_continuous i.val))).isClosed.preimage
      continuous_subtype_val
  let U := Kᶜ ∩ f ⁻¹' Metric.ball (f x) 1
  have hU : IsOpen U := hK.isOpen_compl.inter
    (Metric.isOpen_ball.preimage (graphPanelProjection_continuous panelBase panelHeight))
  have hxK : x ∉ K := by
    intro h
    obtain ⟨i,hi⟩ := mem_iUnion.mp h
    exact i.property hi
  refine ⟨U,hU,⟨hxK,Metric.mem_ball_self zero_lt_one⟩,?_⟩
  have hb (y : X) (hy : y ∈ U) (i : Panel) (hi : y.val ∈ Gₚ i) : x.val ∈ Gₚ i := by
    by_contra hx
    exact hy.1 (mem_iUnion.mpr ⟨⟨i,hx⟩,hi⟩)
  intro y hy z hz he
  obtain ⟨i,hi⟩ := mem_iUnion.mp y.property
  obtain ⟨j,hj⟩ := mem_iUnion.mp z.property
  have hxi := (graphPanel_mem_exact _ _).mp (hb y hy i hi)
  have hxj := (graphPanel_mem_exact _ _).mp (hb z hz j hj)
  have hyi := (graphPanel_mem_exact _ _).mp hi
  have hzj := (graphPanel_mem_exact _ _).mp hj
  have hqj : f y ∈ panelBase j := by rw [he]; exact hzj.1
  have hH : panelHeight i (f y) = panelHeight j (f y) :=
    activePanelHeights_agree_near (hxi.2.symm.trans hxj.2) hyi.1 hqj (Metric.mem_ball.mp hy.2)
  exact Subtype.ext (Prod.ext he (hyi.2.trans (hH.trans ((congrArg (panelHeight j) he).trans hzj.2.symm))))

#print axioms leftGap_eq_zero_iff
#print axioms rightGap_eq_zero_iff
#print axioms panelHeight_continuous
#print axioms fourPanelCarrier_compact
#print axioms fourPanelProjection_range
#print axioms fourPanelCarrier_connected
#print axioms activePanelHeights_agree_near
#print axioms fourPanelProjection_locally_injOn
end CannasHarness.Chapter28CenteredConeFourPanelActualSpace
