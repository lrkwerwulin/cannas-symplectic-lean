import CannasHarness.CannasSix.Ch18.ThreeEscapingColours

/-! The twice-punctured plane at the explicit off-axis points
(1,1), (-1,-1) has three escaping colours. The separating barrier
is the compact union of two spheres in the max norm. The two
puncture ends escape compact sets by approaching the missing points;
the outside colour escapes by going to infinity along an axis. -/

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1500000

noncomputable section
open Set Filter Function Metric Topology
open scoped Topology
namespace CannasHarness.Smooth.Ch18PuncturedPlane

open Ch18EndObstruction

local instance : TopologicalSpace (Fin 3) := ⊥

abbrev Plane := ℝ × ℝ
def holePlus : Plane := (1,1)
def holeMinus : Plane := (-1,-1)
def holes : Set Plane := {holePlus,holeMinus}
abbrev UnpuncturedPoints := (holesᶜ : Set Plane)

private theorem holes_distance : dist holePlus holeMinus = 2 := by
  norm_num [holePlus,holeMinus,Prod.dist_eq,Real.dist_eq]

private def C : Set Plane := sphere holePlus (1/2) ∪ sphere holeMinus (1/2)
private def B : Set UnpuncturedPoints := (Subtype.val : UnpuncturedPoints → Plane) ⁻¹' C

private theorem barrier_avoids_holes : C ⊆ holesᶜ := by
  intro x hx hh
  have hh' : x = holePlus ∨ x = holeMinus := by simpa only [holes,mem_insert_iff,mem_singleton_iff] using hh
  rcases hh' with rfl|rfl
  · rcases hx with hp|hm
    · have h := Metric.mem_sphere.mp hp
      norm_num at h
    · have h := Metric.mem_sphere.mp hm
      rw [holes_distance] at h
      norm_num at h
  · rcases hx with hp|hm
    · have h := Metric.mem_sphere.mp hp
      rw [dist_comm,holes_distance] at h
      norm_num at h
    · have h := Metric.mem_sphere.mp hm
      norm_num at h

private theorem compact_barrier : IsCompact B := by
  change IsCompact ((Subtype.val : UnpuncturedPoints → Plane) ⁻¹' C)
  apply (Topology.IsEmbedding.subtypeVal.isInducing.isCompact_preimage'
    ((isCompact_sphere _ _).union (isCompact_sphere _ _)))
  rw [Subtype.range_val]
  exact barrier_avoids_holes

private theorem outside_barrier
    (q : UnpuncturedPoints) (ha : dist q.val holePlus ≠ 1/2)
    (hb : dist q.val holeMinus ≠ 1/2) : q ∈ (Bᶜ : Set UnpuncturedPoints) := by
  rintro (h|h)
  · exact ha (Metric.mem_sphere.mp h)
  · exact hb (Metric.mem_sphere.mp h)

private def colour (q : (Bᶜ : Set UnpuncturedPoints)) : Fin 3 :=
  if dist q.val.val holePlus < 1/2 then 0
  else if dist q.val.val holeMinus < 1/2 then 1 else 2

private theorem colour_continuous : Continuous colour := by
  apply continuous_iff_continuousAt.mpr
  intro q
  let p : (Bᶜ : Set UnpuncturedPoints) → Plane := fun y => y.val.val
  have hp : Continuous p := continuous_subtype_val.comp continuous_subtype_val
  let A := fun y => dist (p y) holePlus
  let D := fun y => dist (p y) holeMinus
  have hA : Continuous A := hp.dist continuous_const
  have hD : Continuous D := hp.dist continuous_const
  have hAne : A q ≠ 1/2 := fun h => q.property (Or.inl (Metric.mem_sphere.mpr h))
  have hDne : D q ≠ 1/2 := fun h => q.property (Or.inr (Metric.mem_sphere.mpr h))
  by_cases ha : A q < 1/2
  · have hn : ∀ᶠ y in 𝓝 q, A y < 1/2 := hA.continuousAt.preimage_mem_nhds (Iio_mem_nhds ha)
    have hc : ContinuousAt (fun _ : (Bᶜ : Set UnpuncturedPoints) => (0 : Fin 3)) q :=
      continuousAt_const
    apply hc.congr_of_eventuallyEq
    filter_upwards [hn] with y hy
    exact if_pos hy
  · have ha' : 1/2 < A q := lt_of_le_of_ne (le_of_not_gt ha) (Ne.symm hAne)
    have hna : ∀ᶠ y in 𝓝 q, 1/2 < A y := hA.continuousAt.preimage_mem_nhds (Ioi_mem_nhds ha')
    by_cases hb : D q < 1/2
    · have hnb : ∀ᶠ y in 𝓝 q, D y < 1/2 := hD.continuousAt.preimage_mem_nhds (Iio_mem_nhds hb)
      have hc : ContinuousAt (fun _ : (Bᶜ : Set UnpuncturedPoints) => (1 : Fin 3)) q :=
        continuousAt_const
      apply hc.congr_of_eventuallyEq
      filter_upwards [hna,hnb] with y hy hz
      exact (if_neg (not_lt_of_ge hy.le)).trans (if_pos hz)
    · have hb' : 1/2 < D q := lt_of_le_of_ne (le_of_not_gt hb) (Ne.symm hDne)
      have hnb : ∀ᶠ y in 𝓝 q, 1/2 < D y := hD.continuousAt.preimage_mem_nhds (Ioi_mem_nhds hb')
      have hc : ContinuousAt (fun _ : (Bᶜ : Set UnpuncturedPoints) => (2 : Fin 3)) q :=
        continuousAt_const
      apply hc.congr_of_eventuallyEq
      filter_upwards [hna,hnb] with y hy hz
      exact (if_neg (not_lt_of_ge hy.le)).trans (if_neg (not_lt_of_ge hz.le))

private theorem escape_puncture (L : Set UnpuncturedPoints) (hL : IsCompact L)
    (a b : Plane) (ha : a ∈ holes) (hch : ∀ z ∈ holes, z = a ∨ z = b) (hd : dist a b = 2) :
    ∃ q : UnpuncturedPoints, q ∉ L ∧ dist q.val a < 1/2 ∧ 1/2 < dist q.val b := by
  let V := (Subtype.val : UnpuncturedPoints → Plane) '' L
  have hV : IsClosed V := (hL.image continuous_subtype_val).isClosed
  have haV : a ∉ V := by
    rintro ⟨x,_,h⟩
    exact x.property (h.symm ▸ ha)
  obtain ⟨r,hr,hrsub⟩ := Metric.mem_nhds_iff.mp (hV.isOpen_compl.mem_nhds haV)
  let d := min (r/2) (1/4)
  have hd₀ : 0 < d := lt_min (half_pos hr) (by norm_num)
  have hdr : d < r := (min_le_left _ _).trans_lt (half_lt_self hr)
  have hds : d < 1/2 := (min_le_right _ _).trans_lt (by norm_num)
  let x : Plane := (a.1+d,a.2)
  have hxa : dist x a = d := by
    rw [Prod.dist_eq]
    change max (dist (a.1+d) a.1) (dist a.2 a.2) = d
    rw [Real.dist_eq,add_sub_cancel_left,abs_of_pos hd₀,dist_self,max_eq_left hd₀.le]
  have hxb : 1/2 < dist x b := by
    have h := dist_triangle a x b
    rw [dist_comm a x,hxa,hd] at h
    linarith
  have hxU : x ∈ (holesᶜ : Set Plane) := by
    intro h
    rcases hch x h with h | h
    · rw [h,dist_self] at hxa
      linarith
    · rw [h,dist_self] at hxb
      norm_num at hxb
  have hxV : x ∉ V := hrsub (Metric.mem_ball.mpr (hxa.symm ▸ hdr))
  exact ⟨⟨x,hxU⟩,fun h => hxV ⟨⟨x,hxU⟩,h,rfl⟩,hxa.symm ▸ hds,hxb⟩

private theorem axis_far_from_holes (s : ℝ) :
    (1/2 : ℝ) < dist (s,0) holePlus ∧ (1/2 : ℝ) < dist (s,0) holeMinus := by
  constructor
  · rw [Prod.dist_eq]
    exact (by norm_num [holePlus,Real.dist_eq] : (1/2 : ℝ) < dist (0 : ℝ) holePlus.2).trans_le (le_max_right _ _)
  · rw [Prod.dist_eq]
    exact (by norm_num [holeMinus,Real.dist_eq] : (1/2 : ℝ) < dist (0 : ℝ) holeMinus.2).trans_le (le_max_right _ _)

private theorem escape_axis (L : Set UnpuncturedPoints) (hL : IsCompact L) :
    ∃ q : UnpuncturedPoints, q ∉ L ∧ 1/2 < dist q.val holePlus ∧ 1/2 < dist q.val holeMinus := by
  let V := (Subtype.val : UnpuncturedPoints → Plane) '' L
  obtain ⟨r,hr,hR⟩ := (hL.image continuous_subtype_val).isBounded.subset_ball_lt 0
    ((0 : ℝ),(0 : ℝ))
  let q : Plane := (r+1,0)
  have hq := axis_far_from_holes (r+1)
  have hqu : q ∈ (holesᶜ : Set Plane) := by
    intro h
    have he : q = holePlus ∨ q = holeMinus := by simpa only [holes,mem_insert_iff,mem_singleton_iff] using h
    rcases he with he|he
    · have hb : (1/2 : ℝ) < dist q holePlus := hq.1
      rw [he,dist_self] at hb
      norm_num at hb
    · have hb : (1/2 : ℝ) < dist q holeMinus := hq.2
      rw [he,dist_self] at hb
      norm_num at hb
  refine ⟨⟨q,hqu⟩,?_,hq.1,hq.2⟩
  intro h
  have H : q ∈ ball ((0 : ℝ),(0 : ℝ)) r := hR ⟨⟨q,hqu⟩,h,rfl⟩
  have H' : r+1 < r := by
    have hD : dist (r+1) (0 : ℝ) = r+1 := by rw [Real.dist_eq,sub_zero,abs_of_pos (by linarith)]
    have hqD : r+1 ≤ dist q ((0 : ℝ),(0 : ℝ)) := by
      rw [Prod.dist_eq]
      exact hD.symm.trans_le (le_max_left _ _)
    exact hqD.trans_lt (Metric.mem_ball.mp H)
  linarith

/-- The explicit twice-punctured plane has three distinct escaping
colours, so the homogeneous-space conclusion is already false before
asking that its global coordinates follow the Hamiltonian trajectories. -/
theorem twice_punctured_plane_three_escaping_colours : ThreeEscapingColours UnpuncturedPoints := by
  refine ⟨B,compact_barrier,colour,colour_continuous,?_⟩
  intro L hL i
  fin_cases i
  · have ha : holePlus ∈ holes := by exact Or.inl rfl
    have choiceP (x : Plane) (hx : x ∈ holes) : x = holePlus ∨ x = holeMinus := by
      simpa only [holes,mem_insert_iff,mem_singleton_iff] using hx
    obtain ⟨q,hq,ha',hb'⟩ := escape_puncture L hL holePlus holeMinus ha choiceP holes_distance
    exact ⟨⟨q,outside_barrier q ha'.ne hb'.ne.symm⟩,hq,if_pos ha'⟩
  · have hb : holeMinus ∈ holes := by exact Or.inr rfl
    have choiceM (x : Plane) (hx : x ∈ holes) : x = holeMinus ∨ x = holePlus := by
      have h : x = holePlus ∨ x = holeMinus := by simpa only [holes,mem_insert_iff,mem_singleton_iff] using hx
      exact h.symm
    obtain ⟨q,hq,hb',ha'⟩ := escape_puncture L hL holeMinus holePlus hb choiceM (by rw [dist_comm,holes_distance])
    exact ⟨⟨q,outside_barrier q ha'.ne.symm hb'.ne⟩,hq,
      (if_neg (not_lt_of_ge ha'.le)).trans (if_pos hb')⟩
  · obtain ⟨q,hq,ha,hb⟩ := escape_axis L hL
    exact ⟨⟨q,outside_barrier q ha.ne.symm hb.ne.symm⟩,hq,
      (if_neg (not_lt_of_ge ha.le)).trans (if_neg (not_lt_of_ge hb.le))⟩

end CannasHarness.Smooth.Ch18PuncturedPlane
