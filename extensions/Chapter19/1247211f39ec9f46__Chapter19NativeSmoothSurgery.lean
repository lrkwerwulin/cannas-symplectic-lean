import CannasHarness.Chapter19ActualChartEndcapSurgery
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 12000000
noncomputable section
open Set Filter Topology Bundle MeasureTheory
open scoped ContDiff Manifold Interval
namespace CannasHarness.Variation.Ch19NativeSmoothSurgery
open Ch19ActualEndpointChartWindows Ch19ActualChartEndcapSurgery
variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace M] [ChartedSpace E M]
local notation "I" => 𝓘(ℝ, E)
local notation "R" => 𝓘(ℝ, ℝ)

/-- Two genuine disjoint endpoint-chart windows; existence below is
DERIVED from the actual original curves, not a smooth-pasting premise. -/
structure SurgeryWindows (γ η : ℝ → M) (c d : ℝ) where
  left_width : ℝ
  left_pos : 0 < left_width
  left_small : 4 * left_width < d - c
  right_width : ℝ
  right_pos : 0 < right_width
  right_small : 4 * right_width < d - c
  left_window : ChartWindow (E := E) γ η (γ c) c (c + left_width)
  right_window : ChartWindow (E := E) γ η (γ d) (d - right_width) d

variable {γ η : ℝ → M} {c d : ℝ}

def leftSeam (W : SurgeryWindows (E := E) γ η c d) : ℝ := c + W.left_width / 4
def rightSeam (W : SurgeryWindows (E := E) γ η c d) : ℝ := d - W.right_width / 4
def surgeryScale (W : SurgeryWindows (E := E) γ η c d) : ℝ := min (W.left_width / 12) (W.right_width / 12)

theorem seams_order (W : SurgeryWindows (E := E) γ η c d) :
    c < leftSeam W ∧ leftSeam W < rightSeam W ∧ rightSeam W < d ∧
      leftSeam W < c + W.left_width ∧ d - W.right_width < rightSeam W := by
  dsimp [leftSeam, rightSeam]
  constructor
  · linarith [W.left_pos]
  constructor
  · linarith [W.left_small, W.right_small, W.left_pos, W.right_pos]
  constructor
  · linarith [W.right_pos]
  constructor <;> linarith [W.left_pos, W.right_pos]

theorem surgeryScale_pos (W : SurgeryWindows (E := E) γ η c d) : 0 < surgeryScale W :=
  lt_min (by linarith [W.left_pos]) (by linarith [W.right_pos])

def beforeLeft (W : SurgeryWindows (E := E) γ η c d) (ε t : ℝ) : M :=
  if t < c then γ t else leftPatch W.left_window ε t

def afterRight (W : SurgeryWindows (E := E) γ η c d) (ε t : ℝ) : M :=
  if d < t then γ t else rightPatch W.right_window ε t

/-- The actual total manifold-valued substituted competitor. No curve
extension, abstract smooth concatenation, or chart inverse outside its
proved local time window is used by the verified properties below. -/
def surgery (W : SurgeryWindows (E := E) γ η c d) (ε t : ℝ) : M :=
  if t < leftSeam W then beforeLeft W ε t else if rightSeam W < t then afterRight W ε t else η t

theorem surgery_eq_gamma_left (W : SurgeryWindows (E := E) γ η c d) (ε t : ℝ) (hε : 0 < ε) (ht : t ≤ c) :
    surgery W ε t = γ t := by
  have hl : t < leftSeam W := lt_of_le_of_lt ht (seams_order W).1
  rw [surgery, if_pos hl, beforeLeft]
  by_cases htc : t < c
  · rw [if_pos htc]
  · rw [if_neg htc]
    have heq : t = c := le_antisymm ht (le_of_not_gt htc)
    subst t
    exact leftPatch_eq_gamma W.left_window ε c hε ⟨le_rfl, by linarith [W.left_pos]⟩ (by linarith)

theorem surgery_eq_gamma_right (W : SurgeryWindows (E := E) γ η c d) (ε t : ℝ) (hε : 0 < ε) (ht : d ≤ t) :
    surgery W ε t = γ t := by
  have hr : rightSeam W < t := lt_of_lt_of_le (seams_order W).2.2.1 ht
  have hl : ¬ t < leftSeam W := not_lt_of_ge ((seams_order W).2.1.le.trans hr.le)
  rw [surgery, if_neg hl, if_pos hr, afterRight]
  by_cases hdt : d < t
  · rw [if_pos hdt]
  · rw [if_neg hdt]
    have heq : t = d := le_antisymm (le_of_not_gt hdt) ht
    subst t
    exact rightPatch_eq_gamma W.right_window ε d hε ⟨by linarith [W.right_pos], le_rfl⟩ (by linarith)

theorem surgery_eventually_gamma_at_left (W : SurgeryWindows (E := E) γ η c d) (ε : ℝ) (hε : 0 < ε) :
    surgery W ε =ᶠ[𝓝 c] γ := by
  filter_upwards [gt_mem_nhds (seams_order W).1, gt_mem_nhds (show c < c + ε by linarith)] with t htL htE
  rw [surgery, if_pos htL, beforeLeft]
  by_cases htc : t < c
  · rw [if_pos htc]
  · rw [if_neg htc]
    exact leftPatch_eq_gamma W.left_window ε t hε
      ⟨le_of_not_gt htc, htL.le.trans (seams_order W).2.2.2.1.le⟩ htE.le

theorem surgery_eventually_gamma_at_right (W : SurgeryWindows (E := E) γ η c d) (ε : ℝ) (hε : 0 < ε) :
    surgery W ε =ᶠ[𝓝 d] γ := by
  filter_upwards [lt_mem_nhds (seams_order W).2.2.1, lt_mem_nhds (show d - ε < d by linarith)] with t htR htE
  have htL : ¬ t < leftSeam W := not_lt_of_ge ((seams_order W).2.1.le.trans htR.le)
  rw [surgery, if_neg htL, if_pos htR, afterRight]
  by_cases hdt : d < t
  · rw [if_pos hdt]
  · rw [if_neg hdt]
    exact rightPatch_eq_gamma W.right_window ε t hε
      ⟨(seams_order W).2.2.2.2.le.trans htR.le, le_of_not_gt hdt⟩ htE.le

theorem surgery_eventually_gamma_left (W : SurgeryWindows (E := E) γ η c d) (ε t : ℝ) (hε : 0 < ε) (ht : t ≤ c) :
    surgery W ε =ᶠ[𝓝 t] γ := by
  by_cases htc : t < c
  · filter_upwards [gt_mem_nhds htc] with x hx
    exact surgery_eq_gamma_left W ε x hε hx.le
  · have heq : t = c := le_antisymm ht (le_of_not_gt htc)
    subst t
    exact surgery_eventually_gamma_at_left W ε hε

theorem surgery_eventually_gamma_right (W : SurgeryWindows (E := E) γ η c d) (ε t : ℝ) (hε : 0 < ε) (ht : d ≤ t) :
    surgery W ε =ᶠ[𝓝 t] γ := by
  by_cases hdt : d < t
  · filter_upwards [lt_mem_nhds hdt] with x hx
    exact surgery_eq_gamma_right W ε x hε hx.le
  · have heq : t = d := le_antisymm (le_of_not_gt hdt) ht
    subst t
    exact surgery_eventually_gamma_at_right W ε hε

theorem surgery_eventually_leftPatch (W : SurgeryWindows (E := E) γ η c d) (ε t : ℝ)
    (ht : t ∈ Ioo c (leftSeam W)) : surgery W ε =ᶠ[𝓝 t] leftPatch W.left_window ε := by
  filter_upwards [Ioo_mem_nhds ht.1 ht.2] with x hx
  simp only [surgery, if_pos hx.2, beforeLeft, if_neg (not_lt_of_ge hx.1.le)]

theorem surgery_eventually_rightPatch (W : SurgeryWindows (E := E) γ η c d) (ε t : ℝ)
    (ht : t ∈ Ioo (rightSeam W) d) : surgery W ε =ᶠ[𝓝 t] rightPatch W.right_window ε := by
  filter_upwards [Ioo_mem_nhds ht.1 ht.2] with x hx
  have hl : ¬ x < leftSeam W := not_lt_of_ge ((seams_order W).2.1.le.trans hx.1.le)
  simp only [surgery, if_neg hl, if_pos hx.1, afterRight, if_neg (not_lt_of_ge hx.2.le)]

/-- The substituted path is EXACTLY eta except for the TWO shrinking
endpoint collars, even across the actual fixed chart-pasting seams. -/
theorem surgery_eq_eta_middle (W : SurgeryWindows (E := E) γ η c d) (ε t : ℝ) (hε : 0 < ε)
    (hsmall : ε < surgeryScale W) (hl : c + 2 * ε ≤ t) (hr : t ≤ d - 2 * ε) : surgery W ε t = η t := by
  have hL : ε < W.left_width / 12 := lt_of_lt_of_le hsmall (min_le_left _ _)
  have hR : ε < W.right_width / 12 := lt_of_lt_of_le hsmall (min_le_right _ _)
  by_cases htL : t < leftSeam W
  · have htc : ¬ t < c := by linarith
    rw [surgery, if_pos htL, beforeLeft, if_neg htc]
    apply leftPatch_eq_eta W.left_window ε t hε
    · simpa using hL
    · exact ⟨by linarith, htL.le.trans (seams_order W).2.2.2.1.le⟩
    · exact hl
    · dsimp [leftSeam] at htL
      linarith [W.left_pos]
  · by_cases htR : rightSeam W < t
    · have hdt : ¬ d < t := by linarith
      rw [surgery, if_neg htL, if_pos htR, afterRight, if_neg hdt]
      apply rightPatch_eq_eta W.right_window ε t hε
      · simpa using hR
      · exact ⟨(seams_order W).2.2.2.2.le.trans htR.le, by linarith⟩
      · dsimp [rightSeam] at htR
        linarith [W.right_pos]
      · exact hr
    · simp only [surgery, if_neg htL, if_neg htR]

theorem surgery_eventually_eta_middle (W : SurgeryWindows (E := E) γ η c d) (ε t : ℝ) (hε : 0 < ε)
    (hsmall : ε < surgeryScale W) (ht : t ∈ Ioo (c + 2 * ε) (d - 2 * ε)) :
    surgery W ε =ᶠ[𝓝 t] η := by
  filter_upwards [Ioo_mem_nhds ht.1 ht.2] with x hx
  exact surgery_eq_eta_middle W ε x hε hsmall hx.1.le hx.2.le

variable [IsManifold 𝓘(ℝ, E) ∞ M]

/-- Actual endpoint chart-window existence from the ORIGINAL smooth paths
and the two shared endpoint VALUES. No chart surgery premise is input. -/
theorem exists_actual_surgery_windows (γ η : ℝ → M) (c d : ℝ) (hcd : c < d)
    (hg : ContMDiffOn R I ∞ γ (Icc c d)) (he : ContMDiffOn R I ∞ η (Icc c d))
    (hc : η c = γ c) (hd : η d = γ d) : Nonempty (SurgeryWindows (E := E) γ η c d) := by
  obtain ⟨δL, hδL, hsmallL, ⟨WL⟩⟩ := exists_actual_left_chart_window γ η c d hcd hg he hc
  obtain ⟨δR, hδR, hsmallR, ⟨WR⟩⟩ := exists_actual_right_chart_window γ η c d hcd hg he hd
  exact ⟨⟨δL, hδL, hsmallL, δR, hδR, hsmallR, WL, WR⟩⟩

/-- The ACTUALLY CONSTRUCTED manifold-valued competitor is C-infinity on
the original OUTER closed interval. Smoothness at BOTH real endpoints
and BOTH chart-pasting seams is proved by genuine local equality, not
assumed from a piecewise path or equal endpoint derivatives. -/
theorem surgery_smoothOn_outer (W : SurgeryWindows (E := E) γ η c d) (ε a b : ℝ) (hε : 0 < ε)
    (hsmall : ε < surgeryScale W)
    (hg : ContMDiffOn R I ∞ γ (Icc a b)) (he : ContMDiffOn R I ∞ η (Icc c d)) :
    ContMDiffOn R I ∞ (surgery W ε) (Icc a b) := by
  intro t ht
  by_cases htc : t ≤ c
  · have hEq := surgery_eventually_gamma_left W ε t hε htc
    exact (hg t ht).congr_of_eventuallyEq (hEq.filter_mono nhdsWithin_le_nhds) hEq.eq_of_nhds
  · by_cases hdt : d ≤ t
    · have hEq := surgery_eventually_gamma_right W ε t hε hdt
      exact (hg t ht).congr_of_eventuallyEq (hEq.filter_mono nhdsWithin_le_nhds) hEq.eq_of_nhds
    · have hct : c < t := lt_of_not_ge htc
      have htd : t < d := lt_of_not_ge hdt
      by_cases htl : t < leftSeam W
      · have hI : t ∈ Ioo c (c + W.left_width) := ⟨hct, htl.trans (seams_order W).2.2.2.1⟩
        have hp := (leftPatch_smooth W.left_window ε hε).contMDiffAt (Icc_mem_nhds hI.1 hI.2)
        exact (hp.congr_of_eventuallyEq (surgery_eventually_leftPatch W ε t ⟨hct, htl⟩)).contMDiffWithinAt
      · by_cases htr : rightSeam W < t
        · have hI : t ∈ Ioo (d - W.right_width) d := ⟨(seams_order W).2.2.2.2.trans htr, htd⟩
          have hp := (rightPatch_smooth W.right_window ε hε).contMDiffAt (Icc_mem_nhds hI.1 hI.2)
          exact (hp.congr_of_eventuallyEq (surgery_eventually_rightPatch W ε t ⟨htr, htd⟩)).contMDiffWithinAt
        · have hL : ε < W.left_width / 12 := lt_of_lt_of_le hsmall (min_le_left _ _)
          have hR : ε < W.right_width / 12 := lt_of_lt_of_le hsmall (min_le_right _ _)
          have hmid : t ∈ Ioo (c + 2 * ε) (d - 2 * ε) := by
            dsimp [leftSeam] at htl
            dsimp [rightSeam] at htr
            constructor <;> linarith [W.left_pos, W.right_pos]
          have hp := he.contMDiffAt (Icc_mem_nhds hct htd)
          exact (hp.congr_of_eventuallyEq (surgery_eventually_eta_middle W ε t hε hsmall hmid)).contMDiffWithinAt

#print axioms surgery_eq_gamma_left
#print axioms surgery_eq_gamma_right
#print axioms surgery_eventually_gamma_at_left
#print axioms surgery_eventually_gamma_at_right
#print axioms surgery_eq_eta_middle
#print axioms exists_actual_surgery_windows
#print axioms surgery_smoothOn_outer
end CannasHarness.Variation.Ch19NativeSmoothSurgery
