import CannasHarness.CannasSix.Ch19.SmoothArcSplice
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Tactic.Linarith

/-! # Endpoint collars for the actual Riemannian variational problem

Choose charts at the true endpoints of any continuous curve. Smooth
cutoffs support the entire variation strictly before (or after) its
seam, so the splice agrees with the original curve near the seam.
No assumption of a flat constant germ is imposed on that curve. -/

set_option autoImplicit false
noncomputable section
open scoped ContDiff Manifold Topology
open Set Filter
open CannasHarness.Variation.Ch19CornerRounding

namespace CannasHarness.Smooth.Ch04EndpointCollars

/-- Initial endpoint weight: one at a, and zero on the right half. -/
def fade (a b t : ℝ) : ℝ :=
  1 - Real.smoothTransition (2 * (t - a) / (b - a))

/-- Terminal endpoint weight, reflected across the midpoint. -/
def rise (a b t : ℝ) : ℝ := fade a b (a + b - t)

theorem fade_smooth (a b : ℝ) : ContDiff ℝ ∞ (fade a b) := by
  have hLin : ContDiff ℝ ∞ (fun t : ℝ ↦ 2 * (t - a)) :=
    (contDiff_const (c := (2 : ℝ))).mul (contDiff_id.sub contDiff_const)
  exact contDiff_const.sub (Real.smoothTransition.contDiff.comp (hLin.div_const (b - a)))

theorem rise_smooth (a b : ℝ) : ContDiff ℝ ∞ (rise a b) :=
  (fade_smooth a b).comp (contDiff_const.sub contDiff_id)

theorem fade_at_left (a b : ℝ) : fade a b a = 1 := by
  simp only [fade,sub_self,mul_zero,zero_div,
    Real.smoothTransition.zero_of_nonpos le_rfl,sub_zero]

theorem fade_zero_of_midpoint_le {a b t : ℝ} (hab : a < b) (ht : (a + b) / 2 ≤ t) :
    fade a b t = 0 := by
  have harg : 1 ≤ 2 * (t - a) / (b - a) :=
    (le_div_iff₀ (sub_pos.mpr hab)).mpr (by linarith)
  simp only [fade,Real.smoothTransition.one_of_one_le harg,sub_self]

theorem rise_at_right (a b : ℝ) : rise a b b = 1 := by
  simp only [rise,add_sub_cancel_right,fade_at_left]

theorem rise_zero_of_le_midpoint {a b t : ℝ} (hab : a < b) (ht : t ≤ (a + b) / 2) :
    rise a b t = 0 :=
  fade_zero_of_midpoint_le hab (by linarith)

section Charts

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace M] [ChartedSpace E M]

local notation "J" => Icc (0 : ℝ) 1
local notation "IBase" => 𝓘(ℝ, E)
local notation "IReal" => 𝓘(ℝ, ℝ)

omit [NormedSpace ℝ E] in
theorem exists_initial_chart_collar (gamma : ℝ → M) (h : ContinuousOn gamma J) :
    ∃ b : ℝ, 0 < b ∧ b < 1 ∧
      MapsTo gamma (Icc 0 b) (chartAt E (gamma 0)).source := by
  let e := chartAt E (gamma 0)
  have h0 : (0 : ℝ) ∈ J := ⟨le_rfl,zero_le_one⟩
  have hN : gamma ⁻¹' e.source ∈ 𝓝[J] (0 : ℝ) :=
    (h 0 h0).preimage_mem_nhdsWithin (e.open_source.mem_nhds (mem_chart_source E (gamma 0)))
  obtain ⟨eps,heps,hSub⟩ := Metric.mem_nhdsWithin_iff.mp hN
  let b := min (eps / 2) (1 / 2)
  have hb0 : 0 < b := lt_min (by linarith) (by norm_num)
  have hble : b ≤ (1 / 2 : ℝ) := min_le_right _ _
  have hb1 : b < 1 := by linarith
  refine ⟨b,hb0,hb1,?_⟩
  intro t ht
  have hbt : b ≤ eps / 2 := min_le_left _ _
  refine hSub ⟨?_,⟨ht.1,ht.2.trans hb1.le⟩⟩
  rw [Metric.mem_ball,Real.dist_eq,sub_zero,abs_of_nonneg ht.1]
  linarith [ht.2]

omit [NormedSpace ℝ E] in
theorem exists_terminal_chart_collar (gamma : ℝ → M) (h : ContinuousOn gamma J) :
    ∃ a : ℝ, 0 < a ∧ a < 1 ∧
      MapsTo gamma (Icc a 1) (chartAt E (gamma 1)).source := by
  let e := chartAt E (gamma 1)
  have h1 : (1 : ℝ) ∈ J := ⟨zero_le_one,le_rfl⟩
  have hN : gamma ⁻¹' e.source ∈ 𝓝[J] (1 : ℝ) :=
    (h 1 h1).preimage_mem_nhdsWithin (e.open_source.mem_nhds (mem_chart_source E (gamma 1)))
  obtain ⟨eps,heps,hSub⟩ := Metric.mem_nhdsWithin_iff.mp hN
  let r := min (eps / 2) (1 / 2 : ℝ)
  have hr : 0 < r := lt_min (by linarith) (by norm_num)
  have hrl : r ≤ (1 / 2 : ℝ) := min_le_right _ _
  let a := 1 - r
  have ha0 : 0 < a := by dsimp [a]; linarith
  have ha1 : a < 1 := by dsimp [a]; linarith
  refine ⟨a,ha0,ha1,?_⟩
  intro t ht
  have hrt : r ≤ eps / 2 := min_le_left _ _
  refine hSub ⟨?_,⟨ha0.le.trans ht.1,ht.2⟩⟩
  rw [Metric.mem_ball,Real.dist_eq,abs_of_nonpos (sub_nonpos.mpr ht.2)]
  have hat : 1 - r ≤ t := ht.1
  linarith

/-- Joining locally smooth arcs is smooth if the actual splice agrees
with an arbitrary smooth reference germ at the junction. Unlike the
flat-collar lemma, that germ may have any velocity. -/
theorem splice_contMDiffOn_of_reference_germ (f g ref : ℝ → M) {a c b : ℝ}
    (hac : a ≤ c) (hcb : c ≤ b)
    (hf : ContMDiffOn IReal IBase ∞ f (Icc a c))
    (hg : ContMDiffOn IReal IBase ∞ g (Icc c b))
    (hRef : ContMDiffWithinAt IReal IBase ∞ ref (Icc a b) c)
    (hEq : splice c f g =ᶠ[𝓝 c] ref) :
    ContMDiffOn IReal IBase ∞ (splice c f g) (Icc a b) := by
  intro t ht
  rcases lt_trichotomy t c with hlt | heq | hgt
  · have hsets : Icc a c =ᶠ[𝓝 t] Icc a b := by
      filter_upwards [gt_mem_nhds hlt] with s hs
      change (a ≤ s ∧ s ≤ c) = (a ≤ s ∧ s ≤ b)
      exact propext ⟨fun hk ↦ ⟨hk.1,hk.2.trans hcb⟩,fun hk ↦ ⟨hk.1,hs.le⟩⟩
    have hs : ContMDiffWithinAt IReal IBase ∞ f (Icc a b) t :=
      (contMDiffWithinAt_congr_set hsets).mp (hf t ⟨ht.1,hlt.le⟩)
    have he : splice c f g =ᶠ[𝓝 t] f := by
      filter_upwards [gt_mem_nhds hlt] with s hsc
      exact if_pos hsc.le
    exact hs.congr_of_eventuallyEq_of_mem (he.filter_mono nhdsWithin_le_nhds) ht
  · subst t
    exact hRef.congr_of_eventuallyEq_of_mem (hEq.filter_mono nhdsWithin_le_nhds) ht
  · have hsets : Icc c b =ᶠ[𝓝 t] Icc a b := by
      filter_upwards [lt_mem_nhds hgt] with s hs
      change (c ≤ s ∧ s ≤ b) = (a ≤ s ∧ s ≤ b)
      exact propext ⟨fun hk ↦ ⟨hac.trans hk.1,hk.2⟩,fun hk ↦ ⟨hs.le,hk.2⟩⟩
    have hs : ContMDiffWithinAt IReal IBase ∞ g (Icc a b) t :=
      (contMDiffWithinAt_congr_set hsets).mp (hg t ⟨hgt.le,ht.2⟩)
    have he : splice c f g =ᶠ[𝓝 t] g := by
      filter_upwards [lt_mem_nhds hgt] with s hsc
      exact if_neg hsc.not_ge
    exact hs.congr_of_eventuallyEq_of_mem (he.filter_mono nhdsWithin_le_nhds) ht

end Charts
end CannasHarness.Smooth.Ch04EndpointCollars
