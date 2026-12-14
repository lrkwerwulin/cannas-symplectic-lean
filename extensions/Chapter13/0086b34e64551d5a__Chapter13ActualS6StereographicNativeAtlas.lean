import CannasHarness.Chapter13ActualS6StereographicCharts
import Mathlib.Geometry.Manifold.IsManifold.Basic
import Mathlib.Topology.OpenPartialHomeomorph.Composition

/-!
# Actual native smooth stereographic atlas on the original round S⁶

The two charts have real punctured overlap with exact transition
v ↦ (4 / ⟨v,v⟩) v in the chosen radius convention. All chart changes are smooth
by composition of the actual ambient stereographic formulas; no stock sphere
atlas or old S³ package is used.
-/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1000000

noncomputable section
open Set Function
open scoped Manifold ContDiff RealInnerProductSpace
namespace CannasHarness.Chapter13ActualSixSphere

def actualS6PlusSquare : (1 : ℝ)^2 = 1 := by norm_num

def actualS6MinusSquare : (-1 : ℝ)^2 = 1 := by norm_num

abbrev actualS6StereoPlus := actualS6Stereo 1 actualS6PlusSquare

abbrev actualS6StereoMinus := actualS6Stereo (-1) actualS6MinusSquare

theorem actual_s6_stereo_cover_disjunction (x : ActualS6) :
    x ∈ actualS6StereoPlus.source ∨ x ∈ actualS6StereoMinus.source := by
  change actualS6StereoDen 1 (x : E7) ≠ 0 ∨ actualS6StereoDen (-1) (x : E7) ≠ 0
  by_cases h : actualS6StereoDen 1 (x : E7) = 0
  · right
    intro h'
    unfold actualS6StereoDen at h h'
    linarith
  · exact Or.inl h

theorem actual_s6_stereo_cover :
    actualS6StereoPlus.source ∪ actualS6StereoMinus.source = (Set.univ : Set ActualS6) := by
  ext x
  change (x ∈ actualS6StereoPlus.source ∨ x ∈ actualS6StereoMinus.source) ↔ True
  exact iff_true_intro (actual_s6_stereo_cover_disjunction x)

theorem actual_s6_stereo_opposite_source (s : ℝ) (hs : s^2 = 1) (ht : (-s)^2 = 1) :
    ((actualS6Stereo s hs).symm.trans (actualS6Stereo (-s) ht)).source =
      ({0}ᶜ : Set ActualS6Model) := by
  ext v
  rw [OpenPartialHomeomorph.trans_source, OpenPartialHomeomorph.symm_source,
    actual_s6_stereo_target, Set.univ_inter]
  change actualS6StereoDen (-s) (actualS6StereoBackAmbient s v) ≠ 0 ↔ v ≠ 0
  rw [actual_s6_stereo_opposite_den_on_back s hs]
  have hd := (actual_s6_stereo_back_den_pos v).ne'
  constructor
  · intro h hh
    have hq := (actual_s6_chart_q_zero_iff v).mpr hh
    unfold actualS6StereoRadius at h
    rw [hq, zero_div, mul_zero, zero_div] at h
    exact h rfl
  · intro hv
    have hq := (actual_s6_chart_q_pos hv).ne'
    exact div_ne_zero (mul_ne_zero (by norm_num) (div_ne_zero hq (by norm_num))) hd

theorem actual_s6_stereo_opposite_transition (s : ℝ) (hs : s^2=1) (ht : (-s)^2=1)
    (v : ActualS6Model) (hv : v ≠ 0) :
    ((actualS6Stereo s hs).symm.trans (actualS6Stereo (-s) ht)) v =
      (4 / actualS6ChartQ v) • v := by
  have hq := (actual_s6_chart_q_pos hv).ne'
  have hd := (actual_s6_stereo_back_den_pos v).ne'
  change (2 / actualS6StereoDen (-s) (actualS6StereoBackAmbient s v)) •
    actualS6Horiz (actualS6StereoBackAmbient s v) = _
  rw [actual_s6_stereo_opposite_den_on_back s hs, actual_s6_stereo_back_horiz, smul_smul]
  have h : (2 : ℝ) / (2 * actualS6StereoRadius v / actualS6StereoBackDen v) *
      actualS6StereoK v = 4 / actualS6ChartQ v := by
    unfold actualS6StereoRadius actualS6StereoK
    field_simp [hd, hq]
  rw [h]

theorem actual_s6_stereo_opposite_target (s : ℝ) (hs : s^2=1) (ht : (-s)^2=1) :
    ((actualS6Stereo s hs).symm.trans (actualS6Stereo (-s) ht)).target =
      ({0}ᶜ : Set ActualS6Model) := by
  rw [← OpenPartialHomeomorph.symm_source, OpenPartialHomeomorph.trans_symm_eq_symm_trans_symm,
    OpenPartialHomeomorph.symm_symm]
  simpa only [neg_neg] using actual_s6_stereo_opposite_source (-s) ht (by rwa [neg_neg])

theorem actual_s6_stereo_all_transition_smooth (s t : ℝ) (hs : s^2=1) (ht : t^2=1) :
    ContDiffOn ℝ ∞ ((actualS6Stereo s hs).symm.trans (actualS6Stereo t ht))
      ((actualS6Stereo s hs).symm.trans (actualS6Stereo t ht)).source := by
  let U := ((actualS6Stereo s hs).symm.trans (actualS6Stereo t ht)).source
  have hM : MapsTo (actualS6StereoBackAmbient s) U {x | actualS6StereoDen t x ≠ 0} := by
    intro x hx
    have h : x ∈ ((actualS6Stereo s hs).symm.trans (actualS6Stereo t ht)).source := hx
    rw [OpenPartialHomeomorph.trans_source] at h
    exact h.2
  exact (actual_s6_stereo_forward_smooth t).comp (actual_s6_stereo_back_smooth s).contDiffOn hM

attribute [local instance] Classical.propDecidable

@[implicit_reducible] def actualS6StereoChartedSpace : ChartedSpace ActualS6Model ActualS6 where
  atlas := {e | ∃ s : ℝ, ∃ hs : s^2=1, e = actualS6Stereo s hs}
  chartAt x := if x ∈ actualS6StereoPlus.source then actualS6StereoPlus else actualS6StereoMinus
  mem_chart_source x := by
    by_cases hx : x ∈ actualS6StereoPlus.source
    · rw [if_pos hx]
      exact hx
    · rw [if_neg hx]
      exact (actual_s6_stereo_cover_disjunction x).resolve_left hx
  chart_mem_atlas x := by
    by_cases hx : x ∈ actualS6StereoPlus.source
    · rw [if_pos hx]
      exact ⟨1,actualS6PlusSquare,rfl⟩
    · rw [if_neg hx]
      exact ⟨-1,actualS6MinusSquare,rfl⟩

local instance : ChartedSpace ActualS6Model ActualS6 := actualS6StereoChartedSpace

theorem actual_s6_stereo_chart_mem_atlas (s : ℝ) (hs : s^2=1) :
    actualS6Stereo s hs ∈ atlas ActualS6Model ActualS6 := ⟨s,hs,rfl⟩

theorem actual_s6_stereo_chartAt_comes_from_charts (x : ActualS6) :
    ∃ s : ℝ, ∃ hs : s^2=1, chartAt ActualS6Model x = actualS6Stereo s hs :=
  chart_mem_atlas ActualS6Model x

theorem actual_s6_stereo_isManifold :
    IsManifold 𝓘(ℝ,ActualS6Model) ∞ ActualS6 := by
  apply isManifold_of_contDiffOn
  rintro e f ⟨s,hs,rfl⟩ ⟨t,ht,rfl⟩
  simpa only [modelWithCornersSelf_coe, modelWithCornersSelf_coe_symm, range_id,
    Function.comp_id, Function.id_comp, preimage_id, inter_univ] using
    actual_s6_stereo_all_transition_smooth s t hs ht

#print axioms actual_s6_stereo_cover_disjunction
#print axioms actual_s6_stereo_cover
#print axioms actual_s6_stereo_opposite_source
#print axioms actual_s6_stereo_opposite_transition
#print axioms actual_s6_stereo_opposite_target
#print axioms actual_s6_stereo_all_transition_smooth
#print axioms actualS6StereoChartedSpace
#print axioms actual_s6_stereo_chart_mem_atlas
#print axioms actual_s6_stereo_chartAt_comes_from_charts
#print axioms actual_s6_stereo_isManifold
end CannasHarness.Chapter13ActualSixSphere
