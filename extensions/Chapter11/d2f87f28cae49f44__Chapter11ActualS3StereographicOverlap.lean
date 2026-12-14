import CannasHarness.Chapter11ActualS3StereographicCharts
import Mathlib.Geometry.Manifold.IsManifold.Basic
import Mathlib.Topology.OpenPartialHomeomorph.Composition

/-! Actual common stereographic overlap and smooth atlas on the exact original S³.
No de Rham exactness follows from these chart facts alone. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 3700000

noncomputable section
namespace CannasHarness.Smooth.Ch11ActualS3Stereo
open Set Function
open scoped Manifold ContDiff
open Ch11OriginalHopfPositive (Ambient)

def actualInversion (x : X3) : X3 := (actualHorizontalSq x)⁻¹ • x

def actualNorthSign : (1 : ℝ)^2 = 1 := by norm_num
def actualSouthSign : (-1 : ℝ)^2 = 1 := by norm_num
def actualNorth := actualStereo 1 actualNorthSign
def actualSouth := actualStereo (-1) actualSouthSign

theorem actual_stereo_opposite_denominator (s : ℝ) (hs : s^2 = 1) (x : X3) :
    1 - (-s) * actualHeight (actualStereoFrom s hs x).1 =
      (2 * actualHorizontalSq x) / (actualHorizontalSq x+1) := by
  have hn : actualHorizontalSq x+1 ≠ 0 := by
    have := actual_horizontal_sq_nonneg x
    linarith
  rw [actual_stereo_from_height]
  calc
    _ = 1 + s^2 * (actualHorizontalSq x-1) / (actualHorizontalSq x+1) := by ring
    _ = _ := by rw [hs]; field_simp; ring

theorem actual_stereo_from_eq_opposite_pole_iff (s : ℝ) (hs : s^2 = 1)
    (ht : (-s)^2 = 1) (x : X3) :
    actualStereoFrom s hs x = actualPole (-s) ht ↔ x = 0 := by
  have hn : actualHorizontalSq x+1 ≠ 0 := by
    have := actual_horizontal_sq_nonneg x
    linarith
  constructor
  · intro he
    by_contra hx
    apply (actual_pole_domain_characterization (-s) ht (actualStereoFrom s hs x)).2 _
      he
    rw [actual_stereo_opposite_denominator s hs]
    exact div_ne_zero (mul_ne_zero (by norm_num) (ne_of_gt (actual_horizontal_sq_pos hx))) hn
  · intro hx
    by_contra he
    have hd := (actual_pole_domain_characterization (-s) ht (actualStereoFrom s hs x)).1 he
    rw [actual_stereo_opposite_denominator s hs, (actual_horizontal_sq_eq_zero_iff x).2 hx,
      mul_zero, zero_div] at hd
    exact hd rfl

theorem actual_stereo_transition_source (s : ℝ) (hs : s^2 = 1) (ht : (-s)^2 = 1) :
    ((actualStereo s hs).symm.trans (actualStereo (-s) ht)).source = ({0}ᶜ : Set X3) := by
  ext x
  rw [OpenPartialHomeomorph.trans_source, OpenPartialHomeomorph.symm_source, actual_stereo_target,
    univ_inter, actual_stereo_source]
  change (actualStereoFrom s hs x ≠ actualPole (-s) ht) ↔ x ≠ 0
  exact (actual_stereo_from_eq_opposite_pole_iff s hs ht x).not

theorem actual_stereo_opposite_transition (s : ℝ) (hs : s^2 = 1) (ht : (-s)^2 = 1)
    (x : X3) (hx : x ≠ 0) :
    ((actualStereo s hs).symm.trans (actualStereo (-s) ht)) x = actualInversion x := by
  have hq := ne_of_gt (actual_horizontal_sq_pos hx)
  have hn : actualHorizontalSq x+1 ≠ 0 := by
    have := actual_horizontal_sq_nonneg x
    linarith
  change actualStereoAmbient (-s) (actualStereoFrom s hs x).1 = actualInversion x
  unfold actualStereoAmbient actualInversion
  rw [actual_stereo_opposite_denominator s hs, actual_stereo_from_horizontal, smul_smul]
  congr 1
  field_simp

theorem actual_inversion_nonzero {x : X3} (hx : x ≠ 0) : actualInversion x ≠ 0 := by
  unfold actualInversion
  exact smul_ne_zero (inv_ne_zero (ne_of_gt (actual_horizontal_sq_pos hx))) hx

theorem actual_stereo_transition_target (s : ℝ) (hs : s^2 = 1) (ht : (-s)^2 = 1) :
    ((actualStereo s hs).symm.trans (actualStereo (-s) ht)).target = ({0}ᶜ : Set X3) := by
  rw [← OpenPartialHomeomorph.symm_source, OpenPartialHomeomorph.trans_symm_eq_symm_trans_symm,
    OpenPartialHomeomorph.symm_symm]
  simpa only [neg_neg] using actual_stereo_transition_source (-s) ht
    (by simpa only [neg_neg] using hs)

theorem actual_inversion_smooth_punctured :
    ContDiffOn ℝ ∞ actualInversion ({0}ᶜ : Set X3) := by
  unfold actualInversion
  exact (actual_horizontal_sq_smooth.contDiffOn.inv
    (fun _ hx => ne_of_gt (actual_horizontal_sq_pos hx))).smul contDiff_id.contDiffOn

theorem actual_stereo_opposite_transition_is_both_directions (s : ℝ) (hs : s^2 = 1)
    (ht : (-s)^2 = 1) (x : X3) (hx : x ≠ 0) :
    ((actualStereo s hs).symm.trans (actualStereo (-s) ht)) x = actualInversion x ∧
    ((actualStereo (-s) ht).symm.trans (actualStereo s hs)) x = actualInversion x := by
  refine ⟨actual_stereo_opposite_transition s hs ht x hx, ?_⟩
  simpa only [neg_neg] using actual_stereo_opposite_transition (-s) ht
    (by simpa only [neg_neg] using hs) x hx

theorem actual_antipodal_stereo_cover :
    actualNorth.source ∪ actualSouth.source = (univ : Set S3) := by
  ext p
  simp only [mem_union, mem_univ, iff_true, actualNorth, actualSouth, actual_stereo_source,
    mem_compl_iff, mem_singleton_iff]
  by_cases hp : p = actualPole 1 actualNorthSign
  · right
    rw [hp]
    exact actual_opposite_poles_distinct 1 actualNorthSign actualSouthSign
  · exact Or.inl hp

@[implicit_reducible] def actualS3TwoChartedSpace : ChartedSpace X3 S3 where
  atlas := {e | ∃ (s : ℝ) (hs : s^2 = 1), e = actualStereo s hs}
  chartAt p := if p = actualPole 1 actualNorthSign then actualSouth else actualNorth
  mem_chart_source p := by
    by_cases hp : p = actualPole 1 actualNorthSign
    · rw [if_pos hp]
      change p ≠ actualPole (-1) actualSouthSign
      rw [hp]
      exact actual_opposite_poles_distinct 1 actualNorthSign actualSouthSign
    · rw [if_neg hp]
      exact hp
  chart_mem_atlas p := by
    by_cases hp : p = actualPole 1 actualNorthSign
    · rw [if_pos hp]
      exact ⟨-1, actualSouthSign, rfl⟩
    · rw [if_neg hp]
      exact ⟨1, actualNorthSign, rfl⟩

local instance : ChartedSpace X3 S3 := actualS3TwoChartedSpace

theorem actual_stereo_all_transitions_smooth (s t : ℝ) (hs : s^2=1) (ht : t^2=1) :
    ContDiffOn ℝ ∞ ((actualStereo s hs).symm.trans (actualStereo t ht))
      ((actualStereo s hs).symm.trans (actualStereo t ht)).source := by
  let D := ((actualStereo s hs).symm.trans (actualStereo t ht)).source
  have hc : MapsTo (actualStereoFromAmbient s) D {p | 1 - t * actualHeight p ≠ 0} := by
    intro x hx
    have hx' : x ∈ ((actualStereo s hs).symm.trans (actualStereo t ht)).source := hx
    rw [OpenPartialHomeomorph.trans_source] at hx'
    have h := hx'.2
    change actualStereoFrom s hs x ≠ actualPole t ht at h
    exact (actual_pole_domain_characterization t ht (actualStereoFrom s hs x)).1 h
  exact (actual_stereo_ambient_smooth t).comp (actual_stereo_from_ambient_smooth s).contDiffOn hc

theorem actual_standard_s3_is_manifold_two_stereographic :
    IsManifold (𝓘(ℝ, X3)) ∞ S3 := by
  apply isManifold_of_contDiffOn
  rintro e e' ⟨s,hs,rfl⟩ ⟨t,ht,rfl⟩
  simpa only [modelWithCornersSelf_coe, modelWithCornersSelf_coe_symm, comp_id, id_comp,
    preimage_id, range_id, inter_univ] using actual_stereo_all_transitions_smooth s t hs ht

#print axioms actual_stereo_transition_source
#print axioms actual_stereo_transition_target
#print axioms actual_stereo_opposite_transition_is_both_directions
#print axioms actual_antipodal_stereo_cover
#print axioms actual_standard_s3_is_manifold_two_stereographic
end CannasHarness.Smooth.Ch11ActualS3Stereo

