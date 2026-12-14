import CannasHarness.Chapter29LiteralBookSphereNativePhase
import CannasHarness.Chapter29LiteralBookSpherePhysicalLatitude
import CannasHarness.Chapter29LiteralBookRoundSphereNativeArea
import Mathlib.Geometry.Manifold.Diffeomorph

set_option autoImplicit false
set_option quotPrecheck false
set_option warningAsError true
set_option maxHeartbeats 1500000
noncomputable section

open Set Function Topology Complex
open scoped ContDiff Manifold
namespace CannasHarness.Chapter29LiteralBookSphereNativeLatitude
open CannasHarness.Chapter29LiteralBookCylinderSphere
open CannasHarness.Chapter29LiteralBookRoundSphereNorthChart
open CannasHarness.Chapter29LiteralBookRoundSphereNativeAtlas
open CannasHarness.Chapter29LiteralBookRoundSphereNativeArea
open CannasHarness.Chapter29LiteralBookSphereNativePhase
open CannasHarness.Chapter29LiteralBookSpherePhysicalLatitude
open CannasHarness.Chapter29LiteralBookSpherePeriodRotation

local notation "I₁" => 𝓘(ℝ,ℝ)
local notation "I₂" => 𝓘(ℝ,ℂ)

local instance : ChartedSpace ℝ BookUnitPhase := bookNativeUnitPhaseChartedSpace
local instance : IsManifold I₁ ∞ BookUnitPhase := bookNativeUnitPhase_isManifold
local instance : ChartedSpace ℂ BookRoundSphere := bookRoundSphereChartedSpace
local instance : IsManifold I₂ ∞ BookRoundSphere := bookRoundSphere_real_isManifold

/-- The chart on the actual level: take the original north stereographic
coordinate, remove its physical radius, and read the specified clock branch. -/
def bookPhysicalLatitudeChart {h : ℝ} (hh : h ∈ Ioo (-1 : ℝ) 1) (k : Bool) :
    OpenPartialHomeomorph (BookPhysicalLatitude h) ℝ :=
  (bookPhysicalLatitudeHomeomorph hh).symm.transOpenPartialHomeomorph (bookPhaseClockChart k)

theorem bookPhysicalLatitudeChart_explicit {h : ℝ} (hh : h ∈ Ioo (-1 : ℝ) 1)
    (k : Bool) (p : BookPhysicalLatitude h) :
    bookPhysicalLatitudeChart hh k p =
      (phaseChartSign k * (bookNorthSphereChart p.val / (bookLatitudeNorthRadius h hh : ℂ))).arg /
        (2*Real.pi) := by
  change ((phaseChartSign k * ((bookPhysicalLatitudeHomeomorph hh).symm p).val).arg /
    (2*Real.pi)) = _
  rw [bookPhysicalLatitude_north_inverse hh p]

theorem bookPhysicalLatitudeChart_inverse_original {h : ℝ} (hh : h ∈ Ioo (-1 : ℝ) 1)
    (k : Bool) (t : ℝ) :
    ((bookPhysicalLatitudeChart hh k).symm t).val =
      bookNorthSphereChart.symm ((bookLatitudeNorthRadius h hh : ℂ)*(phaseChartParameter k t).val) :=
  bookPhysicalLatitude_north_parametrization hh (phaseChartParameter k t)

theorem bookPhysicalLatitudeChart_cover {h : ℝ} (hh : h ∈ Ioo (-1 : ℝ) 1)
    (p : BookPhysicalLatitude h) : p ∈ (bookPhysicalLatitudeChart hh false).source ∨
      p ∈ (bookPhysicalLatitudeChart hh true).source :=
  bookPhaseClockChart_cover ((bookPhysicalLatitudeHomeomorph hh).symm p)

@[implicit_reducible]
def bookPhysicalLatitudeChartedSpace {h : ℝ} (hh : h ∈ Ioo (-1 : ℝ) 1) :
    ChartedSpace ℝ (BookPhysicalLatitude h) := by
  classical
  refine {
    atlas := {e | ∃ k : Bool, e = bookPhysicalLatitudeChart hh k}
    chartAt := fun p => if p ∈ (bookPhysicalLatitudeChart hh false).source
      then bookPhysicalLatitudeChart hh false else bookPhysicalLatitudeChart hh true
    mem_chart_source := ?_
    chart_mem_atlas := ?_
  }
  · intro p
    split_ifs with hp
    · exact hp
    · exact (bookPhysicalLatitudeChart_cover hh p).resolve_left hp
  · intro p
    split_ifs
    · exact ⟨false,rfl⟩
    · exact ⟨true,rfl⟩

private theorem latitudeTransition_function {h : ℝ} (hh : h ∈ Ioo (-1 : ℝ) 1) (a b : Bool) :
    (((bookPhysicalLatitudeChart hh a).symm.trans (bookPhysicalLatitudeChart hh b)) : ℝ → ℝ) =
      ((bookPhaseClockChart a).symm.trans (bookPhaseClockChart b)) := by
  let H := bookPhysicalLatitudeHomeomorph hh
  funext t
  change bookPhaseClockChart b (H.symm (H ((bookPhaseClockChart a).symm t))) =
    bookPhaseClockChart b ((bookPhaseClockChart a).symm t)
  rw [H.symm_apply_apply]

private theorem latitudeTransition_source {h : ℝ} (hh : h ∈ Ioo (-1 : ℝ) 1) (a b : Bool) :
    ((bookPhysicalLatitudeChart hh a).symm.trans (bookPhysicalLatitudeChart hh b)).source =
      ((bookPhaseClockChart a).symm.trans (bookPhaseClockChart b)).source := by
  let H := bookPhysicalLatitudeHomeomorph hh
  ext t
  simp only [OpenPartialHomeomorph.trans_source,OpenPartialHomeomorph.symm_source,
    Set.mem_inter_iff,Set.mem_preimage]
  change (t ∈ (bookPhaseClockChart a).target ∧
    H.symm (H ((bookPhaseClockChart a).symm t)) ∈ (bookPhaseClockChart b).source) ↔ _
  rw [H.symm_apply_apply]

theorem bookPhysicalLatitude_isManifold {h : ℝ} (hh : h ∈ Ioo (-1 : ℝ) 1) :
    letI := bookPhysicalLatitudeChartedSpace hh
    IsManifold I₁ ∞ (BookPhysicalLatitude h) := by
  letI := bookPhysicalLatitudeChartedSpace hh
  apply isManifold_of_contDiffOn
  intro e f he hf
  change ∃ k : Bool, e = bookPhysicalLatitudeChart hh k at he
  change ∃ k : Bool, f = bookPhysicalLatitudeChart hh k at hf
  obtain ⟨a,rfl⟩ := he
  obtain ⟨b,rfl⟩ := hf
  have hs := phaseClockTransition_smooth a b
  rw [← latitudeTransition_function hh a b,← latitudeTransition_source hh a b] at hs
  simpa only [modelWithCornersSelf_coe,modelWithCornersSelf_coe_symm,Function.id_comp,
    Function.comp_id,Set.range_id,Set.inter_univ,Set.preimage_id_eq,id_eq] using hs

private theorem phaseChartLocalIdentity (k : Bool) (z : ℝ)
    (hz : z ∈ (bookPhaseClockChart k).target) :
    ContDiffAt ℝ ∞ (fun t => bookPhaseClockChart k ((bookPhaseClockChart k).symm t)) z := by
  refine contDiff_id.contDiffAt.congr_of_eventuallyEq ?_
  filter_upwards [(bookPhaseClockChart k).open_target.mem_nhds hz] with t ht
  exact (bookPhaseClockChart k).right_inv ht

theorem bookPhysicalLatitude_to_contMDiff {h : ℝ} (hh : h ∈ Ioo (-1 : ℝ) 1) :
    letI := bookPhysicalLatitudeChartedSpace hh
    ContMDiff I₁ I₁ ∞ (bookPhysicalLatitudeHomeomorph hh) := by
  letI := bookPhysicalLatitudeChartedSpace hh
  letI : IsManifold I₁ ∞ (BookPhysicalLatitude h) := bookPhysicalLatitude_isManifold hh
  let H := bookPhysicalLatitudeHomeomorph hh
  intro u
  have ha : ∃ k : Bool, u ∈ (bookPhaseClockChart k).source := by
    rcases bookPhaseClockChart_cover u with hu|hu
    · exact ⟨false,hu⟩
    · exact ⟨true,hu⟩
  obtain ⟨k,hu⟩ := ha
  have hp : H u ∈ (bookPhysicalLatitudeChart hh k).source := by
    change H.symm (H u) ∈ (bookPhaseClockChart k).source
    rwa [H.symm_apply_apply]
  have he := IsManifold.subset_maximalAtlas (I := I₁) (n := ∞) (bookPhaseClockChart_mem_atlas k)
  have hf := IsManifold.subset_maximalAtlas (I := I₁) (n := ∞)
    (show bookPhysicalLatitudeChart hh k ∈ atlas ℝ (BookPhysicalLatitude h) from ⟨k,rfl⟩)
  apply (contMDiffWithinAt_univ).mp
  refine (contMDiffWithinAt_iff_of_mem_maximalAtlas he hf hu hp).mpr
    ⟨H.continuous.continuousWithinAt,?_⟩
  simp only [OpenPartialHomeomorph.extend_coe,OpenPartialHomeomorph.extend_coe_symm,
    modelWithCornersSelf_coe,modelWithCornersSelf_coe_symm,Function.id_comp,Function.comp_id]
  have eq : ((bookPhysicalLatitudeChart hh k) ∘ H ∘ (bookPhaseClockChart k).symm) =
      fun t => bookPhaseClockChart k ((bookPhaseClockChart k).symm t) := by
    funext t
    change bookPhaseClockChart k (H.symm (H ((bookPhaseClockChart k).symm t))) = _
    rw [H.symm_apply_apply]
  change ContDiffWithinAt ℝ ∞ ((bookPhysicalLatitudeChart hh k) ∘ H ∘ (bookPhaseClockChart k).symm)
    _ (bookPhaseClockChart k u)
  rw [eq]
  exact (phaseChartLocalIdentity k _ ((bookPhaseClockChart k).map_source hu)).contDiffWithinAt

theorem bookPhysicalLatitude_inv_contMDiff {h : ℝ} (hh : h ∈ Ioo (-1 : ℝ) 1) :
    letI := bookPhysicalLatitudeChartedSpace hh
    ContMDiff I₁ I₁ ∞ (bookPhysicalLatitudeHomeomorph hh).symm := by
  letI := bookPhysicalLatitudeChartedSpace hh
  letI : IsManifold I₁ ∞ (BookPhysicalLatitude h) := bookPhysicalLatitude_isManifold hh
  let H := bookPhysicalLatitudeHomeomorph hh
  intro p
  have ha : ∃ k : Bool, H.symm p ∈ (bookPhaseClockChart k).source := by
    rcases bookPhaseClockChart_cover (H.symm p) with hu|hu
    · exact ⟨false,hu⟩
    · exact ⟨true,hu⟩
  obtain ⟨k,hu⟩ := ha
  have hp : p ∈ (bookPhysicalLatitudeChart hh k).source := hu
  have he := IsManifold.subset_maximalAtlas (I := I₁) (n := ∞)
    (show bookPhysicalLatitudeChart hh k ∈ atlas ℝ (BookPhysicalLatitude h) from ⟨k,rfl⟩)
  have hf := IsManifold.subset_maximalAtlas (I := I₁) (n := ∞) (bookPhaseClockChart_mem_atlas k)
  apply (contMDiffWithinAt_univ).mp
  refine (contMDiffWithinAt_iff_of_mem_maximalAtlas he hf hp hu).mpr
    ⟨H.symm.continuous.continuousWithinAt,?_⟩
  simp only [OpenPartialHomeomorph.extend_coe,OpenPartialHomeomorph.extend_coe_symm,
    modelWithCornersSelf_coe,modelWithCornersSelf_coe_symm,Function.id_comp,Function.comp_id]
  have eq : ((bookPhaseClockChart k) ∘ H.symm ∘ (bookPhysicalLatitudeChart hh k).symm) =
      fun t => bookPhaseClockChart k ((bookPhaseClockChart k).symm t) := by
    funext t
    change bookPhaseClockChart k (H.symm (H ((bookPhaseClockChart k).symm t))) = _
    rw [H.symm_apply_apply]
  change ContDiffWithinAt ℝ ∞ ((bookPhaseClockChart k) ∘ H.symm ∘ (bookPhysicalLatitudeChart hh k).symm)
    _ (bookPhaseClockChart k (H.symm p))
  rw [eq]
  exact (phaseChartLocalIdentity k _ ((bookPhaseClockChart k).map_source hu)).contDiffWithinAt

/-- An actual smooth identification of each physical regular fiber
with the literal phase circle. No atlas is supplied as a hypothesis. -/
def bookPhysicalLatitudeDiffeomorph {h : ℝ} (hh : h ∈ Ioo (-1 : ℝ) 1) :
    letI := bookPhysicalLatitudeChartedSpace hh
    BookUnitPhase ≃ₘ⟮I₁,I₁⟯ BookPhysicalLatitude h := by
  letI := bookPhysicalLatitudeChartedSpace hh
  exact {
    toEquiv := (bookPhysicalLatitudeHomeomorph hh).toEquiv
    contMDiff_toFun := bookPhysicalLatitude_to_contMDiff hh
    contMDiff_invFun := bookPhysicalLatitude_inv_contMDiff hh
  }

theorem bookPhysicalLatitude_embeddingParam_contMDiff {h : ℝ} (hh : h ∈ Ioo (-1 : ℝ) 1) :
    ContMDiff I₁ I₂ ∞ (fun u : BookUnitPhase => (bookPhysicalLatitudeHomeomorph hh u).val) := by
  have hs : ContMDiff I₂ I₂ ∞ bookNorthSphereChart.symm := by
    rw [← contMDiffOn_univ,← bookNorthSphereChart_target]
    exact contMDiffOn_symm_of_mem_maximalAtlas
      (IsManifold.subset_maximalAtlas (I := I₂) (n := ∞) (bookSphereTwoCharts_mem_atlas false))
  have hk : ContDiff ℝ ∞ (fun z : ℂ => (bookLatitudeNorthRadius h hh : ℂ)*z) :=
    contDiff_const.mul contDiff_id
  have he : (fun u : BookUnitPhase => (bookPhysicalLatitudeHomeomorph hh u).val) =
      bookNorthSphereChart.symm ∘ (fun z : ℂ => (bookLatitudeNorthRadius h hh : ℂ)*z) ∘
        (Subtype.val : BookUnitPhase → ℂ) :=
    funext (bookPhysicalLatitude_north_parametrization hh)
  rw [he]
  exact hs.comp (hk.contMDiff.comp bookNativeUnitPhase_val_contMDiff)

/-- This is the original fiber inclusion into the original round
sphere atlas; the abstract equivalence alone would not establish it. -/
theorem bookPhysicalLatitude_nativeInclusion_contMDiff {h : ℝ} (hh : h ∈ Ioo (-1 : ℝ) 1) :
    letI := bookPhysicalLatitudeChartedSpace hh
    ContMDiff I₁ I₂ ∞ (Subtype.val : BookPhysicalLatitude h → BookRoundSphere) := by
  letI := bookPhysicalLatitudeChartedSpace hh
  let H := bookPhysicalLatitudeHomeomorph hh
  have he : (Subtype.val : BookPhysicalLatitude h → BookRoundSphere) =
      (fun u : BookUnitPhase => (H u).val) ∘ H.symm := by
    funext p
    change p.val = (H (H.symm p)).val
    rw [H.apply_symm_apply]
  rw [he]
  exact (bookPhysicalLatitude_embeddingParam_contMDiff hh).comp (bookPhysicalLatitude_inv_contMDiff hh)

#print axioms bookPhysicalLatitudeChart_explicit
#print axioms bookPhysicalLatitudeChart_inverse_original
#print axioms bookPhysicalLatitudeChartedSpace
#print axioms bookPhysicalLatitude_isManifold
#print axioms bookPhysicalLatitude_to_contMDiff
#print axioms bookPhysicalLatitude_inv_contMDiff
#print axioms bookPhysicalLatitudeDiffeomorph
#print axioms bookPhysicalLatitude_embeddingParam_contMDiff
#print axioms bookPhysicalLatitude_nativeInclusion_contMDiff
end CannasHarness.Chapter29LiteralBookSphereNativeLatitude

