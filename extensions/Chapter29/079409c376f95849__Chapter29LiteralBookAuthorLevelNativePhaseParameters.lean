import CannasHarness.Chapter29LiteralBookAuthorLevelNativeAtlas
import Mathlib.Geometry.Manifold.ContMDiff.Constructions

set_option autoImplicit false
set_option quotPrecheck false
set_option warningAsError true
set_option maxHeartbeats 1800000
noncomputable section

open Set Function Filter Topology Complex
open scoped ContDiff Manifold
namespace CannasHarness.Chapter29LiteralBookAuthorLevelNativePhaseParameters
open CannasHarness.Chapter29LiteralBookCylinderSphere
open CannasHarness.Chapter29LiteralBookAuthorLevelSphere
open CannasHarness.Chapter29LiteralBookPositiveRealSphereSections
open CannasHarness.Chapter29LiteralBookAuthorSphereRatioJets
open CannasHarness.Chapter29LiteralBookSphereNativePhase
open CannasHarness.Chapter29LiteralBookAuthorLevelPhaseRatio
open CannasHarness.Chapter29LiteralBookAuthorLevelAmbientCharts
open CannasHarness.Chapter29LiteralBookAuthorLevelNativeAtlas

local notation "IP" => 𝓘(ℝ,ℝ)
local notation "IC" => 𝓘(ℝ,ℂ)
local notation "IW" => 𝓘(ℝ,C2)
local notation "IZ" => 𝓘(ℝ,BookAuthorLevelModel)
local notation "IPC" => ModelWithCorners.prod IP IC
local instance : ChartedSpace BookAuthorLevelModel BookAuthorIntervalLevel := bookAuthorLevelChartedSpace
local instance : IsManifold IZ ∞ BookAuthorIntervalLevel := bookAuthorLevel_isManifold
local instance : ChartedSpace ℝ BookUnitPhase := bookNativeUnitPhaseChartedSpace
local instance : IsManifold IP ∞ BookUnitPhase := bookNativeUnitPhase_isManifold

/-- Normalize a genuinely nonzero complex ambient slot into the same
native geometric phase circle, not just into its complex carrier. -/
theorem bookNativeUnitize_contMDiffAt (z : ℂ) (hz : z ≠ 0) :
    ContMDiffAt IC IP ∞ bookUnitize z := by
  obtain ⟨k,hk⟩ : ∃ k : Bool, bookUnitize z ∈ (bookPhaseClockChart k).source := by
    rcases bookPhaseClockChart_cover (bookUnitize z) with h|h
    · exact ⟨false,h⟩
    · exact ⟨true,h⟩
  let e := bookPhaseClockChart k
  have hm := IsManifold.subset_maximalAtlas (I := IP) (n := ∞) (bookPhaseClockChart_mem_atlas k)
  have h₀ : ContMDiffAt IC IP ∞ (fun v : ℂ => e (bookUnitize v)) z :=
    (bookAmbientClock_contDiffAt k z hz hk).contMDiffAt
  have h₁ : ContMDiffAt IP IP ∞ e.symm (e (bookUnitize z)) :=
    contMDiffAt_symm_of_mem_maximalAtlas hm (e.map_source hk)
  apply (h₁.comp z h₀).congr_of_eventuallyEq
  filter_upwards [(bookUnitize_continuousAt hz).eventually (e.open_source.mem_nhds hk)] with y hy
  exact (e.left_inv hy).symm

def bookAuthorLevelPhaseOpen (b : Bool) : TopologicalSpace.Opens BookAuthorIntervalLevel :=
  ⟨bookLevelWindow b,bookLevelWindow_open b⟩

theorem bookAuthorLevelPivot_contMDiff (b : Bool) :
    ContMDiff IZ IC ∞ (fun w : bookAuthorLevelPhaseOpen b => w.val.val (bookLevelBase b)) :=
  (bookAuthorSlot (bookLevelBase b)).contMDiff.comp
    (bookAuthorLevel_inclusion_contMDiff.comp (contMDiff_subtype_val (U := bookAuthorLevelPhaseOpen b)))

theorem bookAuthorLevelPhaseReadout_contMDiff (b : Bool) :
    ContMDiff IZ IP ∞ (fun w : bookAuthorLevelPhaseOpen b =>
      bookUnitize (w.val.val (bookLevelBase b))) := by
  intro w
  exact (bookNativeUnitize_contMDiffAt (w.val.val (bookLevelBase b)) w.property).comp w
    (bookAuthorLevelPivot_contMDiff b).contMDiffAt

theorem bookAuthorLevelRatioReadout_contMDiff (b : Bool) :
    ContMDiff IZ IC ∞ (fun w : bookAuthorLevelPhaseOpen b => bookLevelRatio b w.val.val) := by
  intro w
  exact (bookLevelRatio_contDiffAt b w.val.val w.property).contMDiffAt.comp w
    (bookAuthorLevel_inclusion_contMDiff.comp
      (contMDiff_subtype_val (U := bookAuthorLevelPhaseOpen b))).contMDiffAt

/-- The actual positive radius and common complex phase give smooth
ambient values for every phase and ratio, including ratio zero. -/
theorem bookAuthorPhaseRatioParameter_ambient_contMDiff (b : Bool) :
    ContMDiff IPC IW ∞ (fun x : BookUnitPhase × ℂ => (bookLevelPhaseRatioParameter b x).val) := by
  let R := fun x : BookUnitPhase × ℂ => (bookSphereAuthorSectionRadius x.2 : ℂ)
  let U := fun x : BookUnitPhase × ℂ => x.1.val
  have hR : ContMDiff IPC IC ∞ R :=
    (Complex.ofRealCLM.contMDiff.comp bookLevelSectionRadius_contDiff.contMDiff).comp contMDiff_snd
  have hU : ContMDiff IPC IC ∞ U := bookNativeUnitPhase_val_contMDiff.comp contMDiff_fst
  have hmul : ContDiff ℝ ∞ (fun x : ℂ × ℂ => x.1*x.2) := contDiff_fst.mul contDiff_snd
  have hb : ContMDiff IPC IC ∞ (fun x : BookUnitPhase × ℂ => U x * R x) :=
    hmul.contMDiff.comp (hU.prodMk_space hR)
  have ho : ContMDiff IPC IC ∞ (fun x : BookUnitPhase × ℂ => U x * R x * x.2) :=
    hmul.contMDiff.comp (hb.prodMk_space contMDiff_snd)
  apply contMDiff_pi_space.mpr
  intro i
  cases b <;> fin_cases i
  · convert hb using 1
    funext x
    exact bookLevelPhaseRatioParameter_base false x
  · convert ho using 1
    funext x
    exact bookLevelPhaseRatioParameter_other false x
  · convert ho using 1
    funext x
    exact bookLevelPhaseRatioParameter_other true x
  · convert hb using 1
    funext x
    exact bookLevelPhaseRatioParameter_base true x

theorem bookAuthorPhaseRatioParameter_native_contMDiff (b : Bool) :
    ContMDiff IPC IZ ∞ (bookLevelPhaseRatioParameter b) :=
  fun x => (bookAuthorLevel_corestrict_contMDiffAt IPC (bookLevelPhaseRatioParameter b) x).mpr
    (bookAuthorPhaseRatioParameter_ambient_contMDiff b x)

#print axioms bookNativeUnitize_contMDiffAt
#print axioms bookAuthorLevelPhaseOpen
#print axioms bookAuthorLevelPivot_contMDiff
#print axioms bookAuthorLevelPhaseReadout_contMDiff
#print axioms bookAuthorLevelRatioReadout_contMDiff
#print axioms bookAuthorPhaseRatioParameter_ambient_contMDiff
#print axioms bookAuthorPhaseRatioParameter_native_contMDiff
end CannasHarness.Chapter29LiteralBookAuthorLevelNativePhaseParameters
