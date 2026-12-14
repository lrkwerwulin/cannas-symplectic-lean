import CannasHarness.Chapter28ClockOrbitCommonChart
import CannasHarness.Chapter28NativeClockLocalProduct

set_option autoImplicit false
set_option quotPrecheck false
set_option warningAsError true
set_option maxHeartbeats 2900000
set_option backward.isDefEq.respectTransparency false
noncomputable section

open Set Function Filter Topology IsManifold
open scoped ContDiff Manifold
namespace CannasHarness.Chapter28ClockOrbitNativeAtlas
open CannasHarness.Chapter28CompactClockPhaseLocalProductTopology
open CannasHarness.Chapter28NativeClockActualTransverseJet
open CannasHarness.Chapter28NativeClockLocalProduct
open CannasHarness.Chapter28ClockSaturatedOrbitQuotient
open CannasHarness.Chapter28ClockOrbitQuotientChart
open CannasHarness.Chapter28ClockOrbitCommonModel
open CannasHarness.Chapter28ClockOrbitCommonChart

variable {G E N : Type*} [AddCommGroup G] [TopologicalSpace G]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace N] [ChartedSpace E N] [AddAction G N]
  {Γ : ℝ × N → N} {Y : N → E}

/-- Data at an actual class of the stock quotient: a representative
and its true original short clock and full saturated box. The
transverse linear normalization is the one from this short clock. -/
structure ClockOrbitAtlasDatum (Γ : ℝ × N → N) (Y : N → E)
    (x : ClockOrbitQuotient G N) where
  base : N
  orbit_eq : clockOrbitProjection G base = x
  short : NativeClockLocalProduct Γ base (Y base)
  full : CompactClockSaturatedProduct (G:=G) base
    (nativeClockTransverseSlice base short.functional) short.radius

variable {x : ClockOrbitQuotient G N}
  (d : ClockOrbitAtlasDatum Γ Y x)
  (hπ : IsOpenMap (clockOrbitProjection G : N → ClockOrbitQuotient G N))

def ClockOrbitAtlasDatum.modelEquiv : d.short.functional.ker ≃L[ℝ] ClockOrbitCommonModel E :=
  clockOrbitFunctional_modelEquiv d.short.functional (Y d.base) d.short.normalized

def ClockOrbitAtlasDatum.chart : OpenPartialHomeomorph (ClockOrbitQuotient G N) (ClockOrbitCommonModel E) :=
  clockOrbitCommonChart d.full hπ d.modelEquiv

/-- The preferred chart is centered at the literal quotient class
of its chosen original level representative. -/
theorem ClockOrbitAtlasDatum.chart_center :
    x ∈ (d.chart hπ).source ∧ d.chart hπ x = 0 := by
  have hx : x ∈ clockOrbitWindow d.full hπ := ⟨d.base,d.full.center_mem,d.orbit_eq⟩
  refine ⟨(clockOrbitCommonChart_source d.full hπ d.modelEquiv).symm ▸ hx,?_⟩
  let w : d.full.diskOpen := ⟨0,Metric.mem_ball_self d.full.radius_pos⟩
  let σ := nativeClockTransverseSlice d.base d.short.functional
  have hσ : σ w.1 = d.base := nativeClockTransverseSlice_zero d.base d.short.functional
  have he : clockOrbitProjection G (σ w.1) = x :=
    (congrArg (clockOrbitProjection G) hσ).trans d.orbit_eq
  have hZ : clockOrbitChart d.full hπ x = (0:d.short.functional.ker) :=
    (congrArg (clockOrbitChart d.full hπ) he.symm).trans (clockOrbitChart_apply_section d.full hπ w)
  change d.modelEquiv (clockOrbitChart d.full hπ x) = 0
  exact (congrArg d.modelEquiv hZ).trans d.modelEquiv.map_zero

/-- The exact stock quotient topology is untouched. This atlas uses
only the domain and functions of the transported actual orbit charts. -/
@[reducible]
def clockOrbitNativeChartedSpace (Γ : ℝ × N → N) (Y : N → E)
    (F : ∀ x : ClockOrbitQuotient G N, ClockOrbitAtlasDatum Γ Y x) :
    ChartedSpace (ClockOrbitCommonModel E) (ClockOrbitQuotient G N) where
  atlas := range (fun x => (F x).chart hπ)
  chartAt x := (F x).chart hπ
  mem_chart_source x := ((F x).chart_center hπ).1
  chart_mem_atlas x := ⟨x,rfl⟩

theorem clockOrbitNativeChartedSpace_chartAt (F : ∀ x : ClockOrbitQuotient G N, ClockOrbitAtlasDatum Γ Y x)
    (x : ClockOrbitQuotient G N) :
    letI := clockOrbitNativeChartedSpace hπ Γ Y F
    chartAt (ClockOrbitCommonModel E) x = (F x).chart hπ := rfl

/-- Compatibility is exhausted by the checked common-model
transport of each literal two-box overlap. The stock quotient is
not replaced by a charted-space carrier. -/
theorem clockOrbitNativeAtlas_isManifold (F : ∀ x : ClockOrbitQuotient G N, ClockOrbitAtlasDatum Γ Y x)
    (h : ∀ x y : ClockOrbitQuotient G N, ClockOrbitNativeTransverseOverlap (F x).full (F y).full) :
    letI := clockOrbitNativeChartedSpace hπ Γ Y F
    IsManifold 𝓘(ℝ,ClockOrbitCommonModel E) ∞ (ClockOrbitQuotient G N) := by
  letI := clockOrbitNativeChartedSpace hπ Γ Y F
  apply isManifold_of_contDiffOn
  intro a b ha hb
  change a ∈ Set.range (fun x => (F x).chart hπ) at ha
  change b ∈ Set.range (fun x => (F x).chart hπ) at hb
  obtain ⟨u,rfl⟩ := ha
  obtain ⟨v,rfl⟩ := hb
  have hT := clockOrbitCommonTransition_contDiffOn (F u).full (F v).full hπ
    (F u).modelEquiv (F v).modelEquiv (h u v)
  simpa only [modelWithCornersSelf_coe,modelWithCornersSelf_coe_symm,Function.comp_def,id_eq,
    Set.preimage_id,Set.range_id,Set.inter_univ,clockOrbitCommonTransition,ClockOrbitAtlasDatum.chart] using hT

#print axioms ClockOrbitAtlasDatum.chart_center
#print axioms clockOrbitNativeChartedSpace
#print axioms clockOrbitNativeChartedSpace_chartAt
#print axioms clockOrbitNativeAtlas_isManifold
end CannasHarness.Chapter28ClockOrbitNativeAtlas
