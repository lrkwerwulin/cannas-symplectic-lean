import CannasHarness.Chapter29LiteralBookAuthorNativeJointPhaseAction

set_option autoImplicit false
set_option quotPrecheck false
set_option warningAsError true
set_option maxHeartbeats 1650000
noncomputable section

open Set Function Topology
open scoped ContDiff Manifold
namespace CannasHarness.Chapter29LiteralBookGeometricPhaseProductAtlas
open CannasHarness.Chapter29LiteralBookCylinderSphere
open CannasHarness.Chapter29LiteralBookSpherePeriodRotation
open CannasHarness.Chapter29LiteralBookSpherePhaseClock
open CannasHarness.Chapter29LiteralBookSphereNativePhase
open CannasHarness.Chapter29LiteralBookAuthorNativeJointPhaseAction

variable {J : Type} [Fintype J]

local notation "E" => (J → ℝ)
local notation "G" => (J → BookUnitPhase)
local notation "IE" => 𝓘(ℝ,E)
local notation "IR" => 𝓘(ℝ,ℝ)
local instance : ChartedSpace ℝ BookUnitPhase := bookNativeUnitPhaseChartedSpace
local instance : IsManifold IR ∞ BookUnitPhase := bookNativeUnitPhase_isManifold

/-- The actual Cartesian product of the resident physical phase
charts, on geometric complex units with the inherited product topology. -/
def bookGeometricProductChart (b : J → Bool) : OpenPartialHomeomorph G E :=
  OpenPartialHomeomorph.pi (fun j => bookPhaseClockChart (b j))

theorem bookGeometricProductChart_source (b : J → Bool) (u : G) :
    u ∈ (bookGeometricProductChart b).source ↔ ∀ j : J, u j ∈ (bookPhaseClockChart (b j)).source :=
  ⟨fun h j => h j trivial, fun h j _ => h j⟩

theorem bookGeometricProductChart_target (b : J → Bool) (x : E) :
    x ∈ (bookGeometricProductChart b).target ↔ ∀ j : J, x j ∈ (bookPhaseClockChart (b j)).target :=
  ⟨fun h j => h j trivial, fun h j _ => h j⟩

def bookGeometricProductChartKind (u : G) : J → Bool := by
  classical
  exact fun j => if u j ∈ (bookPhaseClockChart false).source then false else true

theorem bookGeometricProductChartKind_mem (u : G) :
    u ∈ (bookGeometricProductChart (bookGeometricProductChartKind u)).source := by
  classical
  apply (bookGeometricProductChart_source _ u).mpr
  intro j
  unfold bookGeometricProductChartKind
  split_ifs with hj
  · exact hj
  · exact (bookPhaseClockChart_cover (u j)).resolve_left hj

@[implicit_reducible]
def bookGeometricProductChartedSpace : ChartedSpace E G where
  atlas := range bookGeometricProductChart
  chartAt u := bookGeometricProductChart (bookGeometricProductChartKind u)
  mem_chart_source := bookGeometricProductChartKind_mem
  chart_mem_atlas u := ⟨bookGeometricProductChartKind u,rfl⟩

theorem bookGeometricProductChartAt (u : G) :
    letI := bookGeometricProductChartedSpace (J := J)
    chartAt E u = bookGeometricProductChart (bookGeometricProductChartKind u) := rfl

theorem bookGeometricProductChartAt_component (u v : G) (j : J) :
    letI := bookGeometricProductChartedSpace (J := J)
    chartAt E u v j = chartAt ℝ (u j) (v j) := by
  classical
  letI := bookGeometricProductChartedSpace (J := J)
  have h : chartAt ℝ (u j) = bookPhaseClockChart (bookGeometricProductChartKind u j) := by
    change (if u j ∈ (bookPhaseClockChart false).source then bookPhaseClockChart false else
      bookPhaseClockChart true) = bookPhaseClockChart (bookGeometricProductChartKind u j)
    unfold bookGeometricProductChartKind
    split_ifs <;> rfl
  rw [bookGeometricProductChartAt,h]
  rfl

theorem bookGeometricProductChart_comp_contDiffOn (a b : J → Bool) :
    ContDiffOn ℝ ∞ ((bookGeometricProductChart a).symm.trans (bookGeometricProductChart b))
      ((bookGeometricProductChart a).symm.trans (bookGeometricProductChart b)).source := by
  let A := bookGeometricProductChart a
  let B := bookGeometricProductChart b
  apply contDiffOn_pi.mpr
  intro j
  change ContDiffOn ℝ ∞ (fun x : E =>
    ((bookPhaseClockChart (a j)).symm.trans (bookPhaseClockChart (b j))) (x j)) (A.symm.trans B).source
  have h : ContDiff ℝ ∞ (fun x : E => x j) := contDiff_apply ℝ ℝ j
  apply (phaseClockTransition_smooth (a j) (b j)).comp h.contDiffOn
  intro x hx
  rw [OpenPartialHomeomorph.trans_source] at hx ⊢
  exact ⟨(bookGeometricProductChart_target a x).mp hx.1 j,
    (bookGeometricProductChart_source b (A.symm x)).mp hx.2 j⟩

theorem bookGeometricProduct_isManifold :
    letI := bookGeometricProductChartedSpace (J := J)
    IsManifold IE ∞ G := by
  letI := bookGeometricProductChartedSpace (J := J)
  apply isManifold_of_contDiffOn
  intro e f he hf
  change e ∈ range bookGeometricProductChart at he
  change f ∈ range bookGeometricProductChart at hf
  obtain ⟨a,rfl⟩ := he
  obtain ⟨b,rfl⟩ := hf
  simpa only [modelWithCornersSelf_coe,modelWithCornersSelf_coe_symm,Function.id_comp,
    Function.comp_id,Set.range_id,Set.inter_univ,Set.preimage_id_eq,id_eq]
    using bookGeometricProductChart_comp_contDiffOn a b

theorem bookGeometricProductChart_contMDiffOn (a : J → Bool) :
    letI := bookGeometricProductChartedSpace (J := J)
    ContMDiffOn IE IE ∞ (bookGeometricProductChart a) (bookGeometricProductChart a).source := by
  letI := bookGeometricProductChartedSpace (J := J)
  letI := bookGeometricProduct_isManifold (J := J)
  have ha : bookGeometricProductChart a ∈ atlas E G := ⟨a,rfl⟩
  exact contMDiffOn_of_mem_maximalAtlas (IsManifold.subset_maximalAtlas ha)

def bookGeometricProductClock (x : E) : G := fun j => bookSpherePeriodPhase (x j)

theorem bookGeometricProductClock_contMDiff :
    letI := bookGeometricProductChartedSpace (J := J)
    ContMDiff IE IE ∞ (bookGeometricProductClock (J := J)) := by
  letI := bookGeometricProductChartedSpace (J := J)
  letI := bookGeometricProduct_isManifold (J := J)
  rw [contMDiff_iff_target]
  refine ⟨continuous_pi (fun j => bookAuthorNativePhysicalPeriodClock_contMDiff.continuous.comp
    (continuous_apply j)),?_⟩
  intro y
  rw [extChartAt_coe,extChartAt_source,bookGeometricProductChartAt]
  let b := bookGeometricProductChartKind y
  let T := bookGeometricProductClock (J := J) ⁻¹' (bookGeometricProductChart b).source
  change ContMDiffOn IE IE ∞ ((bookGeometricProductChart b) ∘ bookGeometricProductClock) T
  apply ContDiffOn.contMDiffOn
  apply contDiffOn_pi.mpr
  intro j
  let e := bookPhaseClockChart (b j)
  change ContDiffOn ℝ ∞ (e ∘ fun x : E => bookSpherePeriodPhase (x j)) T
  have hE : ContMDiffOn IR IR ∞ e e.source :=
    contMDiffOn_of_mem_maximalAtlas
      (IsManifold.subset_maximalAtlas (bookPhaseClockChart_mem_atlas (b j)))
  have hJ : ContDiff ℝ ∞ (fun v : E => v j) := contDiff_apply ℝ ℝ j
  have hC : ContMDiff IE IR ∞ (fun x : E => bookSpherePeriodPhase (x j)) :=
    bookAuthorNativePhysicalPeriodClock_contMDiff.comp hJ.contMDiff
  exact (hE.comp hC.contMDiffOn (fun x hx => (bookGeometricProductChart_source b
    (bookGeometricProductClock x)).mp hx j)).contDiffOn

/-- A product chart gives an exact real representative of each
point in its actual open source. The half-period offsets are the
fixed ones from the established scalar atlas. -/
theorem bookGeometricProductClock_chart_rep (b : J → Bool) {u : G}
    (hu : u ∈ (bookGeometricProductChart b).source) :
    bookGeometricProductClock (bookGeometricProductChart b u + fun j => phaseChartShift (b j)) = u := by
  funext j
  apply Subtype.ext
  have hi := congrArg (fun u : G => (u j).val) ((bookGeometricProductChart b).left_inv hu)
  change (phaseChartParameter (b j) (bookGeometricProductChart b u j)).val = (u j).val at hi
  rw [phaseChartParameter_coe] at hi
  exact hi

#print axioms bookGeometricProductChart_source
#print axioms bookGeometricProductChart_target
#print axioms bookGeometricProductChartKind_mem
#print axioms bookGeometricProductChartAt_component
#print axioms bookGeometricProductChart_comp_contDiffOn
#print axioms bookGeometricProduct_isManifold
#print axioms bookGeometricProductChart_contMDiffOn
#print axioms bookGeometricProductClock_contMDiff
#print axioms bookGeometricProductClock_chart_rep
end CannasHarness.Chapter29LiteralBookGeometricPhaseProductAtlas
