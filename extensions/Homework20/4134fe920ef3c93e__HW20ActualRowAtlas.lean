import CannasHarness.HW20ActualRowFixedModel
import Mathlib.Geometry.Manifold.IsManifold.Basic
import Mathlib.Geometry.Manifold.ContMDiff.NormedSpace
import Mathlib.Geometry.Manifold.ContMDiff.Atlas

/-! Native smooth manifold atlas on the original rectangular row level, built
from every actual Gram slice on its inherited topology. No quotient is involved. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 510000

noncomputable section
open Set Function Topology IsManifold
open scoped Matrix Matrix.Norms.Elementwise ContDiff Manifold

namespace CannasHarness.Smooth.HW20ActualRowAtlas

open CannasHarness.Smooth.HW20ActualRowGram
open CannasHarness.Smooth.HW20ActualRowLevel
open CannasHarness.Smooth.HW20ActualRowSlice
open CannasHarness.Smooth.HW20ActualRowOverlap
open CannasHarness.Smooth.HW20ActualRowFixedModel

variable {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι]
  {A B : Matrix ι κ ℂ}
  {hA : A * Aᴴ = (1 : Matrix ι ι ℂ)} {hB : B * Bᴴ = (1 : Matrix ι ι ℂ)}
local notation "R" => Matrix ι κ ℂ
local notation "S" => Matrix ι ι ℂ
local notation "H" => (selfAdjoint S : Type _)
local notation "M" => ActualRowFixedModel ι κ
local notation "Z" => ActualRowZero ι κ

local instance : NormedAddCommGroup H :=
  (selfAdjoint.submodule ℝ S).normedAddCommGroup

local instance : NormedSpace ℝ H :=
  inferInstanceAs (NormedSpace ℝ ↥(selfAdjoint.submodule ℝ S))

/-- Compatibility on the exact source of the genuine transition, using the
already verified physical row overlap and only the proven linear changes. -/
theorem actualRowFixedChart_transition_smooth (c : ActualRowAmbientChart A hA)
    (d : ActualRowAmbientChart B hB) :
    ContDiffOn ℝ ∞ ((actualRowFixedChart c).symm.trans (actualRowFixedChart d))
      ((actualRowFixedChart c).symm.trans (actualRowFixedChart d)).source := by
  let C := actualRowFixedChart c
  let D := actualRowFixedChart d
  let L := (actualRowFixedModelEquiv A hA).symm
  let T := actualRowFixedModelEquiv B hB
  let U := (C.symm.trans D).source
  have hAt (u : M) (hu : u ∈ U) : (C.symm u).val = rowSliceParameter c (L u) := by
    have ht : u ∈ C.target := hu.1
    exact actualRowFixedChart_symm_value c u ht
  have hm : MapsTo L U (actualRowOverlap c d) := by
    intro u hu
    have ht : u ∈ (actualRowFixedChart c).target := hu.1
    have hs : C.symm u ∈ (actualRowFixedChart d).source := hu.2
    rw [actualRowFixedChart_target] at ht
    rw [actualRowFixedChart_source] at hs
    refine ⟨ht,?_⟩
    change rowSliceParameter c (L u) ∈ d.chart.source
    rw [← hAt u hu]
    exact hs
  have h := (actualRowTransition_smooth c d).comp L.contDiff.contDiffOn hm
  have hh := T.contDiff.comp_contDiffOn h
  apply hh.congr
  intro u hu
  change actualRowFixedChart d (C.symm u) = T (actualRowTransition c d (L u))
  rw [actualRowFixedChart_apply d,hAt u hu]
  exact congrArg T (actualRowTransition_first c d (L u)).symm

abbrev ActualRowChartSpec (ι κ : Type*) [Fintype ι] [Fintype κ] [DecidableEq ι] :=
  Σ z : ActualRowZero ι κ, ActualRowAmbientChart z.val z.property

/-- Each point contributes its own already established normal chart. -/
def actualRowChooseChart (z : Z) : ActualRowAmbientChart z.val z.property :=
  Classical.choice (actualRowAmbientChart_nonempty z.val z.property)

def actualRowChartFamily (s : ActualRowChartSpec ι κ) : OpenPartialHomeomorph Z M :=
  actualRowFixedChart s.2

theorem actualRowChooseChart_source (z : Z) :
    z ∈ (actualRowFixedChart (actualRowChooseChart z)).source := by
  rw [actualRowFixedChart_source]
  exact (actualRowChooseChart z).center_source

/-- A charted space on the original matrix subtype topology. Its model was
proved by the actual split. No smooth structure was taken from a quotient. -/
@[reducible] def actualRowLevelChartedSpace (ι κ : Type*)
    [Fintype ι] [Fintype κ] [DecidableEq ι] :
    ChartedSpace (ActualRowFixedModel ι κ) (ActualRowZero ι κ) where
  atlas := range actualRowChartFamily
  chartAt z := actualRowFixedChart (actualRowChooseChart z)
  mem_chart_source := actualRowChooseChart_source
  chart_mem_atlas z := mem_range_self (⟨z,actualRowChooseChart z⟩ : ActualRowChartSpec ι κ)

theorem actualRowLevel_isManifold (ι κ : Type*) [Fintype ι] [Fintype κ] [DecidableEq ι] :
    letI := actualRowLevelChartedSpace ι κ
    IsManifold (𝓘(ℝ,ActualRowFixedModel ι κ)) ∞ (ActualRowZero ι κ) := by
  letI := actualRowLevelChartedSpace ι κ
  apply isManifold_of_contDiffOn (𝓘(ℝ,ActualRowFixedModel ι κ)) ∞ (ActualRowZero ι κ)
  rintro _ _ ⟨c,rfl⟩ ⟨d,rfl⟩
  simpa only [modelWithCornersSelf_coe,modelWithCornersSelf_coe_symm,id_comp,comp_id,
    ModelWithCorners.range_eq_univ,range_id,preimage_id,inter_univ,actualRowChartFamily]
    using actualRowFixedChart_transition_smooth c.2 d.2

/-- The tested local ambient inverse in fixed coordinates still has exact
kernel-inclusion differential, composed with the proven linear change. -/
theorem actualRowFixedParameter_jet (c : ActualRowAmbientChart A hA) :
    HasFDerivAt (rowSliceParameter c ∘ (actualRowFixedModelEquiv A hA).symm)
      ((actualRowGramDerivative A).ker.subtypeL.comp
        (actualRowFixedModelEquiv A hA).symm.toContinuousLinearMap) 0 := by
  let L := (actualRowFixedModelEquiv A hA).symm
  have h : HasFDerivAt (rowSliceParameter c) ((actualRowGramDerivative A).ker.subtypeL) (L 0) := by
    rw [map_zero]
    exact actualRowZeroSlice_ambient_jet c
  exact h.comp 0 L.toContinuousLinearMap.hasFDerivAt

/-- Global smoothness of the literal matrix inclusion, checked by the same
actual local Gram slice at each point. -/
theorem actualRowLevel_inclusion_smooth (ι κ : Type*) [Fintype ι] [Fintype κ] [DecidableEq ι] :
    letI := actualRowLevelChartedSpace ι κ
    ContMDiff (𝓘(ℝ,ActualRowFixedModel ι κ)) (𝓘(ℝ,Matrix ι κ ℂ)) ∞
      (Subtype.val : ActualRowZero ι κ → Matrix ι κ ℂ) := by
  letI := actualRowLevelChartedSpace ι κ
  letI := actualRowLevel_isManifold ι κ
  intro z
  let c := actualRowChooseChart z
  let C := actualRowFixedChart c
  let L := (actualRowFixedModelEquiv z.val z.property).symm
  have hz : z ∈ C.source := actualRowChooseChart_source z
  have hz' : C z ∈ C.target := C.map_source hz
  have hCmem : C ∈ maximalAtlas (𝓘(ℝ,ActualRowFixedModel ι κ)) ∞ (ActualRowZero ι κ) := by
    change chartAt (ActualRowFixedModel ι κ) z ∈ _
    exact chart_mem_maximalAtlas z
  have hC : ContMDiffAt (𝓘(ℝ,ActualRowFixedModel ι κ)) (𝓘(ℝ,ActualRowFixedModel ι κ))
      ∞ C z := contMDiffAt_of_mem_maximalAtlas hCmem hz
  have hm : MapsTo L C.target (rowSliceTarget c) := by
    intro u hu
    change u ∈ (actualRowFixedChart c).target at hu
    rwa [actualRowFixedChart_target] at hu
  have hI : ContDiffOn ℝ ∞ (rowSliceParameter c ∘ L) C.target :=
    (actualRowZeroSlice_ambient_smooth c).comp L.contDiff.contDiffOn hm
  have hN := hI.contMDiffOn.contMDiffAt (C.open_target.mem_nhds hz')
  apply (hN.comp z hC).congr_of_eventuallyEq
  filter_upwards [C.open_source.mem_nhds hz] with w hw
  exact (congrArg Subtype.val (C.left_inv hw)).symm.trans
    (actualRowFixedChart_symm_value c (C w) (C.map_source hw))

#print axioms actualRowFixedChart_transition_smooth
#print axioms actualRowChooseChart_source
#print axioms actualRowLevelChartedSpace
#print axioms actualRowLevel_isManifold
#print axioms actualRowFixedParameter_jet
#print axioms actualRowLevel_inclusion_smooth
end CannasHarness.Smooth.HW20ActualRowAtlas
