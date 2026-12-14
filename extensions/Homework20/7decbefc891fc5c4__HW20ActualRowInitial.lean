import CannasHarness.HW20ActualRowAtlas
import Mathlib.Geometry.Manifold.ContMDiff.Atlas
import Mathlib.Geometry.Manifold.ContMDiff.NormedSpace

/-! Ambient detection of smoothness on the original HW20(1) row level and
its previously proved native Gram atlas. Each actual chosen chart reads
a real linear projection of the ambient displacement on its true open. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 430000

noncomputable section

open Function Set Topology IsManifold
open scoped Matrix Matrix.Norms.Elementwise ContDiff Manifold

namespace CannasHarness.Smooth.HW20ActualRowInitial

open CannasHarness.Smooth.HW20ActualRowLevel
open CannasHarness.Smooth.HW20ActualRowSlice
open CannasHarness.Smooth.HW20ActualRowFixedModel
open CannasHarness.Smooth.HW20ActualRowAtlas

variable {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι]
variable {N H E : Type*} [TopologicalSpace N] [TopologicalSpace H]
  [ChartedSpace H N] [NormedAddCommGroup E] [NormedSpace ℝ E]
local notation "Z" => ActualRowZero ι κ
local notation "R" => Matrix ι κ ℂ
local notation "M" => ActualRowFixedModel ι κ
local notation "IR" => 𝓘(ℝ,R)
local notation "IM" => 𝓘(ℝ,M)

/-- Smoothness lifts to the genuine row zero level from its actual ambient
matrices; no smoothness axiom about a corestriction is assumed. -/
theorem actualRowLevel_contMDiff_of_ambient (I : ModelWithCorners ℝ E H) (f : N → Z)
    (hf : ContMDiff I IR ∞ (Subtype.val ∘ f)) :
    letI := actualRowLevelChartedSpace ι κ
    ContMDiff I IM ∞ f := by
  letI := actualRowLevelChartedSpace ι κ
  letI := actualRowLevel_isManifold ι κ
  intro x
  let z := f x
  let c := actualRowChooseChart z
  let C := actualRowFixedChart c
  let A := z.val
  let P := actualRowTangentProject A z.property
  let L := actualRowFixedModelEquiv A z.property
  let d : N → M := fun y ↦ L (P ((f y).val - A))
  have hz : z ∈ C.source := actualRowChooseChart_source z
  have hCd : ∀ u : Z, C u = L (P (u.val - A)) := by
    intro u
    rw [show C = actualRowFixedChart c from rfl, actualRowFixedChart_apply]
    change L ((c.chart u.val).1) = L (P (u.val - A))
    have he := congrFun c.formula u.val
    change c.chart u.val = actualRowAmbientCoordinates A z.property u.val at he
    rw [he]
    rfl
  have hA : A ∈ c.chart.source := c.center_source
  have hev : ∀ᶠ y in 𝓝 x, (f y).val ∈ c.chart.source :=
    (hf x).continuousAt (c.chart.open_source.mem_nhds hA)
  have hd : ContMDiff I IM ∞ d := by
    have hs₀ : ContDiff ℝ ∞ (fun B : R ↦ B - A) := contDiff_id.sub contDiff_const
    have hs : ContMDiff I IR ∞ (fun y ↦ (f y).val - A) := hs₀.contMDiff.comp hf
    exact (L.contDiff.contMDiff).comp (P.contDiff.contMDiff.comp hs)
  have hCmem : C ∈ maximalAtlas IM ∞ Z := by
    change chartAt M z ∈ _
    exact chart_mem_maximalAtlas z
  have hCd0 : d x = C z := (hCd z).symm
  have hinv : ContMDiffAt IM IM ∞ C.symm (d x) := by
    rw [hCd0]
    exact (contMDiffOn_symm_of_mem_maximalAtlas hCmem).contMDiffAt
      (C.open_target.mem_nhds (C.map_source hz))
  apply (hinv.comp x (hd x)).congr_of_eventuallyEq
  filter_upwards [hev] with y hy
  have hys : f y ∈ C.source := by
    change f y ∈ (actualRowFixedChart c).source
    rw [actualRowFixedChart_source]
    exact hy
  change f y = C.symm (d y)
  change f y = C.symm (L (P ((f y).val - A)))
  rw [← hCd (f y),C.left_inv hys]

theorem actualRowLevel_contMDiff_iff_ambient (I : ModelWithCorners ℝ E H) (f : N → Z) :
    letI := actualRowLevelChartedSpace ι κ
    ContMDiff I IM ∞ f ↔ ContMDiff I IR ∞ (Subtype.val ∘ f) := by
  letI := actualRowLevelChartedSpace ι κ
  constructor
  · exact fun hf => (actualRowLevel_inclusion_smooth ι κ).comp hf
  · exact actualRowLevel_contMDiff_of_ambient I f

#print axioms actualRowLevel_contMDiff_of_ambient
#print axioms actualRowLevel_contMDiff_iff_ambient
end CannasHarness.Smooth.HW20ActualRowInitial
