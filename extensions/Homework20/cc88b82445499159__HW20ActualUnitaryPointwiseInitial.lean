import CannasHarness.HW20ActualUnitaryRows
import Mathlib.Geometry.Manifold.ContMDiff.Atlas
import Mathlib.Geometry.Manifold.ContMDiff.NormedSpace

/-! Local smooth corestriction into the actual U(k) square Gram atlas.
The actual chart of this same unitary carrier is read by applying the
literal linear slice coordinate to its ambient square matrix. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 720000

noncomputable section
open Function Set Filter Topology IsManifold
open scoped Matrix Matrix.Norms.Elementwise ContDiff Manifold

namespace CannasHarness.Smooth.HW20ActualUnitaryPointwiseInitial

open CannasHarness.Smooth.HW20ActualRowLevel
open CannasHarness.Smooth.HW20ActualRowSlice
open CannasHarness.Smooth.HW20ActualRowFixedModel
open CannasHarness.Smooth.HW20ActualRowAtlas
open CannasHarness.Smooth.HW20ActualUnitaryRows

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
local notation "G" => (Matrix.unitaryGroup ι ℂ)
local notation "S" => Matrix ι ι ℂ
local notation "M" => ActualRowFixedModel ι ι
local notation "IS" => (𝓘(ℝ,S))
local notation "IM" => (𝓘(ℝ,M))
local instance unitaryCharted : ChartedSpace M G := actualUnitaryGramChartedSpace ι

variable {X H E : Type*} [TopologicalSpace X] [TopologicalSpace H]
  [ChartedSpace H X] [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- At a point, the verified native square Gram atlas detects actual
unitary-valued smoothness from the ambient matrix, without a general
smooth-subtype axiom or an independent atlas. -/
theorem actualUnitary_contMDiffAt_of_ambient (I : ModelWithCorners ℝ E H)
    (f : X → G) (x : X)
    (hf : ContMDiffAt I IS ∞ (fun y ↦ (f y).val) x) :
    ContMDiffAt I IM ∞ f x := by
  letI := actualUnitaryGram_isManifold (ι := ι)
  let z := actualUnitarySquare (f x)
  let c := actualRowChooseChart z
  let C := actualUnitaryGramChart (actualRowFixedChart c)
  let B := z.val
  let P := actualRowTangentProject B z.property
  let L := actualRowFixedModelEquiv B z.property
  let coord : X → M := fun y ↦ L (P ((f y).val-B))
  have hCsource (u : G) : u ∈ C.source ↔ u.val ∈ c.chart.source := by
    change actualUnitarySquare u ∈ (actualRowFixedChart c).source ↔ _
    exact (Set.ext_iff.mp (actualRowFixedChart_source c) (actualUnitarySquare u)).trans Iff.rfl
  have hB : (f x).val ∈ c.chart.source := c.center_source
  have hz : f x ∈ C.source := (hCsource (f x)).mpr hB
  have hCcoord (u : G) : C u = L (P (u.val-B)) := by
    change actualRowFixedChart c (actualUnitarySquare u) = _
    rw [actualRowFixedChart_apply]
    change L ((c.chart u.val).1) = _
    have h := congrFun c.formula u.val
    change c.chart u.val = actualRowAmbientCoordinates B z.property u.val at h
    rw [h]
    rfl
  have hev : ∀ᶠ y in 𝓝 x, (f y).val ∈ c.chart.source :=
    hf.continuousAt (c.chart.open_source.mem_nhds hB)
  have hSubtract : ContDiff ℝ ∞ (fun A : S ↦ A-B) := contDiff_id.sub contDiff_const
  have hShift : ContMDiffAt I IS ∞ (fun y ↦ (f y).val-B) x :=
    (hSubtract.contMDiff ((f x).val)).comp x hf
  have hc : ContMDiffAt I IM ∞ coord x :=
    (L.contDiff.contMDiff (P ((f x).val-B))).comp x
      ((P.contDiff.contMDiff ((f x).val-B)).comp x hShift)
  have hCn : C ∈ maximalAtlas IM ∞ G := by
    change chartAt M (f x) ∈ _
    exact chart_mem_maximalAtlas (f x)
  have hcoord : coord x = C (f x) := (hCcoord (f x)).symm
  have hinv : ContMDiffAt IM IM ∞ C.symm (coord x) := by
    rw [hcoord]
    exact contMDiffAt_symm_of_mem_maximalAtlas hCn (C.map_source hz)
  apply (hinv.comp x hc).congr_of_eventuallyEq
  filter_upwards [hev] with y hy
  change f y = C.symm (L (P ((f y).val-B)))
  rw [← hCcoord (f y),C.left_inv ((hCsource (f y)).mpr hy)]

/-- Honest open-domain version used by the actual principal coordinate. -/
theorem actualUnitary_contMDiffOn_of_ambient (I : ModelWithCorners ℝ E H)
    (f : X → G) (U : Set X) (hU : IsOpen U)
    (hf : ContMDiffOn I IS ∞ (fun y ↦ (f y).val) U) :
    ContMDiffOn I IM ∞ f U := by
  intro x hx
  exact (actualUnitary_contMDiffAt_of_ambient I f x
    (hf.contMDiffAt (hU.mem_nhds hx))).contMDiffWithinAt

#print axioms actualUnitary_contMDiffAt_of_ambient
#print axioms actualUnitary_contMDiffOn_of_ambient
end CannasHarness.Smooth.HW20ActualUnitaryPointwiseInitial
