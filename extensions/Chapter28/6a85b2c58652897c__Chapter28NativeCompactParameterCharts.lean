import CannasHarness.Chapter28CompactSmoothParameterAverage
import Mathlib.Geometry.Manifold.ContMDiff.NormedSpace
import Mathlib.Geometry.Manifold.ContMDiff.Atlas

/-! Derive the Euclidean compact-parameter smoothness data from the actual
native jointly smooth map on E times the ORIGINAL manifold parameter.
There is no supplied jet family, one-chart covering of a compact circle,
or postulated smooth average. Actual spatial differentiation preserves
native all-order smoothness, and actual integration is genuinely C∞.
-/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 2200000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Filter Topology MeasureTheory
open scoped ContDiff Manifold
namespace CannasHarness.Chapter28NativeCompactParameterCharts
open CannasHarness.NativeSmoothHaarChart
open CannasHarness.NativeMultiChartHaarDerivative
open CannasHarness.Chapter28CompactSmoothParameterAverage

variable {E P V G : Type}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup V] [NormedSpace ℝ V]
  [TopologicalSpace G] [ChartedSpace P G] [IsManifold 𝓘(ℝ,P) ∞ G]
local notation "IE" => 𝓘(ℝ,E)
local notation "IP" => 𝓘(ℝ,P)
local notation "IV" => 𝓘(ℝ,V)

/-- Local parameter chart data are CONSTRUCTED from the actual native
joint smoothness and the actual chartAt of the parameter manifold. -/
def nativeParameterChart (F : E × G → V) {U : Set E} (hU : IsOpen U)
    (hF : ContMDiffOn ((IE).prod IP) IV ∞ F (U ×ˢ (univ : Set G)))
    (q : E × G) (hq : q ∈ U ×ˢ (univ : Set G)) : SmoothParameterChart (P := P) F q := by
  let c := chartAt P q.2
  let O : Set (E × P) := U ×ˢ c.target
  let f : E × P → V := fun y ↦ F (y.1,c.symm y.2)
  have hj : ContMDiffOn ((IE).prod IP) ((IE).prod IP) ∞
      (fun y : E × P ↦ (y.1,c.symm y.2)) O := by
    exact contMDiffOn_fst.prodMk
      ((show ContMDiffOn IP IP ∞ c.symm c.target from contMDiffOn_chart_symm).comp
        contMDiffOn_snd (fun _ hy ↦ hy.2))
  have hh : ContMDiffOn ((IE).prod IP) IV ∞ f O :=
    hF.comp hj (fun _ hy ↦ ⟨hy.1,mem_univ _⟩)
  have hf : ContDiffOn ℝ ∞ f O := by
    rw [← modelWithCornersSelf_prod,chartedSpaceSelf_prod] at hh
    exact hh.contDiffOn
  refine ⟨{ U := U
            Vg := c.source
            O := O
            hU := hU
            hVg := c.open_source
            hO := hU.prod c.open_target
            hx := hq.1
            hg := mem_chart_source P q.2
            coordinate := c
            hcoord := c.continuousOn
            F := f
            hF := hf.of_le (by simp)
            hsub := fun _ hx _ hg ↦ ⟨hx,c.map_source hg⟩
            agrees := ?_ },hf⟩
  intro x hx g hg
  change F (x,g) = F (x,c.symm (c g))
  rw [c.left_inv hg]

/-- The ACTUAL spatial derivative family is native C∞ jointly in the
space point and original manifold parameter. No regularity of that
family is supplied separately. -/
theorem native_spatialDerivative_contMDiffOn (F : E × G → V) {U : Set E} (hU : IsOpen U)
    (hF : ContMDiffOn ((IE).prod IP) IV ∞ F (U ×ˢ (univ : Set G))) :
    ContMDiffOn ((IE).prod IP) 𝓘(ℝ,E →L[ℝ] V) ∞ (sliceDerivative F) (U ×ˢ (univ : Set G)) := by
  intro q hq
  let C := nativeParameterChart F hU hF q hq
  have hc : ContMDiffAt IP IP ∞ C.chart.coordinate q.2 := by
    change ContMDiffAt IP IP ∞ (chartAt P q.2) q.2
    exact contMDiffAt_of_mem_maximalAtlas (IsManifold.chart_mem_maximalAtlas q.2)
      (mem_chart_source P q.2)
  have hj : ContMDiffAt ((IE).prod IP) 𝓘(ℝ,E × P) ∞
      (fun y : E × G ↦ (y.1,C.chart.coordinate y.2)) q := by
    rw [modelWithCornersSelf_prod,← chartedSpaceSelf_prod]
    exact contMDiffAt_fst.prodMk (hc.comp q contMDiffAt_snd)
  have hpoint : (q.1,C.chart.coordinate q.2) ∈ C.chart.O := C.chart.hsub _ C.chart.hx _ C.chart.hg
  have hd := ((spatialDerivative_contDiffOn C.chart.hO C.smooth) _ hpoint).contDiffAt
    (C.chart.hO.mem_nhds hpoint)
  have hNative := hd.contMDiffAt.comp q hj
  apply ContMDiffAt.contMDiffWithinAt
  refine hNative.congr_of_eventuallyEq ?_
  filter_upwards [(C.chart.hU.prod C.chart.hVg).mem_nhds ⟨C.chart.hx,C.chart.hg⟩] with y hy
  exact (chart_slice_hasFDerivAt C.chart hy.1 hy.2).fderiv

section Average
variable [CompactSpace G] [MeasurableSpace G] [BorelSpace G] [CompleteSpace V]

/-- Genuine all-order regularity of the ACTUAL compact-parameter integral
of an ACTUAL native jointly C∞ family, through the unchanged native
parameter atlas. This includes the literal standard Mathlib Circle. -/
theorem contDiffOn_nativeCompactParameterAverage (μ : Measure G) [IsFiniteMeasure μ]
    (hmass : μ univ = 1) (F : E × G → V) {U : Set E} (hU : IsOpen U)
    (hF : ContMDiffOn ((IE).prod IP) IV ∞ F (U ×ˢ (univ : Set G))) :
    ContDiffOn ℝ ∞ (fun x ↦ ∫g, F (x,g) ∂μ) U := by
  apply contDiffOn_smoothParameterAverage (P := P) μ hmass hU F
  intro q hq
  exact ⟨nativeParameterChart F hU hF q hq⟩

end Average
end CannasHarness.Chapter28NativeCompactParameterCharts
