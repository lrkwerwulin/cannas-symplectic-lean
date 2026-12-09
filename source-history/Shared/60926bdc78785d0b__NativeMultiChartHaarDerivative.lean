import CannasHarness.NativeSmoothHaarChart

noncomputable section
open Set Filter Topology MeasureTheory

namespace CannasHarness.NativeMultiChartHaarDerivative
open NativeSmoothHaarChart

variable {E P V G : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [TopologicalSpace G]

/-- Canonical derivative of the spatial slice, independent of parameter charts. -/
def sliceDerivative (χ : E × G → V) (q : E × G) : E →L[ℝ] V :=
  fderiv ℝ (fun x => χ (x,q.2)) q.1

/-- Smooth local coordinate representation on an open spatial and group box. -/
structure LocalProductChart (χ : E × G → V) (q : E × G) where
  U : Set E
  Vg : Set G
  O : Set (E × P)
  hU : IsOpen U
  hVg : IsOpen Vg
  hO : IsOpen O
  hx : q.1 ∈ U
  hg : q.2 ∈ Vg
  coordinate : G → P
  hcoord : ContinuousOn coordinate Vg
  F : E × P → V
  hF : ContDiffOn ℝ 1 F O
  hsub : ∀ x ∈ U, ∀ g ∈ Vg, (x, coordinate g) ∈ O
  agrees : ∀ x ∈ U, ∀ g ∈ Vg, χ (x,g) = F (x,coordinate g)

variable {χ : E × G → V} {q : E × G}

theorem chart_slice_hasFDerivAt (C : LocalProductChart (P := P) χ q)
    {x : E} (hx : x ∈ C.U) {g : G} (hg : g ∈ C.Vg) :
    HasFDerivAt (fun y => χ (y,g)) (spatialDerivative C.F (x,C.coordinate g)) x := by
  have hmem := C.hsub x hx g hg
  refine (hasFDerivAt_spatialSlice
    ((C.hF.differentiableOn_one _ hmem).differentiableAt (C.hO.mem_nhds hmem))).congr_of_eventuallyEq ?_
  filter_upwards [C.hU.mem_nhds hx] with y hy using C.agrees y hy g hg

theorem chart_spatial_continuous (C : LocalProductChart (P := P) χ q) :
    ContinuousAt (sliceDerivative χ) q := by
  let D : E × G → E × P := fun p => (p.1, C.coordinate p.2)
  have hD : ContinuousAt D q :=
    continuousAt_fst.prodMk ((C.hcoord.continuousAt (C.hVg.mem_nhds C.hg)).comp continuousAt_snd)
  have hcont : ContinuousAt (spatialDerivative C.F ∘ D) q :=
    ((continuousOn_spatialDerivative C.hO C.hF).continuousAt
      (C.hO.mem_nhds (C.hsub q.1 C.hx q.2 C.hg))).comp (f := D) hD
  refine hcont.congr_of_eventuallyEq ?_
  filter_upwards [(C.hU.prod C.hVg).mem_nhds ⟨C.hx,C.hg⟩] with p hp
  exact (chart_slice_hasFDerivAt C hp.1 hp.2).fderiv

theorem chart_function_continuous (C : LocalProductChart (P := P) χ q) :
    ContinuousAt χ q := by
  let D : E × G → E × P := fun p => (p.1, C.coordinate p.2)
  have hD : ContinuousAt D q :=
    continuousAt_fst.prodMk ((C.hcoord.continuousAt (C.hVg.mem_nhds C.hg)).comp continuousAt_snd)
  have hcont : ContinuousAt (C.F ∘ D) q :=
    (C.hF.continuousOn.continuousAt
      (C.hO.mem_nhds (C.hsub q.1 C.hx q.2 C.hg))).comp (f := D) hD
  refine hcont.congr_of_eventuallyEq ?_
  filter_upwards [(C.hU.prod C.hVg).mem_nhds ⟨C.hx,C.hg⟩] with p hp
  exact C.agrees p.1 hp.1 p.2 hp.2

/-- Averaging requires local coordinates near each parameter, not one
ambient chart containing the whole compact group. -/
theorem weighted_average_of_local_charts [Group G] [CompactSpace G]
    [MeasurableSpace G] [BorelSpace G] [CompleteSpace E]
    (ρ : G →* (E ≃L[ℝ] E))
    (hρ : Continuous fun g => (ρ g).toContinuousLinearMap)
    (χ : E × G → E) (μ : Measure G) [IsFiniteMeasure μ] (hmass : μ univ = 1)
    {U : Set E} (hU : IsOpen U) {z : E} (hz : z ∈ U)
    (charts : ∀ q ∈ U ×ˢ (univ : Set G), Nonempty (LocalProductChart (P := P) χ q))
    (hcenter : ∀ g : G, sliceDerivative χ (z,g) = (ρ g⁻¹).toContinuousLinearMap) :
    HasFDerivAt (fun x => ∫ g, ρ g (χ (x,g)) ∂μ) (ContinuousLinearMap.id ℝ E) z := by
  apply NativeLocalHaarDerivative.weighted_average_hasFDerivAt_id_on_open_product
    ρ hρ χ (sliceDerivative χ) μ hmass hU hz
  · intro q hq
    obtain ⟨C⟩ := charts q hq
    exact (chart_function_continuous C).continuousWithinAt
  · intro q hq
    obtain ⟨C⟩ := charts q hq
    exact (chart_spatial_continuous C).continuousWithinAt
  · intro x hx g
    obtain ⟨C⟩ := charts (x,g) ⟨hx, mem_univ g⟩
    exact (chart_slice_hasFDerivAt C C.hx C.hg).differentiableAt.hasFDerivAt
  · exact hcenter

end CannasHarness.NativeMultiChartHaarDerivative
