import CannasHarness.Chapter28NativeCompactParameterCharts

/-! Restrict an actual native smooth ambient parameter family to a merely
continuous parameter map. The restricted parameter need not have ANY
manifold/Lie-group structure. Continuous operator weights are included
as extra continuous coordinates, not relabeled as smooth parameters. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 2000000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Filter Topology MeasureTheory
open scoped ContDiff Manifold
namespace CannasHarness.Chapter28RestrictedNativeParameterCharts
open CannasHarness.NativeMultiChartHaarDerivative
open CannasHarness.Chapter28CompactSmoothParameterAverage
variable {E P V W G K : Type}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup W] [NormedSpace ℝ W]
  [TopologicalSpace G] [ChartedSpace P G] [IsManifold 𝓘(ℝ,P) ∞ G]
  [TopologicalSpace K]

/-- True local Euclidean smooth representations after continuous
restriction from an ambient native manifold; no restricted atlas is
supplied or fabricated, and only the actual open family domain is used. -/
theorem exists_restrictedNativeParameterChart
    (F : E × G → V) {O : Set (E × G)} (hO : IsOpen O)
    (hF : ContMDiffOn ((𝓘(ℝ,E)).prod 𝓘(ℝ,P)) 𝓘(ℝ,V) ∞ F O)
    (j : K → G) (hj : Continuous j) (q : E × K) (hq : (q.1,j q.2) ∈ O) :
    Nonempty (SmoothParameterChart (P := P) (fun z : E × K ↦ F (z.1,j z.2)) q) := by
  obtain ⟨U,T,hU,hT,hx,hg,hUT⟩ := isOpen_prod_iff.mp hO q.1 (j q.2) hq
  let c := chartAt P (j q.2)
  let B : Set K := j ⁻¹' (T ∩ c.source)
  let D : Set (E × P) := U ×ˢ (c.target ∩ c.symm ⁻¹' T)
  let f : E × P → V := fun z ↦ F (z.1,c.symm z.2)
  have hD : IsOpen D := hU.prod (c.isOpen_inter_preimage_symm hT)
  have hJ : ContMDiffOn ((𝓘(ℝ,E)).prod 𝓘(ℝ,P)) ((𝓘(ℝ,E)).prod 𝓘(ℝ,P)) ∞
      (fun z : E × P ↦ (z.1,c.symm z.2)) D :=
    contMDiffOn_fst.prodMk (contMDiffOn_chart_symm.comp contMDiffOn_snd (fun _ hz ↦ hz.2.1))
  have hNative : ContMDiffOn ((𝓘(ℝ,E)).prod 𝓘(ℝ,P)) 𝓘(ℝ,V) ∞ f D :=
    hF.comp hJ (fun z hz ↦ hUT ⟨hz.1,hz.2.2⟩)
  have hf : ContDiffOn ℝ ∞ f D := by
    rw [← modelWithCornersSelf_prod,chartedSpaceSelf_prod] at hNative
    exact hNative.contDiffOn
  refine ⟨⟨{
    U := U
    Vg := B
    O := D
    hU := hU
    hVg := (hT.inter c.open_source).preimage hj
    hO := hD
    hx := hx
    hg := ⟨hg,mem_chart_source P (j q.2)⟩
    coordinate := fun k ↦ c (j k)
    hcoord := c.continuousOn.comp hj.continuousOn (fun _ hk ↦ hk.2)
    F := f
    hF := hf.of_le (by simp)
    hsub := ?_
    agrees := ?_ },hf⟩⟩
  · intro x hx k hk
    refine ⟨hx,c.map_source hk.2,?_⟩
    change c.symm (c (j k)) ∈ T
    rw [c.left_inv hk.2]
    exact hk.1
  · intro x _hx k hk
    change F (x,j k) = F (x,c.symm (c (j k)))
    rw [c.left_inv hk.2]

omit [TopologicalSpace G] [ChartedSpace P G] [IsManifold 𝓘(ℝ,P) ∞ G] in
/-- Multiplying by a merely CONTINUOUS compact-parameter operator still
gives genuine all-order spatial charts: the operator is appended to
the continuous coordinate map and the local formula is bilinear. -/
def continuousOperatorChart
    {F : E × K → V} {q : E × K} (C : SmoothParameterChart (P := P) F q)
    (A : K → V →L[ℝ] W) (hA : Continuous A) :
    SmoothParameterChart (P := P × (V →L[ℝ] W)) (fun z : E × K ↦ A z.2 (F z)) q := by
  let π : E × (P × (V →L[ℝ] W)) → E × P := fun z ↦ (z.1,z.2.1)
  let O := π ⁻¹' C.chart.O
  have hπ : ContDiff ℝ ∞ π := contDiff_fst.prodMk (contDiff_fst.comp contDiff_snd)
  let f : E × (P × (V →L[ℝ] W)) → W := fun z ↦ z.2.2 (C.chart.F (π z))
  have hf : ContDiffOn ℝ ∞ f O :=
    ((contDiff_snd.comp contDiff_snd).contDiffOn).clm_apply
      (C.smooth.comp hπ.contDiffOn (fun _ hz ↦ hz))
  refine ⟨{
    U := C.chart.U
    Vg := C.chart.Vg
    O := O
    hU := C.chart.hU
    hVg := C.chart.hVg
    hO := C.chart.hO.preimage hπ.continuous
    hx := C.chart.hx
    hg := C.chart.hg
    coordinate := fun k ↦ (C.chart.coordinate k,A k)
    hcoord := C.chart.hcoord.prodMk hA.continuousOn
    F := f
    hF := hf.of_le (by simp)
    hsub := fun x hx k hk ↦ C.chart.hsub x hx k hk
    agrees := ?_ },hf⟩
  intro x hx k hk
  change A k (F (x,k)) = A k (C.chart.F (x,C.chart.coordinate k))
  rw [C.chart.agrees x hx k hk]

omit [TopologicalSpace G] [ChartedSpace P G] [IsManifold 𝓘(ℝ,P) ∞ G] in
/-- Actual all-order compact average with continuous operator weights.
Only the continuous restriction charts carry the parameter dependence;
no differentiability of the compact parameter is a hypothesis. -/
theorem contDiffOn_continuously_weighted_parameter_average
    [CompactSpace K] [MeasurableSpace K] [BorelSpace K] [CompleteSpace W]
    (μ : Measure K) [IsFiniteMeasure μ] (hmass : μ univ = 1)
    (F : E × K → V) {U : Set E} (hU : IsOpen U)
    (hcharts : ∀ q ∈ U ×ˢ (univ : Set K), Nonempty (SmoothParameterChart (P := P) F q))
    (A : K → V →L[ℝ] W) (hA : Continuous A) :
    ContDiffOn ℝ ∞ (fun x ↦ ∫ k, A k (F (x,k)) ∂μ) U := by
  refine contDiffOn_smoothParameterAverage (E := E) (V := W) (G := K)
    (P := P × (V →L[ℝ] W)) μ hmass hU (fun z : E × K ↦ A z.2 (F z)) ?_
  intro q hq
  obtain ⟨C⟩ := hcharts q hq
  exact ⟨continuousOperatorChart C A hA⟩

end CannasHarness.Chapter28RestrictedNativeParameterCharts
