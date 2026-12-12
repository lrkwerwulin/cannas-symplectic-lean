import CannasHarness.NativeHaarC1Neighborhood

/-! All-order compact-parameter averaging from genuine local smooth
parameter charts. The proof is induction over ALL finite differentiability
orders, using the actual derivative family at each step. It is not an
upgrade from C1 alone, and no all-order averaged derivatives are assumed.
-/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1800000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Filter Topology MeasureTheory
open scoped ContDiff
namespace CannasHarness.Chapter28CompactSmoothParameterAverage
open CannasHarness.NativeSmoothHaarChart
open CannasHarness.NativeMultiChartHaarDerivative
open CannasHarness.NativeHaarC1Neighborhood
open CannasHarness.NativeLocalHaarDerivative

variable {E P G : Type}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup P] [NormedSpace ℝ P]
  [TopologicalSpace G]

/-- The local Euclidean parameter representation is genuinely smooth in
all variables. The compact parameter itself needs only a continuous
coordinate map; separate charts may be used at every parameter point. -/
structure SmoothParameterChart {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (F : E × G → V) (q : E × G) where
  chart : LocalProductChart (P := P) F q
  smooth : ContDiffOn ℝ ∞ chart.F chart.O

variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]

theorem spatialDerivative_contDiffOn {F : E × P → V} {O : Set (E × P)}
    (hO : IsOpen O) (hF : ContDiffOn ℝ ∞ F O) :
    ContDiffOn ℝ ∞ (NativeSmoothHaarChart.spatialDerivative F) O := by
  exact ((contDiffOn_infty_iff_fderiv_of_isOpen hO).mp hF).2.clm_comp contDiffOn_const

/-- Actual differentiation stays within the same smooth parameter chart.
The derivative family's local formula follows from the native derivative
of the ORIGINAL family, not from postulated jets. -/
def SmoothParameterChart.derivative {F : E × G → V} {q : E × G}
    (C : SmoothParameterChart (P := P) F q) :
    SmoothParameterChart (P := P) (sliceDerivative F) q where
  chart :=
    { U := C.chart.U
      Vg := C.chart.Vg
      O := C.chart.O
      hU := C.chart.hU
      hVg := C.chart.hVg
      hO := C.chart.hO
      hx := C.chart.hx
      hg := C.chart.hg
      coordinate := C.chart.coordinate
      hcoord := C.chart.hcoord
      F := NativeSmoothHaarChart.spatialDerivative C.chart.F
      hF := (spatialDerivative_contDiffOn C.chart.hO C.smooth).of_le (by simp)
      hsub := C.chart.hsub
      agrees := fun _ hx _ hg ↦ (chart_slice_hasFDerivAt C.chart hx hg).fderiv }
  smooth := spatialDerivative_contDiffOn C.chart.hO C.smooth

/-- Joint continuity is DERIVED from the local smooth representations. -/
theorem continuousOn_of_smoothParameterCharts (F : E × G → V) {U : Set E}
    (hcharts : ∀ q ∈ U ×ˢ (univ : Set G), Nonempty (SmoothParameterChart (P := P) F q)) :
    ContinuousOn F (U ×ˢ (univ : Set G)) := by
  intro q hq
  obtain ⟨C⟩ := hcharts q hq
  exact (chart_function_continuous C.chart).continuousWithinAt

theorem derivative_charts (F : E × G → V) {U : Set E}
    (hcharts : ∀ q ∈ U ×ˢ (univ : Set G), Nonempty (SmoothParameterChart (P := P) F q)) :
    ∀ q ∈ U ×ˢ (univ : Set G), Nonempty (SmoothParameterChart (P := P) (sliceDerivative F) q) := by
  intro q hq
  obtain ⟨C⟩ := hcharts q hq
  exact ⟨C.derivative⟩

section Average
variable [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
variable (μ : Measure G) [IsFiniteMeasure μ] (hmass : μ univ = 1)
variable {U : Set E} (hU : IsOpen U)

include hU in
/-- Actual first derivative of the actual average, from the compact
parameter domination theorem and derivatives of the actual local charts. -/
theorem hasFDerivAt_smoothParameterAverage (F : E × G → V)
    (hcharts : ∀ q ∈ U ×ˢ (univ : Set G), Nonempty (SmoothParameterChart (P := P) F q))
    {x : E} (hx : x ∈ U) :
    HasFDerivAt (fun x ↦ ∫g, F (x,g) ∂μ) (∫g, sliceDerivative F (x,g) ∂μ) x := by
  apply hasFDerivAt_average_on_open_product μ F (sliceDerivative F) hU hx
  · exact continuousOn_of_smoothParameterCharts F hcharts
  · exact continuousOn_of_smoothParameterCharts (sliceDerivative F) (derivative_charts F hcharts)
  · intro y hy g
    obtain ⟨C⟩ := hcharts (y,g) ⟨hy,mem_univ g⟩
    exact (chart_slice_hasFDerivAt C.chart C.chart.hx C.chart.hg).differentiableAt.hasFDerivAt

include hmass hU in
/-- The induction is polymorphic in the target, so it applies to the
actual operator-valued derivative family at EVERY successive order. -/
private theorem average_contDiff_nat (n : ℕ) :
    ∀ (V : Type) [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V]
      (F : E × G → V),
      (∀ q ∈ U ×ˢ (univ : Set G), Nonempty (SmoothParameterChart (P := P) F q)) →
      ContDiffOn ℝ n (fun x ↦ ∫g, F (x,g) ∂μ) U := by
  induction n with
  | zero =>
      intro V _ _ _ F hcharts
      exact contDiffOn_zero.mpr (continuousOn_average μ hmass F hU
        (continuousOn_of_smoothParameterCharts F hcharts))
  | succ n ih =>
      intro V _ _ _ F hcharts
      have hDcharts := derivative_charts F hcharts
      have hAvgD : ContDiffOn ℝ n (fun x ↦ ∫g, sliceDerivative F (x,g) ∂μ) U :=
        ih (E →L[ℝ] V) (sliceDerivative F) hDcharts
      change ContDiffOn ℝ ((n : WithTop ℕ∞)+1) (fun x ↦ ∫g, F (x,g) ∂μ) U
      apply (contDiffOn_succ_iff_hasFDerivWithinAt_of_uniqueDiffOn hU.uniqueDiffOn).2
      refine ⟨by simp,fun x ↦ ∫g, sliceDerivative F (x,g) ∂μ,hAvgD,?_⟩
      intro x hx
      exact (hasFDerivAt_smoothParameterAverage μ hU F hcharts hx).hasFDerivWithinAt

include hmass hU in
/-- Genuine C-infinity of the actual compact average, with no supplied
averaged jet family and no one-global-chart assumption for the parameter. -/
theorem contDiffOn_smoothParameterAverage [CompleteSpace V] (F : E × G → V)
    (hcharts : ∀ q ∈ U ×ˢ (univ : Set G), Nonempty (SmoothParameterChart (P := P) F q)) :
    ContDiffOn ℝ ∞ (fun x ↦ ∫g, F (x,g) ∂μ) U := by
  apply contDiffOn_infty.mpr
  intro n
  exact average_contDiff_nat μ hmass hU n V F hcharts

end Average
end CannasHarness.Chapter28CompactSmoothParameterAverage
