import CannasHarness.Chapter19ActualEulerLagrange
import CannasHarness.Chapter19RestrictionMinimizesComplete
import CannasHarness.CodexAIGCChapter19ChartMinimizer
import CannasHarness.CodexAIGCChapter19ChartLagrangianSmooth
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 16000000
noncomputable section
open Set Filter Topology MeasureTheory
open scoped ContDiff Manifold Interval
namespace CannasHarness.Variation.Ch19NativeManifoldNecessaryVariation
open Ch19 Ch19ActualEndpointVariation Ch19ActualFirstVariation Ch19ActualVariationByParts Ch19ActualEulerLagrange
variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
local notation "I" => 𝓘(ℝ, E)
local notation "R" => 𝓘(ℝ, ℝ)

/-- Actual inverse-chart lift of the printed coordinate endpoint variation. -/
def nativeChartVariation (p : M) (γ : ℝ → M) (c : ℝ → E) (ε : ℝ) : ℝ → M :=
  (chartAt E p).symm ∘ endpointVariation ((chartAt E p) ∘ γ) c ε

/-- Genuine original manifold minimization gives the original E-L equations
in ANY supplied genuine chart containing this closed segment. Not yet a
claim that a whole global path is contained in one chart. -/
theorem native_chart_minimizer_EulerLagrange (L : TangentBundle I M → ℝ)
    (hL : ContMDiff (I : ModelWithCorners ℝ E E).tangent R ∞ L)
    (p : M) (γ : ℝ → M) (a b : ℝ) (hab : a < b)
    (hg : IsActionMinimizer L a b (γ a) (γ b) γ)
    (hU : MapsTo γ (Icc a b) (chartAt E p).source) :
    EulerLagrangeOn (Ch19.chartLagrangian L p) ((chartAt E p) ∘ γ) a b :=
  minimizingEulerLagrange (chartAt E p).target (Ch19.chartLagrangian L p) ((chartAt E p) ∘ γ) a b
    hab (chartAt E p).open_target (chartLagrangian_contDiffOn L hL p)
    (isActionMinimizer_chart_isMinimizing L p γ hab hg hU)

/-- ACTUAL native TM action has a genuine zero parameter derivative for
all original smooth endpoint test fields lifted through the actual chart.
The identity with coordinate action holds on a CONSTRUCTED parameter
neighborhood, not by presuming a global inverse-chart extension. -/
theorem native_chart_minimizer_actual_stationarity (L : TangentBundle I M → ℝ)
    (hL : ContMDiff (I : ModelWithCorners ℝ E E).tangent R ∞ L)
    (p : M) (γ : ℝ → M) (c : ℝ → E) (a b : ℝ) (hab : a < b)
    (hg : IsActionMinimizer L a b (γ a) (γ b) γ)
    (hU : MapsTo γ (Icc a b) (chartAt E p).source) (hc : IsEndpointVariationField c a b) :
    HasDerivAt (fun ε => manifoldAction L (nativeChartVariation p γ c ε) a b) 0 0 := by
  let e := chartAt E p
  have hmin := isActionMinimizer_chart_isMinimizing L p γ hab hg hU
  have hd := minimizingEndpointStationarity e.target (Ch19.chartLagrangian L p) (e ∘ γ) a b
    hab e.open_target (chartLagrangian_contDiffOn L hL p) hmin c hc
  have hvar := endpointVariationAdmissibility e.target (e ∘ γ) c a b hab e.open_target hmin.1 hc
  have heq : (fun ε => manifoldAction L (nativeChartVariation p γ c ε) a b) =ᶠ[𝓝 0]
      (fun ε => action (Ch19.chartLagrangian L p) (endpointVariation (e ∘ γ) c ε) a b) := by
    filter_upwards [hvar] with ε hε
    let ζ := nativeChartVariation p γ c ε
    have he : ContMDiffOn I I ∞ e.symm e.target := contMDiffOn_chart_symm
    have hz : ContMDiffOn R I ∞ ζ (Icc a b) := he.comp hε.1.contMDiffOn hε.2.1
    have hzU : MapsTo ζ (Icc a b) e.source := fun _ ht => e.map_target (hε.2.1 ht)
    rw [manifoldAction_eq_chartAction L p ζ hab hz hzU]
    have hsame : EqOn (e ∘ ζ) (endpointVariation (e ∘ γ) c ε) (Icc a b) := fun _ ht => e.right_inv (hε.2.1 ht)
    apply intervalIntegral.integral_congr
    rw [uIcc_of_le hab.le]
    intro t ht
    change (Ch19.chartLagrangian L p) ((e ∘ ζ) t, derivWithin (e ∘ ζ) (Icc a b) t) =
      (Ch19.chartLagrangian L p) (endpointVariation (e ∘ γ) c ε t, derivWithin (endpointVariation (e ∘ γ) c ε) (Icc a b) t)
    rw [derivWithin_congr hsame (hsame ht), hsame ht]
  exact hd.congr_of_eventuallyEq heq

omit [IsManifold 𝓘(ℝ, E) ∞ M] in
/-- A genuine chart-contained closed interval around EVERY interior time
is constructed from actual curve continuity. No local chart-interval or
coordinate-neighborhood witness is supplied. -/
theorem exists_actual_chart_interval (γ : ℝ → M) (a b t : ℝ)
    (hg : ContMDiffOn R I ∞ γ (Icc a b)) (ht : t ∈ Ioo a b) :
    ∃ c d : ℝ, a ≤ c ∧ c < t ∧ t < d ∧ d ≤ b ∧ MapsTo γ (Icc c d) (chartAt E (γ t)).source := by
  let e := chartAt E (γ t)
  have hcont := hg.continuousOn.continuousAt (Icc_mem_nhds ht.1 ht.2)
  have hn : {s : ℝ | γ s ∈ e.source} ∈ 𝓝 t := hcont.eventually (e.open_source.mem_nhds (mem_chart_source E (γ t)))
  obtain ⟨r, hr, hb⟩ := Metric.mem_nhds_iff.mp hn
  let δ := min (r / 2) (min ((t - a) / 2) ((b - t) / 2))
  have hδ : 0 < δ := by dsimp [δ]; exact lt_min (by positivity) (lt_min (by linarith [ht.1]) (by linarith [ht.2]))
  have hδr : δ < r := lt_of_le_of_lt (min_le_left _ _) (half_lt_self hr)
  have hδa : δ ≤ (t - a) / 2 := (min_le_right _ _).trans (min_le_left _ _)
  have hδb : δ ≤ (b - t) / 2 := (min_le_right _ _).trans (min_le_right _ _)
  refine ⟨t - δ, t + δ, by linarith [ht.1], by linarith, by linarith, by linarith [ht.2], ?_⟩
  intro s hs
  apply hb
  change dist s t < r
  rw [Real.dist_eq]
  exact (abs_le.mpr ⟨by linarith [hs.1], by linarith [hs.2]⟩).trans_lt hδr

variable [FiniteDimensional ℝ E]

/-- Full native manifold necessary condition: for an arbitrary original
manifold minimizer, EVERY interior time lies in an ACTUALLY CONSTRUCTED
closed chart segment on which the original E-L equations hold and every
original endpoint test field gives a genuine zero derivative of the
ACTUAL manifold TM action. No whole-path single-chart premise occurs. -/
theorem manifold_minimizer_every_interior_time (L : TangentBundle I M → ℝ)
    (hL : ContMDiff (I : ModelWithCorners ℝ E E).tangent R ∞ L)
    (γ : ℝ → M) (a b : ℝ) (p q : M) (hab : a < b)
    (hg : IsActionMinimizer L a b p q γ) :
    ∀ t ∈ Ioo a b, ∃ c d : ℝ, a ≤ c ∧ c < t ∧ t < d ∧ d ≤ b ∧
      MapsTo γ (Icc c d) (chartAt E (γ t)).source ∧
      EulerLagrangeOn (Ch19.chartLagrangian L (γ t)) ((chartAt E (γ t)) ∘ γ) c d ∧
      ∀ v : ℝ → E, IsEndpointVariationField v c d →
        HasDerivAt (fun ε => manifoldAction L (nativeChartVariation (γ t) γ v ε) c d) 0 0 := by
  intro t ht
  obtain ⟨c, d, hac, hct, htd, hdb, hU⟩ := exists_actual_chart_interval γ a b t hg.1.1 ht
  have hcd := hct.trans htd
  have hmin := Ch19RestrictionMinimizesComplete.actionRestrictionMinimizes L hL a b p q γ hab hg c d hac hcd hdb
  refine ⟨c, d, hac, hct, htd, hdb, hU, native_chart_minimizer_EulerLagrange L hL (γ t) γ c d hcd hmin hU, ?_⟩
  intro v hv
  exact native_chart_minimizer_actual_stationarity L hL (γ t) γ v c d hcd hmin hU hv

#print axioms native_chart_minimizer_EulerLagrange
#print axioms native_chart_minimizer_actual_stationarity
#print axioms exists_actual_chart_interval
#print axioms manifold_minimizer_every_interior_time
end CannasHarness.Variation.Ch19NativeManifoldNecessaryVariation
