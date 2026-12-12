import CannasHarness.Chapter06RiemannianFixedEndpointVariation
import CannasHarness.Chapter06RiemannianConstantSpeedRadius
import Mathlib.Analysis.Calculus.LocalExtr.Basic

/-! The actual distance minimizer is orthogonal to every admissible
differentiable center curve. The moving-center geodesics need only be
competitors, not assumed to be themselves minimizing. -/

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1100000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Filter Topology Bundle MeasureTheory
open scoped ContDiff Manifold ENNReal
namespace CannasHarness.Smooth.Ch06RiemannianCoordinates

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M] [T2Space M]
local notation "IE" => 𝓘(ℝ,E)

variable {G : SmoothRiemannianMetric E M} {p : M}

theorem actual_geodesic_competitor_distance_le (A : ActualChartSprayGerm G p)
    {z : E × E} (hz : z ∈ A.unitDomain) :
    originalPiecewiseEDist G ((extChartAt IE p).symm z.1) ((extChartAt IE p).symm (A.exp z))
      ≤ ENNReal.ofReal (Real.sqrt (phaseEnergy (chartGram G p) z)) := by
  let c := extChartAt IE p
  let γ := nativeGeodesicInChart A z
  have hT : Icc (0:ℝ) 1 ⊆ Ioo (-2:ℝ) 2 := fun _ ht => ⟨by linarith [ht.1],by linarith [ht.2]⟩
  have h0 : γ 0 = c.symm z.1 := (nativeGeodesicInChart_initial A hz).1
  have h1 : γ 1 = c.symm (A.exp z) := rfl
  have hzT : z.1 ∈ c.target := by
    have h0' : (0:ℝ) ∈ Ioo (-2:ℝ) 2 := by constructor <;> norm_num
    simpa only [A.unitPhase_initial hz] using A.unitPhase_stays hz h0'
  have hC : OriginalPiecewiseC1 (E := E) γ 0 1 :=
    .segment zero_le_one ((nativeGeodesicInChart_smooth A hz).of_le (by simp) |>.mono hT)
  have hV : ∀ᵐ t ∂(volume.restrict (Ioo (0:ℝ) 1)),
      intrinsicSpeed G γ t = Real.sqrt (phaseEnergy (chartGram G p) z) := by
    filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioo] with t ht
    have hG := nativeGeodesicInChart_metric_energy A hz (hT (mem_Icc_of_Ioo ht))
    exact congrArg Real.sqrt (hG.trans (chartGram_apply G p z.1 z.2 z.2).symm)
  have hL : intrinsicELength G γ 0 1 = ENNReal.ofReal (Real.sqrt (phaseEnergy (chartGram G p) z)) := by
    simpa only [sub_zero,one_mul] using intrinsicELength_of_ae_constant_speed G γ zero_le_one hV
  exact sInf_le ⟨γ,hC,h0,h1,hL.symm⟩

/-- On a genuine open neighborhood of zero, if the actual distance
from the center is locally no larger than the distances from a
differentiable base curve, the initial geodesic velocity is orthogonal
to that base curve's actual tangent direction. -/
theorem actual_short_nearest_along_base_curve (G : SmoothRiemannianMetric E M) (p : M) :
    ∃ (A : ActualChartSprayGerm G p) (B : ActualNormalBall G p A) (W : Set E),
      IsOpen W ∧ (0:E) ∈ W ∧
      ∀ v ∈ W, ∀ (β : ℝ → E) (u : E), HasDerivAt β u 0 → β 0 = extChartAt IE p p →
        (∀ᶠ t in 𝓝 (0:ℝ), originalPiecewiseEDist G p (B.point v) ≤
          originalPiecewiseEDist G ((extChartAt IE p).symm (β t)) (B.point v)) →
        chartGram G p (extChartAt IE p p) v u = 0 := by
  let c := extChartAt IE p
  let q := c p
  let g := chartGram G p
  let h := actual_chart_metric G p
  obtain ⟨A⟩ := exists_actualChartSprayGerm G p
  obtain ⟨B⟩ := exists_actualNormalBall G p A
  obtain ⟨S,hS,hSz,hVar⟩ := A.exists_fixed_endpoint_variations_near_zero h A.zero_in_unitDomain
  let W : Set E := (fun v : E => (q,v)) ⁻¹' S ∩
    (Metric.ball (0:E) B.radius ∩ radialNorm G p ⁻¹' Iio B.barrier)
  have hO : IsOpen W := (hS.preimage (continuous_const.prodMk continuous_id)).inter
    (Metric.isOpen_ball.inter (isOpen_Iio.preimage (radialNorm_continuous G p)))
  have h0W : (0:E) ∈ W := ⟨hSz,⟨by simpa only [Metric.mem_ball,dist_self] using B.radius_pos,
    by simpa only [mem_preimage,mem_Iio,radialNorm_zero] using B.barrier_pos⟩⟩
  refine ⟨A,B,W,hO,h0W,?_⟩
  intro v hv β u hβ hβ0 hNearest
  have hvB : v ∈ Metric.ball (0:E) B.radius := hv.2.1
  have hvδ : radialNorm G p v < B.barrier := hv.2.2
  let z : E × E := (q,v)
  obtain ⟨Z,hZ0,hZ,hEnergy⟩ := hVar z hv.1 β u hβ hβ0
  have hpQ : q ∈ c.target := c.map_source (mem_extChartAt_source p)
  have hPt : c.symm (A.exp z) = B.point v :=
    congrArg c.symm (congrFun B.apply_eq v).symm
  have hdist : originalPiecewiseEDist G p (B.point v) = ENNReal.ofReal (radialNorm G p v) :=
    B.radial_edist_eq hvB hvδ.le
  have hLocal : IsLocalMin (phaseEnergy g ∘ Z) (0:ℝ) := by
    change ∀ᶠ t in 𝓝 (0:ℝ), phaseEnergy g (Z 0) ≤ phaseEnergy g (Z t)
    filter_upwards [hNearest,hZ] with s hNs hZs
    obtain ⟨hsU,hsB,hsEnd⟩ := hZs
    have hGeom := actual_geodesic_competitor_distance_le A hsU
    change originalPiecewiseEDist G (c.symm (Z s).1) (c.symm (A.exp (Z s))) ≤ _ at hGeom
    rw [hsB,hsEnd,hPt] at hGeom
    rw [hdist] at hNs
    have hR := (ENNReal.ofReal_le_ofReal_iff (Real.sqrt_nonneg _)).1 (hNs.trans hGeom)
    have hT : (Z s).1 ∈ c.target := by
      have hs0 : (0:ℝ) ∈ Ioo (-2:ℝ) 2 := by constructor <;> norm_num
      simpa only [A.unitPhase_initial hsU] using A.unitPhase_stays hsU hs0
    have hA : 0 ≤ phaseEnergy g (Z s) := chartGram_nonneg h hT (Z s).2
    have hA0 : 0 ≤ phaseEnergy g z := chartGram_nonneg h hpQ v
    have hh0 : (radialNorm G p v)^2 = phaseEnergy g z := Real.sq_sqrt hA0
    have hh1 : (Real.sqrt (phaseEnergy g (Z s)))^2 = phaseEnergy g (Z s) := Real.sq_sqrt hA
    have hRq := mul_nonneg (sub_nonneg.mpr hR)
      (add_nonneg (Real.sqrt_nonneg (phaseEnergy g (Z s))) (radialNorm_nonneg G p v))
    rw [hZ0]
    nlinarith
  have hZero := hLocal.hasDerivAt_eq_zero hEnergy
  change -2 * g q v u = 0 at hZero
  change g q v u = 0
  linarith

#print axioms actual_geodesic_competitor_distance_le
#print axioms actual_short_nearest_along_base_curve
end CannasHarness.Smooth.Ch06RiemannianCoordinates
