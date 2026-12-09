import CannasHarness.NativeCompactParametric
import Mathlib.Geometry.Manifold.MFDeriv.Basic

noncomputable section
open Set Filter Topology MeasureTheory
open scoped Manifold
namespace CannasHarness.NativeHaarWeightedDerivative

variable {E G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [Group G] [TopologicalSpace G] [CompactSpace G]
  [MeasurableSpace G] [BorelSpace G]

omit [TopologicalSpace G] [CompactSpace G] [MeasurableSpace G] [BorelSpace G] in
theorem inverse_rep_derivative_cancels (ρ : G →* (E ≃L[ℝ] E)) (g : G) :
    (ρ g).toContinuousLinearMap.comp (ρ g⁻¹).toContinuousLinearMap =
      ContinuousLinearMap.id ℝ E := by
  change (ρ g * ρ g⁻¹).toContinuousLinearMap = ContinuousLinearMap.id ℝ E
  rw [← map_mul, mul_inv_cancel, map_one]
  rfl

/-- Apply the compact dominated-derivative theorem to the representation-
weighted orbit chart. The actual coordinate derivative of the unweighted
orbit at the center is the supplied geometric input. -/
theorem weighted_average_hasFDerivAt_id [CompleteSpace E]
    (ρ : G →* (E ≃L[ℝ] E))
    (hρ : Continuous fun g => (ρ g).toContinuousLinearMap)
    (χ : E × G → E) (D : E × G → E →L[ℝ] E)
    (hχ : Continuous χ) (hD : Continuous D)
    (μ : Measure G) [IsFiniteMeasure μ] (hmass : μ univ = 1)
    (z₀ : E) {s : Set E} (hs : s ∈ 𝓝 z₀)
    (hd : ∀ z ∈ s, ∀ g : G, HasFDerivAt (fun y => χ (y, g)) (D (z, g)) z)
    (hcenter : ∀ g : G, D (z₀, g) = (ρ g⁻¹).toContinuousLinearMap) :
    HasFDerivAt (fun z => ∫ g, ρ g (χ (z, g)) ∂μ) (ContinuousLinearMap.id ℝ E) z₀ := by
  let W : E × G → E →L[ℝ] E := fun q => (ρ q.2).toContinuousLinearMap.comp (D q)
  have hW : Continuous W := (hρ.comp continuous_snd).clm_comp hD
  have hF : Continuous (fun q : E × G => ρ q.2 (χ q)) :=
    (hρ.comp continuous_snd).clm_apply hχ
  have hDiff := NativeCompactParametric.hasFDerivAt_compact_parameter_average μ
    (fun q : E × G => ρ q.2 (χ q)) W hF hW z₀ hs
    (fun z hz g => ((ρ g).toContinuousLinearMap.hasFDerivAt).comp z (hd z hz g))
  have hconstant : (fun g : G => W (z₀, g)) = fun _ : G => ContinuousLinearMap.id ℝ E := by
    funext g
    change (ρ g).toContinuousLinearMap.comp (D (z₀, g)) = ContinuousLinearMap.id ℝ E
    rw [hcenter]
    exact inverse_rep_derivative_cancels ρ g
  rw [hconstant, integral_const, measureReal_def, hmass, ENNReal.toReal_one, one_smul] at hDiff
  exact hDiff

section CenteredCoordinates

variable {M : Type*} [TopologicalSpace M] [ChartedSpace E M]

/-- Center the chosen source and target chart at a common fixed point. -/
def centeredFixedPointChartMap (p : M) (f : M → M) (u : E) : E :=
  let e := extChartAt 𝓘(ℝ, E) p
  let c := e p
  e (f (e.symm (u + c))) - c

/-- For the actual preferred chart at a fixed point, translating the origin
does not alter the model-space matrix of the manifold derivative. -/
theorem centeredFixedPointChart_hasFDerivAt
    {p : M} {f : M → M} (hf : f p = p) {D : E →L[ℝ] E}
    (hD : HasMFDerivAt 𝓘(ℝ, E) 𝓘(ℝ, E) f p D) :
    HasFDerivAt (centeredFixedPointChartMap p f) D 0 := by
  let e := extChartAt 𝓘(ℝ, E) p
  let c := e p
  have hchart : HasFDerivAt (fun u : E => e (f (e.symm u))) D c := by
    have h := hD.2
    change HasFDerivWithinAt (writtenInExtChartAt 𝓘(ℝ, E) 𝓘(ℝ, E) p f) D
      (range (𝓘(ℝ, E))) c at h
    have hr : range (𝓘(ℝ, E)) = (univ : Set E) := range_id
    rw [hr, hasFDerivWithinAt_univ] at h
    simpa only [writtenInExtChartAt, hf, Function.comp_def, e] using h
  have htrans : HasFDerivAt (fun u : E => u + c) (ContinuousLinearMap.id ℝ E) 0 :=
    (hasFDerivAt_id (0 : E)).add_const c
  have hc : HasFDerivAt (fun u : E => e (f (e.symm u))) D ((0 : E) + c) := by
    simpa only [zero_add] using hchart
  change HasFDerivAt (fun u : E => e (f (e.symm (u + c))) - c) D 0
  simpa only [Function.comp_def, ContinuousLinearMap.comp_id]
    using (hc.comp 0 htrans).sub_const c

end CenteredCoordinates

end CannasHarness.NativeHaarWeightedDerivative
