import CannasHarness.NativeMultiChartHaarDerivative

noncomputable section
open Set Filter Topology MeasureTheory

namespace CannasHarness.NativeHaarC1Neighborhood
open NativeLocalHaarDerivative NativeMultiChartHaarDerivative

variable {E V G : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup V] [NormedSpace ℝ V]
  [TopologicalSpace G] [CompactSpace G] [MeasurableSpace G] [BorelSpace G]

omit [NormedSpace ℝ E] in
/-- A jointly continuous integrand on an open spatial chart has a
continuous mass-one average there. Compactness makes the estimate
uniform in the group parameter without a global ambient chart. -/
theorem continuousOn_average (μ : Measure G) [IsFiniteMeasure μ] (hmass : μ univ = 1)
    (D : E × G → V) {U : Set E} (hU : IsOpen U)
    (hD : ContinuousOn D (U ×ˢ (univ : Set G))) :
    ContinuousOn (fun x => ∫ g, D (x,g) ∂μ) U := by
  have intD (x : E) (hx : x ∈ U) : Integrable (fun g => D (x,g)) μ := by
    have hc := hD.comp_continuous (continuous_const.prodMk continuous_id :
      Continuous (fun g : G => (x,g))) (fun g => ⟨hx, mem_univ g⟩)
    exact hc.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  intro x₀ hx₀
  apply ContinuousAt.continuousWithinAt
  refine Metric.tendsto_nhds.mpr (fun ε hε => ?_)
  have hhalf : 0 < ε / 2 := half_pos hε
  have hu : ∀ᶠ x in 𝓝 x₀, ∀ g ∈ (univ : Set G), dist (D (x,g)) (D (x₀,g)) < ε / 2 := by
    apply isCompact_univ.eventually_forall_of_forall_eventually
    intro g hg
    have h₁ := (hD (x₀,g) ⟨hx₀,hg⟩).continuousAt
      ((hU.prod isOpen_univ).mem_nhds ⟨hx₀,hg⟩)
    have h₀ : ContinuousAt (fun q : E × G => D (x₀,q.2)) (x₀,g) := by
      have hh : Continuous (fun q : E × G => (x₀,q.2)) :=
        continuous_const.prodMk continuous_snd
      exact h₁.comp (f := fun q : E × G => (x₀,q.2)) hh.continuousAt
    exact (h₁.dist h₀).eventually_lt continuousAt_const (by simpa using hhalf)
  filter_upwards [hU.mem_nhds hx₀, hu] with x hx hab
  rw [dist_eq_norm_sub, ← integral_sub (intD x hx) (intD x₀ hx₀)]
  have hbound (g : G) : ‖D (x,g) - D (x₀,g)‖ ≤ ε / 2 := by
    have hlt := hab g (mem_univ g)
    rw [dist_eq_norm_sub] at hlt
    exact hlt.le
  have hle := norm_integral_le_of_norm_le_const (μ := μ) (f := fun g => D (x,g) - D (x₀,g))
    (Eventually.of_forall hbound)
  rw [measureReal_def, hmass, ENNReal.toReal_one, mul_one] at hle
  exact hle.trans_lt (half_lt_self hε)


/-- The local differentiation-under-the-integral result yields actual
C¹ regularity once its averaged derivative is shown continuous. -/
theorem contDiffOn_average (μ : Measure G) [IsFiniteMeasure μ] (hmass : μ univ = 1)
    (F : E × G → V) (D : E × G → E →L[ℝ] V)
    {U : Set E} (hU : IsOpen U)
    (hF : ContinuousOn F (U ×ˢ (univ : Set G)))
    (hD : ContinuousOn D (U ×ˢ (univ : Set G)))
    (hd : ∀ x ∈ U, ∀ g : G, HasFDerivAt (fun y => F (y,g)) (D (x,g)) x) :
    ContDiffOn ℝ 1 (fun x => ∫ g, F (x,g) ∂μ) U := by
  have h := (contDiffOn_succ_iff_hasFDerivWithinAt_of_uniqueDiffOn
    (n := 0) (𝕜 := ℝ) (f := fun x => ∫ g, F (x,g) ∂μ) (hU.uniqueDiffOn)).2
  refine h ⟨by simp, fun x => ∫ g, D (x,g) ∂μ,
    contDiffOn_zero.mpr (continuousOn_average μ hmass D hU hD), ?_⟩
  intro x hx
  exact (hasFDerivAt_average_on_open_product μ F D hU hx hF hD hd).hasFDerivWithinAt

/-- Apply the averaged derivative result to the actual base action
covered by multiple coordinate boxes, without extending the charts. -/
theorem weighted_contDiffOn_of_local_charts {P : Type*}
    [NormedAddCommGroup P] [NormedSpace ℝ P] [Group G]
    (ρ : G →* (E ≃L[ℝ] E)) (hρ : Continuous fun g => (ρ g).toContinuousLinearMap)
    (χ : E × G → E) (μ : Measure G) [IsFiniteMeasure μ] (hmass : μ univ = 1)
    {U : Set E} (hU : IsOpen U)
    (charts : ∀ q ∈ U ×ˢ (univ : Set G), Nonempty (LocalProductChart (P := P) χ q)) :
    ContDiffOn ℝ 1 (fun x => ∫ g, ρ g (χ (x,g)) ∂μ) U := by
  let R : E × G → E →L[ℝ] E := fun q => (ρ q.2).toContinuousLinearMap
  have hR : Continuous R := hρ.comp continuous_snd
  have hχ : ContinuousOn χ (U ×ˢ (univ : Set G)) := by
    intro q hq
    obtain ⟨C⟩ := charts q hq
    exact (chart_function_continuous C).continuousWithinAt
  have hS : ContinuousOn (sliceDerivative χ) (U ×ˢ (univ : Set G)) := by
    intro q hq
    obtain ⟨C⟩ := charts q hq
    exact (chart_spatial_continuous C).continuousWithinAt
  apply contDiffOn_average μ hmass (fun q => ρ q.2 (χ q))
    (fun q => (R q).comp (sliceDerivative χ q)) hU
    (hR.continuousOn.clm_apply hχ) (hR.continuousOn.clm_comp hS)
  intro x hx g
  obtain ⟨C⟩ := charts (x,g) ⟨hx, mem_univ g⟩
  have hd := chart_slice_hasFDerivAt C C.hx C.hg
  have h := ((ρ g).toContinuousLinearMap.hasFDerivAt).comp x hd
  rw [← hd.fderiv] at h
  exact h

end CannasHarness.NativeHaarC1Neighborhood
