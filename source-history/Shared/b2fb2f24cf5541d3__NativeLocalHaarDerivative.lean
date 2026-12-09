import CannasHarness.NativeHaarWeightedDerivative

noncomputable section
open Set Filter MeasureTheory Topology

namespace CannasHarness.NativeLocalHaarDerivative

/-- Only the open chart window needs to support the jointly continuous
derivative. No continuity is required of the totalization outside it. -/
theorem compact_parameter_bound_on {E V G : Type*} [TopologicalSpace E]
    [NormedAddCommGroup V] [TopologicalSpace G] [CompactSpace G]
    {U : Set E} (hU : IsOpen U) {x₀ : E} (hx₀ : x₀ ∈ U)
    (D : E × G → V) (hD : ContinuousOn D (U ×ˢ (univ : Set G))) :
    ∃ W : Set E, IsOpen W ∧ x₀ ∈ W ∧ W ⊆ U ∧
      ∃ C : ℝ, ∀ x ∈ W, ∀ g : G, ‖D (x,g)‖ ≤ C := by
  let restrict : U × G → E × G := fun q => (q.1.val, q.2)
  have hr : Continuous restrict := (continuous_subtype_val.comp continuous_fst).prodMk continuous_snd
  have hd : Continuous (D ∘ restrict) :=
    hD.comp_continuous hr (fun q => ⟨q.1.property, mem_univ q.2⟩)
  obtain ⟨W, hW, hx, C, hb⟩ :=
    NativeCompactParametric.compact_parameter_bound (D ∘ restrict) hd ⟨x₀,hx₀⟩
  refine ⟨Subtype.val '' W, hU.isOpenMap_subtype_val W hW, ⟨⟨x₀,hx₀⟩, hx, rfl⟩,
    ?_, C, ?_⟩
  · rintro x ⟨y, _, rfl⟩
    exact y.property
  · rintro x ⟨y,hy,rfl⟩ g
    exact hb y hy g

section Integral
variable {E V G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup V] [NormedSpace ℝ V]
  [TopologicalSpace G] [CompactSpace G] [MeasurableSpace G] [BorelSpace G]

theorem hasFDerivAt_average_on_open_product
    (μ : Measure G) [IsFiniteMeasure μ]
    (F : E × G → V) (D : E × G → E →L[ℝ] V)
    {U : Set E} (hU : IsOpen U) {x₀ : E} (hx₀ : x₀ ∈ U)
    (hF : ContinuousOn F (U ×ˢ (univ : Set G)))
    (hD : ContinuousOn D (U ×ˢ (univ : Set G)))
    (hd : ∀ x ∈ U, ∀ g : G, HasFDerivAt (fun y => F (y,g)) (D (x,g)) x) :
    HasFDerivAt (fun x => ∫ g, F (x,g) ∂μ) (∫ g, D (x₀,g) ∂μ) x₀ := by
  obtain ⟨W,hW,hx,hsub,C,hC⟩ := compact_parameter_bound_on hU hx₀ D hD
  have iF (x : E) (hx' : x ∈ U) : Integrable (fun g => F (x,g)) μ := by
    have hc := hF.comp_continuous (continuous_const.prodMk continuous_id :
      Continuous (fun g : G => (x,g))) (fun g => ⟨hx', mem_univ g⟩)
    exact hc.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  apply hasFDerivAt_integral_of_dominated_of_fderiv_le (s := W)
    (bound := fun _ => C) (hW.mem_nhds hx)
  · filter_upwards [hU.mem_nhds hx₀] with x hx' using (iF x hx').aestronglyMeasurable
  · exact iF x₀ hx₀
  · have hc := hD.comp_continuous (continuous_const.prodMk continuous_id :
      Continuous (fun g : G => (x₀,g))) (fun g => ⟨hx₀, mem_univ g⟩)
    exact (hc.integrable_of_hasCompactSupport (μ := μ)
      (HasCompactSupport.of_compactSpace _)).aestronglyMeasurable
  · exact Filter.Eventually.of_forall (fun g x hx' => hC x hx' g)
  · exact integrable_const C
  · exact Filter.Eventually.of_forall (fun g x hx' => hd x (hsub hx') g)

variable [Group G] [CompleteSpace E]

/-- Local version of the identity calculation for the weighted average. -/
theorem weighted_average_hasFDerivAt_id_on_open_product
    (ρ : G →* (E ≃L[ℝ] E))
    (hρ : Continuous fun g => (ρ g).toContinuousLinearMap)
    (χ : E × G → E) (D : E × G → E →L[ℝ] E)
    (μ : Measure G) [IsFiniteMeasure μ] (hmass : μ univ = 1)
    {U : Set E} (hU : IsOpen U) {z₀ : E} (hz₀ : z₀ ∈ U)
    (hχ : ContinuousOn χ (U ×ˢ (univ : Set G)))
    (hD : ContinuousOn D (U ×ˢ (univ : Set G)))
    (hd : ∀ z ∈ U, ∀ g : G, HasFDerivAt (fun y => χ (y,g)) (D (z,g)) z)
    (hcenter : ∀ g : G, D (z₀,g) = (ρ g⁻¹).toContinuousLinearMap) :
    HasFDerivAt (fun z => ∫ g, ρ g (χ (z,g)) ∂μ) (ContinuousLinearMap.id ℝ E) z₀ := by
  let W : E × G → E →L[ℝ] E := fun q => (ρ q.2).toContinuousLinearMap.comp (D q)
  have hR : Continuous (fun q : E × G => (ρ q.2).toContinuousLinearMap) := hρ.comp continuous_snd
  have hW : ContinuousOn W (U ×ˢ (univ : Set G)) := hR.continuousOn.clm_comp hD
  have hF : ContinuousOn (fun q : E × G => ρ q.2 (χ q)) (U ×ˢ (univ : Set G)) :=
    hR.continuousOn.clm_apply hχ
  have h := hasFDerivAt_average_on_open_product μ
    (fun q : E × G => ρ q.2 (χ q)) W hU hz₀ hF hW
    (fun z hz g => ((ρ g).toContinuousLinearMap.hasFDerivAt).comp z (hd z hz g))
  have hconstant : (fun g : G => W (z₀,g)) = fun _ : G => ContinuousLinearMap.id ℝ E := by
    funext g
    change (ρ g).toContinuousLinearMap.comp (D (z₀,g)) = ContinuousLinearMap.id ℝ E
    rw [hcenter]
    exact NativeHaarWeightedDerivative.inverse_rep_derivative_cancels ρ g
  rw [hconstant, integral_const, measureReal_def, hmass, ENNReal.toReal_one, one_smul] at h
  exact h

end Integral
end CannasHarness.NativeLocalHaarDerivative
