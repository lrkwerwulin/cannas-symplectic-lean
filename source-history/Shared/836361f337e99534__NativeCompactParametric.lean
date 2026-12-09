import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Normed.Group.Bounded
import Mathlib.Topology.Compactness.Compact

noncomputable section
open Set Filter MeasureTheory Topology

namespace CannasHarness.NativeCompactParametric

section Bound
variable {E V G : Type*} [TopologicalSpace E] [NormedAddCommGroup V]
  [TopologicalSpace G] [CompactSpace G]

/-- A jointly continuous family is uniformly norm bounded over all compact
parameters on one neighborhood of the distinguished point. -/
theorem compact_parameter_bound (D : E × G → V) (hD : Continuous D) (x₀ : E) :
    ∃ U : Set E, IsOpen U ∧ x₀ ∈ U ∧ ∃ C : ℝ,
      ∀ x ∈ U, ∀ g : G, ‖D (x,g)‖ ≤ C := by
  have hk : IsCompact (({x₀} : Set E) ×ˢ (univ : Set G)) :=
    isCompact_singleton.prod isCompact_univ
  obtain ⟨B,hB⟩ := hk.exists_bound_of_continuousOn hD.continuousOn
  let W : Set (E × G) := {q | ‖D q‖ < B + 1}
  have hW : IsOpen W := isOpen_lt hD.norm continuous_const
  have hsub : (({x₀} : Set E) ×ˢ (univ : Set G)) ⊆ W :=
    fun q hq ↦ (hB q hq).trans_lt (lt_add_one B)
  obtain ⟨U,V',hU,_,hx,hV,hprod⟩ :=
    generalized_tube_lemma isCompact_singleton isCompact_univ hW hsub
  refine ⟨U,hU,hx (mem_singleton x₀),B+1,?_⟩
  intro x hx' g
  have hp : (x,g) ∈ U ×ˢ V' := ⟨hx',hV (mem_univ g)⟩
  exact (show ‖D (x,g)‖ < B + 1 from hprod hp).le

end Bound

section Integral
variable {E V G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    [TopologicalSpace G] [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
    (μ : Measure G) [IsFiniteMeasure μ]

theorem hasFDerivAt_compact_parameter_average
    (F : E × G → V) (D : E × G → E →L[ℝ] V)
    (hF : Continuous F) (hD : Continuous D) (x₀ : E) {s : Set E} (hs : s ∈ 𝓝 x₀)
    (hd : ∀ x ∈ s, ∀ g : G, HasFDerivAt (fun y ↦ F (y,g)) (D (x,g)) x) :
    HasFDerivAt (fun x ↦ ∫ g, F (x,g) ∂μ) (∫ g, D (x₀,g) ∂μ) x₀ := by
  obtain ⟨U,hU,hx,C,hC⟩ := compact_parameter_bound D hD x₀
  have hs' : s ∩ U ∈ 𝓝 x₀ := inter_mem hs (hU.mem_nhds hx)
  have iF (x : E) : Integrable (fun g ↦ F (x,g)) μ := by
    have hc : Continuous (fun g : G ↦ F (x,g)) :=
      hF.comp (continuous_const.prodMk continuous_id)
    exact hc.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  apply hasFDerivAt_integral_of_dominated_of_fderiv_le (s := s ∩ U)
    (bound := fun _ ↦ C) hs'
  · exact Filter.Eventually.of_forall (fun x ↦ (iF x).aestronglyMeasurable)
  · exact iF x₀
  · have hc : Continuous (fun g : G ↦ D (x₀,g)) :=
      hD.comp (continuous_const.prodMk continuous_id)
    exact (hc.integrable_of_hasCompactSupport (μ := μ)
      (HasCompactSupport.of_compactSpace _)).aestronglyMeasurable
  · exact Filter.Eventually.of_forall (fun g x hx' ↦ hC x hx'.2 g)
  · exact integrable_const C
  · exact Filter.Eventually.of_forall (fun g x hx' ↦ hd x hx'.1 g)

end Integral
end CannasHarness.NativeCompactParametric
