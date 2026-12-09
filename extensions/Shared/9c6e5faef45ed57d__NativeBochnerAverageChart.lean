import Mathlib.Analysis.Calculus.InverseFunctionTheorem.FDeriv
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Group.Measure
import Mathlib.MeasureTheory.Group.MeasurableEquiv
import Mathlib.MeasureTheory.Function.LocallyIntegrable

noncomputable section
open Set Filter MeasureTheory MeasureTheory.Measure
open scoped Topology

namespace CannasHarness.NativeDelzant

section Neighborhood
variable {G M : Type*} [Group G] [TopologicalSpace G] [CompactSpace G]
  [TopologicalSpace M] [MulAction G M]

/-- All orbit points, simultaneously, stay in a prescribed open chart
on an open invariant neighborhood of a common fixed point. -/
theorem compactAction_invariant_open_neighborhood
    (hc : Continuous (fun a : G × M => a.1 • a.2))
    (p : M) (hp : ∀ g : G, g • p = p) {U : Set M} (hU : IsOpen U) (hpU : p ∈ U) :
    ∃ V : Set M, IsOpen V ∧ p ∈ V ∧ V ⊆ U ∧
      ∀ g : G, ∀ x : M, g • x ∈ V ↔ x ∈ V := by
  let V : Set M := {x | ∀ g : G, g • x ∈ U}
  refine ⟨V, ?_, fun g => by rw [hp g]; exact hpU, ?_, ?_⟩
  · rw [isOpen_iff_mem_nhds]
    intro x hx
    let A := (fun a : G × M => a.1 • a.2) ⁻¹' U
    have hA : IsOpen A := hU.preimage hc
    have hsub : (univ : Set G) ×ˢ {x} ⊆ A := by
      rintro ⟨g,y⟩ ⟨_,hy⟩
      have hy' : y = x := hy
      subst y
      exact hx g
    obtain ⟨W,N,_,hN,hW,hxN,hprod⟩ := generalized_tube_lemma isCompact_univ
      (isCompact_singleton : IsCompact ({x} : Set M)) hA hsub
    exact mem_of_superset (hN.mem_nhds (hxN rfl))
      (fun y hy g => show (g,y) ∈ A from hprod (show (g,y) ∈ W ×ˢ N from ⟨hW (mem_univ g),hy⟩))
  · intro x hx
    simpa only [one_smul] using hx (1 : G)
  · intro g x
    constructor
    · intro hx k
      simpa only [mul_smul, inv_smul_smul] using hx (k * g⁻¹)
    · intro hx k
      simpa only [mul_smul] using hx (k * g)
end Neighborhood

section Average
variable {G E : Type*} [Group G] [TopologicalSpace G] [CompactSpace G]
  [MeasurableSpace G] [BorelSpace G] [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

/-- The corrected Bochner average, with the actual inverse tangent action
on each coordinate contribution before integration. -/
def compactChartAverage (μ : Measure G) (ρ : G →* (E →L[ℝ] E))
    (f : G → E → E) (x : E) : E :=
  ∫ g, ρ g⁻¹ (f g x) ∂μ

omit [TopologicalSpace G] [CompactSpace G] [BorelSpace G] in
theorem compactChartAverage_equivariant
    (μ : Measure G) [MeasurableMul G] [IsMulRightInvariant μ]
    (ρ : G →* (E →L[ℝ] E)) (f : G → E → E) (x : E) (h : G)
    (hc : Integrable (fun g => ρ g⁻¹ (f g x)) μ)
    (hmul : ∀ g : G, f g (f h x) = f (g * h) x) :
    compactChartAverage μ ρ f (f h x) = ρ h (compactChartAverage μ ρ f x) := by
  let a : G → E := fun g => ρ h (ρ g⁻¹ (f g x))
  have he := (measurableEmbedding_mulRight h).integral_map (μ := μ) a
  rw [map_mul_right_eq_self μ h] at he
  unfold compactChartAverage
  calc
    _ = ∫ g, a (g * h) ∂μ := by
      apply integral_congr_ae
      filter_upwards with g
      rw [hmul]
      change ρ g⁻¹ (f (g * h) x) = ρ h (ρ (g * h)⁻¹ (f (g * h) x))
      change ρ g⁻¹ (f (g * h) x) =
        (ρ h * ρ (g * h)⁻¹) (f (g * h) x)
      rw [← map_mul, mul_inv_rev, ← mul_assoc, mul_inv_cancel, one_mul]
    _ = ∫ g, a g ∂μ := he.symm
    _ = _ := (ρ h).integral_comp_comm hc

omit [BorelSpace G] in
/-- A jointly continuous derivative of the corrected integrand, normalized
to the identity at the fixed point, gives the strict identity derivative of
the probability average. The derivative and integrability are needed only
on the given open chart. -/
theorem compactAverage_hasStrictFDerivAt_id
    (μ : Measure G) [IsProbabilityMeasure μ]
    (q : G → E → E) (Dq : G × E → E →L[ℝ] E) (p : E) {U : Set E}
    (hU : IsOpen U) (hp : p ∈ U)
    (hD : ContinuousOn Dq ((univ : Set G) ×ˢ U))
    (hder : ∀ (g : G) (x : E), x ∈ U → HasFDerivAt (q g) (Dq (g,x)) x)
    (hId : ∀ g : G, Dq (g,p) = ContinuousLinearMap.id ℝ E)
    (hi : ∀ x ∈ U, Integrable (fun g => q g x) μ) :
    HasStrictFDerivAt (fun x => ∫ g, q g x ∂μ) (ContinuousLinearMap.id ℝ E) p := by
  rw [hasStrictFDerivAt_iff_isLittleO, Asymptotics.isLittleO_iff]
  intro ε hε
  let A := ((univ : Set G) ×ˢ U) ∩
    Dq ⁻¹' Metric.ball (ContinuousLinearMap.id ℝ E) ε
  have hA : IsOpen A := hD.isOpen_inter_preimage (isOpen_univ.prod hU) Metric.isOpen_ball
  have hsub : (univ : Set G) ×ˢ {p} ⊆ A := by
    rintro ⟨g,x⟩ ⟨_,hx⟩
    have hx' : x = p := hx
    subst x
    refine ⟨⟨mem_univ _,hp⟩, ?_⟩
    change Dq (g,p) ∈ Metric.ball (ContinuousLinearMap.id ℝ E) ε
    rw [hId]
    exact Metric.mem_ball_self hε
  obtain ⟨W,N,_,hN,hW,hpN,hprod⟩ :=
    generalized_tube_lemma isCompact_univ (isCompact_singleton : IsCompact ({p} : Set E)) hA hsub
  obtain ⟨r,hr,hNr⟩ := Metric.isOpen_iff.mp hN p (hpN rfl)
  have hball : ∀ (g : G) (v : E), v ∈ Metric.ball p r →
      v ∈ U ∧ ‖Dq (g,v) - ContinuousLinearMap.id ℝ E‖ ≤ ε := by
    intro g v hv
    obtain ⟨⟨_,hvU⟩,hc⟩ := hprod (show (g,v) ∈ W ×ˢ N from ⟨hW (mem_univ g),hNr hv⟩)
    refine ⟨hvU, le_of_lt ?_⟩
    have hlt := Metric.mem_ball.mp hc
    rw [dist_eq_norm] at hlt
    exact hlt
  have he : ∀ᶠ v : E × E in 𝓝 (p,p), v.1 ∈ Metric.ball p r ∧ v.2 ∈ Metric.ball p r :=
    prod_mem_nhds (Metric.ball_mem_nhds p hr) (Metric.ball_mem_nhds p hr)
  filter_upwards [he] with v hv
  let x := v.1
  let y := v.2
  have hxU := (hball (1 : G) x hv.1).1
  have hyU := (hball (1 : G) y hv.2).1
  have hpoint (g : G) : ‖q g x - q g y - (x - y)‖ ≤ ε * ‖x - y‖ := by
    have hm := (convex_ball p r).norm_image_sub_le_of_norm_hasFDerivWithin_le
      (f := fun a => q g a - a)
      (f' := fun a => Dq (g,a) - ContinuousLinearMap.id ℝ E)
      (fun a ha => ((hder g a (hball g a ha).1).sub (hasFDerivAt_id a)).hasFDerivWithinAt)
      (fun a ha => (hball g a ha).2) hv.2 hv.1
    convert hm using 2
    abel
  change ‖(∫ g, q g x ∂μ) - (∫ g, q g y ∂μ) - (x - y)‖ ≤ ε * ‖x - y‖
  have hdif : Integrable (fun g => q g x - q g y) μ := (hi x hxU).sub (hi y hyU)
  rw [← integral_sub (hi x hxU) (hi y hyU)]
  have hz : (∫ _ : G, x - y ∂μ) = x - y := by simp
  nth_rw 1 [← hz]
  rw [← integral_sub hdif (integrable_const (x-y))]
  simpa only [probReal_univ, mul_one] using
    (norm_integral_le_of_norm_le_const (μ := μ) (ae_of_all μ hpoint))
end Average

end CannasHarness.NativeDelzant
