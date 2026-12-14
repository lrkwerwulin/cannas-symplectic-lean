import CannasHarness.Chapter19ActualClosedVariationJets
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-! Differentiation of the actual closed-time action for a genuinely arbitrary
jointly smooth fixed-endpoint family; no affine-family premise. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 10000000

noncomputable section

open Set Filter MeasureTheory
open scoped ContDiff Topology Interval

namespace CannasHarness.Ch19ActualFamily

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

def closedTimeAction (L : E × E → ℝ) (q : ℝ → E) (a b : ℝ) : ℝ :=
  ∫ t in a..b, L (q t, derivWithin q (window a b) t)

def FixedEnds (G : ℝ × ℝ → E) (r a b : ℝ) : Prop :=
  ∀ e ∈ Icc (-r) r, G (e, a) = G (0, a) ∧ G (e, b) = G (0, b)

private theorem compact_parameter_integral_hasDerivAt
    (F D : ℝ → ℝ → ℝ) {r a b : ℝ} (hr : 0 < r) (hab : a < b)
    (hF : ContinuousOn (Function.uncurry F) (rectangle r a b))
    (hD : ContinuousOn (Function.uncurry D) (rectangle r a b))
    (hd : ∀ e ∈ Ioo (-r) r, ∀ t ∈ window a b, HasDerivAt (fun x => F x t) (D e t) e) :
    HasDerivAt (fun e => ∫ t in a..b, F e t) (∫ t in a..b, D 0 t) 0 := by
  let μ := volume.restrict (Ioc a b)
  have hFc (ε : ℝ) (hε : ε ∈ Icc (-r) r) : ContinuousOn (F ε) (window a b) :=
    hF.comp (continuousOn_const.prodMk continuousOn_id) (fun _ ht => ⟨hε, ht⟩)
  have hDc (ε : ℝ) (hε : ε ∈ Icc (-r) r) : ContinuousOn (D ε) (window a b) :=
    hD.comp (continuousOn_const.prodMk continuousOn_id) (fun _ ht => ⟨hε, ht⟩)
  have h0 : (0 : ℝ) ∈ Icc (-r) r := ⟨by linarith, hr.le⟩
  obtain ⟨C, hC⟩ := (isCompact_Icc.prod isCompact_Icc).exists_bound_of_continuousOn hD
  have hs : Ioo (-r) r ∈ 𝓝 (0 : ℝ) := Ioo_mem_nhds (by linarith) hr
  have hFint (e : ℝ) (he : e ∈ Icc (-r) r) : Integrable (F e) μ :=
    ((hFc e he).intervalIntegrable_of_Icc (μ := volume) hab.le).1
  have hDint : Integrable (D 0) μ :=
    ((hDc 0 h0).intervalIntegrable_of_Icc (μ := volume) hab.le).1
  have hm : ∀ᶠ e : ℝ in 𝓝 0, AEStronglyMeasurable (F e) μ := by
    filter_upwards [hs] with e he
    exact (hFint e (Ioo_subset_Icc_self he)).aestronglyMeasurable
  have hb : ∀ᵐ t ∂μ, ∀ e ∈ Ioo (-r) r, ‖D e t‖ ≤ C := by
    apply (ae_restrict_iff' measurableSet_Ioc).2
    exact ae_of_all _ (fun t ht e he =>
      hC (e, t) ⟨Ioo_subset_Icc_self he, Ioc_subset_Icc_self ht⟩)
  have hd' : ∀ᵐ t ∂μ, ∀ e ∈ Ioo (-r) r, HasDerivAt (fun x => F x t) (D e t) e := by
    apply (ae_restrict_iff' measurableSet_Ioc).2
    exact ae_of_all _ (fun t ht e he => hd e he t (Ioc_subset_Icc_self ht))
  have hc : Integrable (fun _ : ℝ => C) μ :=
    (intervalIntegrable_const : IntervalIntegrable (fun _ : ℝ => C) volume a b).1
  simpa only [μ, ← intervalIntegral.integral_of_le hab.le] using
    (hasDerivAt_integral_of_dominated_loc_of_deriv_le hs hm (hFint 0 h0)
      hDint.aestronglyMeasurable hb hc hd').2

theorem actual_nonaffine_family_firstVariation (L : E × E → ℝ) (G : ℝ × ℝ → E)
    (r a b : ℝ) (hr : 0 < r) (hab : a < b) (hL : ContDiff ℝ ∞ L)
    (hG : ContDiffOn ℝ ∞ G (rectangle r a b)) :
    let q := fun t => G (0, t)
    let c := fun t => parameterField G r a b (0, t)
    HasDerivAt (fun e => closedTimeAction L (fun t => G (e, t)) a b)
      (∫ t in a..b, fderiv ℝ L (q t, derivWithin q (window a b) t)
        (c t, derivWithin c (window a b) t)) 0 := by
  let F := fun (e t : ℝ) => L (familyPhase G r a b (e, t))
  let D := fun (e t : ℝ) => fderiv ℝ L (familyPhase G r a b (e, t))
    (parameterField G r a b (e, t), mixedField G r a b (e, t))
  have hj := family_jet_smooth hr hab hG
  have hp : ContinuousOn (familyPhase G r a b) (rectangle r a b) :=
    hG.continuousOn.prodMk hj.2.1.continuousOn
  have hf : ContinuousOn (Function.uncurry F) (rectangle r a b) :=
    hL.continuous.comp_continuousOn hp
  have hd : ContinuousOn (Function.uncurry D) (rectangle r a b) :=
    ((hL.continuous_fderiv (by simp)).comp_continuousOn hp).clm_apply
      (hj.1.continuousOn.prodMk hj.2.2.continuousOn)
  have hparam (e : ℝ) (he : e ∈ Ioo (-r) r) (t : ℝ) (ht : t ∈ window a b) :
      HasDerivAt (fun x => F x t) (D e t) e := by
    have h := (family_hasDerivWithinAt_parameter_phase hr hab hG
      (Ioo_subset_Icc_self he) ht).hasDerivAt (Icc_mem_nhds he.1 he.2)
    exact (hL.differentiable (by simp)).differentiableAt.hasFDerivAt.comp_hasDerivAt e h
  have h := compact_parameter_integral_hasDerivAt F D hr hab hf hd hparam
  have hs : Ioo (-r) r ∈ 𝓝 (0 : ℝ) := Ioo_mem_nhds (by linarith) hr
  have heq : (fun e => closedTimeAction L (fun t => G (e,t)) a b) =ᶠ[𝓝 0]
      (fun e => ∫ t in a..b, F e t) := by
    filter_upwards [hs] with e he
    apply intervalIntegral.integral_congr
    rw [uIcc_of_le hab.le]
    intro t ht
    simp only [F, familyPhase,
      family_actual_velocity hr hab hG (Ioo_subset_Icc_self he) ht]
  have h0 : (0 : ℝ) ∈ Icc (-r) r := ⟨by linarith, hr.le⟩
  have heqD : (∫ t in a..b, D 0 t) =
      ∫ t in a..b, fderiv ℝ L (G (0,t), derivWithin (fun s => G (0,s)) (window a b) t)
        (parameterField G r a b (0,t),
          derivWithin (fun s => parameterField G r a b (0,s)) (window a b) t) := by
    apply intervalIntegral.integral_congr
    rw [uIcc_of_le hab.le]
    intro t ht
    have hmix := (actual_mixed_partials_within hr hab hG h0 ht).derivWithin
      (uniqueDiffOn_Icc hab t ht)
    simp only [D, familyPhase, family_actual_velocity hr hab hG h0 ht, hmix]
  dsimp only
  rw [← heqD]
  exact h.congr_of_eventuallyEq heq

theorem fixed_family_actual_endpoint_field (G : ℝ × ℝ → E) (r a b : ℝ)
    (hr : 0 < r) (hab : a < b) (hG : ContDiffOn ℝ ∞ G (rectangle r a b))
    (hfix : FixedEnds G r a b) :
    let c := fun t => parameterField G r a b (0,t)
    ContDiffOn ℝ ∞ c (window a b) ∧ c a = 0 ∧ c b = 0 := by
  have h0 : (0 : ℝ) ∈ Icc (-r) r := ⟨by linarith, hr.le⟩
  exact ⟨family_slice_smooth (family_jet_smooth hr hab hG).1 h0,
    parameter_field_endpoint_eq_zero hr hG h0 (left_mem_Icc.mpr hab.le)
      (fun e he => (hfix e he).1),
    parameter_field_endpoint_eq_zero hr hG h0 (right_mem_Icc.mpr hab.le)
      (fun e he => (hfix e he).2)⟩

#print axioms actual_nonaffine_family_firstVariation
#print axioms fixed_family_actual_endpoint_field

end CannasHarness.Ch19ActualFamily
