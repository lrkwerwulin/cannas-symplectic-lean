import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Topology.MetricSpace.Thickening

/-! Actual second parameter derivative of the fixed-endpoint action in
Cannas §19.5. The differentiated integrals are the real action, not its
Taylor lower bound. The original phase domain is a possibly proper open
cylinder; admissibility holds on a constructed parameter interval. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 14000000

noncomputable section

open Set Filter MeasureTheory
open scoped ContDiff Interval Topology

namespace CannasHarness.Ch19ActualSecondVariation

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

abbrev window (a b : ℝ) : Set ℝ := Icc a b
abbrev rectangle (r a b : ℝ) : Set (ℝ × ℝ) := Icc (-r) r ×ˢ window a b

def affinePath (γ c : ℝ → E) (e : ℝ) : ℝ → E := fun t => γ t + e • c t

def physicalPhase (γ : ℝ → E) (a b t : ℝ) : E × E :=
  (γ t, derivWithin γ (window a b) t)

def physicalAction (L : E × E → ℝ) (γ : ℝ → E) (a b : ℝ) : ℝ :=
  ∫ t in a..b, L (physicalPhase γ a b t)

def phaseHessian (L : E × E → ℝ) (z : E × E) :
    (E × E) →L[ℝ] (E × E) →L[ℝ] ℝ :=
  fderiv ℝ (fderiv ℝ L) z

theorem exists_actual_fixed_endpoint_affine_width (U : Set E) (γ c : ℝ → E)
    (a b : ℝ) (hU : IsOpen U) (hγ : ContinuousOn γ (window a b))
    (hc : ContinuousOn c (window a b)) (hγU : MapsTo γ (window a b) U)
    (ha : c a = 0) (hb : c b = 0) :
    ∃ r : ℝ, 0 < r ∧ ∀ e ∈ Icc (-r) r,
      MapsTo (affinePath γ c e) (window a b) U ∧
        affinePath γ c e a = γ a ∧ affinePath γ c e b = γ b := by
  have hK : IsCompact (γ '' window a b) := isCompact_Icc.image_of_continuousOn hγ
  obtain ⟨δ, hδ, hnear⟩ := hK.exists_thickening_subset_open hU (image_subset_iff.mpr hγU)
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn hc
  let B := max 1 C
  let r := δ / (2 * B)
  have hB : 0 < B := zero_lt_one.trans_le (le_max_left _ _)
  have hr : 0 < r := div_pos hδ (by positivity)
  refine ⟨r, hr, fun e he => ⟨?_, by simp [affinePath, ha], by simp [affinePath, hb]⟩⟩
  intro t ht
  apply hnear
  apply Metric.mem_thickening_iff.mpr
  refine ⟨γ t, ⟨t, ht, rfl⟩, ?_⟩
  rw [dist_eq_norm]
  change ‖γ t + e • c t - γ t‖ < δ
  rw [add_sub_cancel_left, norm_smul, Real.norm_eq_abs]
  calc
    |e| * ‖c t‖ ≤ r * B :=
      mul_le_mul (abs_le.mpr he) ((hC t ht).trans (le_max_right _ _)) (norm_nonneg _) hr.le
    _ = δ/2 := by dsimp [r]; field_simp
    _ < δ := by linarith

theorem affinePath_actual_phase (γ c : ℝ → E) (a b e t : ℝ) (hab : a < b)
    (hγ : ContDiffOn ℝ ∞ γ (window a b)) (hc : ContDiffOn ℝ ∞ c (window a b))
    (ht : t ∈ window a b) :
    physicalPhase (affinePath γ c e) a b t =
      physicalPhase γ a b t + e • physicalPhase c a b t := by
  have hγ' := (hγ.differentiableOn (by simp) t ht).hasDerivWithinAt
  have hc' := (hc.differentiableOn (by simp) t ht).hasDerivWithinAt
  have hv := (hγ'.add (hc'.const_smul e)).derivWithin (uniqueDiffOn_Icc hab t ht)
  exact Prod.ext rfl hv

private theorem physicalPhase_continuousOn {γ : ℝ → E} {a b : ℝ} (hab : a < b)
    (hγ : ContDiffOn ℝ ∞ γ (window a b)) :
    ContinuousOn (physicalPhase γ a b) (window a b) :=
  hγ.continuousOn.prodMk (hγ.continuousOn_derivWithin (uniqueDiffOn_Icc hab) (by simp))

private theorem compact_leibniz_at
    (F D : ℝ → ℝ → ℝ) {r a b e : ℝ} (hab : a < b) (he : e ∈ Ioo (-r) r)
    (hF : ContinuousOn (Function.uncurry F) (rectangle r a b))
    (hD : ContinuousOn (Function.uncurry D) (rectangle r a b))
    (hd : ∀ x ∈ Ioo (-r) r, ∀ t ∈ window a b, HasDerivAt (fun y => F y t) (D x t) x) :
    HasDerivAt (fun x => ∫ t in a..b, F x t) (∫ t in a..b, D e t) e := by
  let μ := volume.restrict (Ioc a b)
  have hFc (x : ℝ) (hx : x ∈ Icc (-r) r) : ContinuousOn (F x) (window a b) :=
    hF.comp (continuousOn_const.prodMk continuousOn_id) (fun _ ht => ⟨hx, ht⟩)
  have hDc (x : ℝ) (hx : x ∈ Icc (-r) r) : ContinuousOn (D x) (window a b) :=
    hD.comp (continuousOn_const.prodMk continuousOn_id) (fun _ ht => ⟨hx, ht⟩)
  obtain ⟨C, hC⟩ := (isCompact_Icc.prod isCompact_Icc).exists_bound_of_continuousOn hD
  have hs : Ioo (-r) r ∈ 𝓝 e := Ioo_mem_nhds he.1 he.2
  have hFint (x : ℝ) (hx : x ∈ Icc (-r) r) : Integrable (F x) μ :=
    ((hFc x hx).intervalIntegrable_of_Icc (μ := volume) hab.le).1
  have hDint : Integrable (D e) μ :=
    ((hDc e (Ioo_subset_Icc_self he)).intervalIntegrable_of_Icc (μ := volume) hab.le).1
  have hm : ∀ᶠ x : ℝ in 𝓝 e, AEStronglyMeasurable (F x) μ := by
    filter_upwards [hs] with x hx
    exact (hFint x (Ioo_subset_Icc_self hx)).aestronglyMeasurable
  have hb : ∀ᵐ t ∂μ, ∀ x ∈ Ioo (-r) r, ‖D x t‖ ≤ C := by
    apply (ae_restrict_iff' measurableSet_Ioc).2
    exact ae_of_all _ (fun t ht x hx =>
      hC (x,t) ⟨Ioo_subset_Icc_self hx, Ioc_subset_Icc_self ht⟩)
  have hd' : ∀ᵐ t ∂μ, ∀ x ∈ Ioo (-r) r, HasDerivAt (fun y => F y t) (D x t) x := by
    apply (ae_restrict_iff' measurableSet_Ioc).2
    exact ae_of_all _ (fun t ht x hx => hd x hx t (Ioc_subset_Icc_self ht))
  have hc : Integrable (fun _ : ℝ => C) μ :=
    (intervalIntegrable_const : IntervalIntegrable (fun _ : ℝ => C) volume a b).1
  simpa only [μ, ← intervalIntegral.integral_of_le hab.le] using
    (hasDerivAt_integral_of_dominated_loc_of_deriv_le hs hm (hFint e (Ioo_subset_Icc_self he))
      hDint.aestronglyMeasurable hb hc hd').2

/-- The derivative of the actual scalar derivative is itself an actual
derivative. No stationarity, convexity or second derivative of the action
is supplied as a hypothesis. -/
theorem actual_affine_action_second_derivative (U : Set E) (L : E × E → ℝ)
    (γ c : ℝ → E) (a b : ℝ) (hab : a < b) (hU : IsOpen U)
    (hL : ContDiffOn ℝ ∞ L (U ×ˢ (univ : Set E)))
    (hγ : ContDiffOn ℝ ∞ γ (window a b)) (hc : ContDiffOn ℝ ∞ c (window a b))
    (hγU : MapsTo γ (window a b) U) (ha : c a = 0) (hb : c b = 0) :
    HasDerivAt (deriv (fun e => physicalAction L (affinePath γ c e) a b))
      (∫ t in a..b, phaseHessian L (physicalPhase γ a b t) (physicalPhase c a b t)
        (physicalPhase c a b t)) 0 := by
  let z := physicalPhase γ a b
  let w := physicalPhase c a b
  let ζ := fun et : ℝ × ℝ => z et.2 + et.1 • w et.2
  let O := U ×ˢ (univ : Set E)
  obtain ⟨r, hr, hradius⟩ :=
    exists_actual_fixed_endpoint_affine_width U γ c a b hU hγ.continuousOn hc.continuousOn hγU ha hb
  have hO : IsOpen O := hU.prod isOpen_univ
  have hζmap : MapsTo ζ (rectangle r a b) O := by
    intro et het
    exact ⟨(hradius et.1 het.1).1 het.2, mem_univ _⟩
  have hz := physicalPhase_continuousOn hab hγ
  have hw := physicalPhase_continuousOn hab hc
  have hw' : ContinuousOn (fun et : ℝ × ℝ => w et.2) (rectangle r a b) :=
    hw.comp continuousOn_snd (fun _ hs => hs.2)
  have hζ : ContinuousOn ζ (rectangle r a b) :=
    (hz.comp continuousOn_snd (fun _ hs => hs.2)).add (continuousOn_fst.smul hw')
  have hL' : ContDiffOn ℝ ∞ (fderiv ℝ L) O := hL.fderiv_of_isOpen hO (by simp)
  have hL'' : ContDiffOn ℝ ∞ (fderiv ℝ (fderiv ℝ L)) O :=
    hL'.fderiv_of_isOpen hO (by simp)
  let F := fun e t => L (ζ (e,t))
  let D := fun e t => fderiv ℝ L (ζ (e,t)) (w t)
  let H := fun e t => phaseHessian L (ζ (e,t)) (w t) (w t)
  have hF : ContinuousOn (Function.uncurry F) (rectangle r a b) := hL.continuousOn.comp hζ hζmap
  have hD : ContinuousOn (Function.uncurry D) (rectangle r a b) :=
    (hL'.continuousOn.comp hζ hζmap).clm_apply hw'
  have hH : ContinuousOn (Function.uncurry H) (rectangle r a b) :=
    ((hL''.continuousOn.comp hζ hζmap).clm_apply hw').clm_apply hw'
  have hphase (e t : ℝ) : HasDerivAt (fun x => ζ (x,t)) (w t) e := by
    simpa only [one_smul, id_eq] using
      (((hasDerivAt_id e).smul_const (w t)).const_add (z t))
  have hD₀ (e : ℝ) (he : e ∈ Ioo (-r) r) (t : ℝ) (ht : t ∈ window a b) :
      HasDerivAt (fun x => F x t) (D e t) e := by
    have hAt := (hL (ζ (e,t)) (hζmap ⟨Ioo_subset_Icc_self he, ht⟩)).contDiffAt
      (hO.mem_nhds (hζmap ⟨Ioo_subset_Icc_self he, ht⟩))
    exact (hAt.differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt e (hphase e t)
  have hD₁ (e : ℝ) (he : e ∈ Ioo (-r) r) (t : ℝ) (ht : t ∈ window a b) :
      HasDerivAt (fun x => D x t) (H e t) e := by
    have hAt := (hL' (ζ (e,t)) (hζmap ⟨Ioo_subset_Icc_self he, ht⟩)).contDiffAt
      (hO.mem_nhds (hζmap ⟨Ioo_subset_Icc_self he, ht⟩))
    have hv := (hAt.differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt e (hphase e t)
    simpa only [D, H, phaseHessian, Function.comp_apply, map_zero, add_zero] using
      (hv.clm_apply (hasDerivAt_const e (w t)))
  have h0 : (0 : ℝ) ∈ Ioo (-r) r := ⟨by linarith, hr⟩
  have hA₀ : (fun e => physicalAction L (affinePath γ c e) a b) =
      fun e => ∫ t in a..b, F e t := by
    funext e
    apply intervalIntegral.integral_congr
    rw [uIcc_of_le hab.le]
    intro t ht
    change L (physicalPhase (affinePath γ c e) a b t) = _
    rw [affinePath_actual_phase γ c a b e t hab hγ hc ht]
  have hδ : deriv (fun e => ∫ t in a..b, F e t) =ᶠ[𝓝 0] fun e => ∫ t in a..b, D e t := by
    filter_upwards [Ioo_mem_nhds h0.1 h0.2] with e he
    exact (compact_leibniz_at F D hab he hF hD hD₀).deriv
  have hA₁ := (compact_leibniz_at D H hab h0 hD hH hD₁).congr_of_eventuallyEq hδ
  have hEval : (∫ t in a..b, H 0 t) =
      ∫ t in a..b, phaseHessian L (physicalPhase γ a b t) (physicalPhase c a b t)
        (physicalPhase c a b t) := by
    apply intervalIntegral.integral_congr
    intro t _
    simp [H, ζ, z, w]
  rw [hA₀]
  exact hA₁.congr_deriv hEval

#print axioms exists_actual_fixed_endpoint_affine_width
#print axioms affinePath_actual_phase
#print axioms actual_affine_action_second_derivative

end CannasHarness.Ch19ActualSecondVariation
