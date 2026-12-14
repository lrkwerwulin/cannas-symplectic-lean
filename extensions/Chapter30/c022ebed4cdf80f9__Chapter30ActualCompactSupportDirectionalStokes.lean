import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Calculus.FDeriv.Const
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace

/-! Translation under the same additive Haar measure has constant
integral. For an actual smooth compactly supported coefficient, the
one-parameter translate admits an integrable compact domination of
its real derivative, hence the directional derivative integrates to zero.
This is the genuine Euclidean input to chartwise compact Stokes. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2600000
noncomputable section
open Set Function Filter Topology MeasureTheory
open scoped ContDiff

namespace CannasHarness.Smooth.Ch30ActualVolumeStokes
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Real derivative of the genuine affine line with prescribed velocity. -/
theorem actual_compact_stokes_translate_ray_derivative (x v : E) (t : ℝ) :
    HasDerivAt (fun s : ℝ=>x+s • v) v t := by
  simpa only [id,one_smul] using ((hasDerivAt_id t).smul_const v).const_add x

variable [MeasurableSpace E] [BorelSpace E]

theorem actual_compact_support_directional_integral_zero (μ : Measure E) [μ.IsAddHaarMeasure]
    (f : E→ℝ) (hf : ContDiff ℝ ∞ f) (hK : HasCompactSupport f) (v : E) :
    (∫ x, (fderiv ℝ f x) v ∂μ)=0 := by
  let D (x : E) : ℝ := (fderiv ℝ f x) v
  let F (t : ℝ) (x : E) : ℝ := f (x+t • v)
  let F' (t : ℝ) (x : E) : ℝ := D (x+t • v)
  let K : Set E := (fun p : ℝ×E=>p.2-p.1 • v) '' (Icc (-1:ℝ) 1 ×ˢ tsupport D)
  have hDs : HasCompactSupport D := hK.fderiv_apply (𝕜:=ℝ) v
  have hDc : Continuous D := (hf.continuous_fderiv (by simp)).clm_apply continuous_const
  have hKc : IsCompact K :=
    (isCompact_Icc.prod hDs).image (continuous_snd.sub (continuous_fst.smul continuous_const))
  obtain ⟨C,hC⟩ := (hDs.image hDc.norm).bddAbove
  let B : ℝ := max C 0
  let bound : E→ℝ := K.indicator (fun _=>B)
  have hB : 0≤B := le_max_right _ _
  have hbd (x : E) : ‖D x‖≤B := by
    by_cases hx : x∈tsupport D
    · exact (hC ⟨x,hx,rfl⟩).trans (le_max_left _ _)
    · have hz : D x=0 := image_eq_zero_of_notMem_tsupport hx
      simpa only [hz,norm_zero] using hB
  have hbound : Integrable bound μ :=
    (integrable_indicator_iff hKc.measurableSet).mpr (integrableOn_const hKc.measure_lt_top.ne)
  have hUni : ∀ x : E, ∀ t ∈ Ioo (-1:ℝ) 1, ‖F' t x‖≤bound x := by
    intro x t ht
    by_cases hx : x∈K
    · change ‖D (x+t • v)‖≤K.indicator (fun _=>B) x
      rw [indicator_of_mem hx]
      exact hbd (x+t • v)
    · have hz : x+t • v ∉ tsupport D := by
        intro hy
        exact hx ⟨(t,x+t • v),⟨⟨ht.1.le,ht.2.le⟩,hy⟩,add_sub_cancel_right _ _⟩
      have hz0 : D (x+t • v)=0 := image_eq_zero_of_notMem_tsupport hz
      change ‖D (x+t • v)‖≤K.indicator (fun _=>B) x
      rw [hz0,indicator_of_notMem hx,norm_zero]
  have hDiff (x : E) (t : ℝ) : HasDerivAt (fun s=> F s x) (F' t x) t :=
    (hf.differentiable (by simp) (x+t • v)).hasFDerivAt.comp_hasDerivAt t
      (actual_compact_stokes_translate_ray_derivative x v t)
  have hcAll (t : ℝ) : Continuous (F t) := hf.continuous.comp (continuous_add_const _)
  have hF0 : F 0=f := funext fun x=>by simp [F]
  have hD0 : F' 0=D := funext fun x=>by simp [F']
  have hF0int : Integrable (F 0) μ := hF0.symm ▸ hf.continuous.integrable_of_hasCompactSupport hK
  have hD0meas : AEStronglyMeasurable (F' 0) μ := hD0.symm ▸ hDc.aestronglyMeasurable
  have hDerivative := (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (μ:=μ) (F:=F) (F':=F') (bound:=bound)
    (Ioo_mem_nhds (show (-1:ℝ)<0 by norm_num) zero_lt_one)
    (Eventually.of_forall fun t=>(hcAll t).aestronglyMeasurable)
    hF0int hD0meas (Eventually.of_forall hUni) hbound
    (Eventually.of_forall fun x t _=>hDiff x t)).2
  have hConstant : (fun t : ℝ=>∫ x,F t x ∂μ)=(fun _ : ℝ=>∫ x,f x ∂μ) := by
    funext t
    exact integral_add_right_eq_self (μ:=μ) f (t • v)
  rw [hConstant,hD0] at hDerivative
  exact hDerivative.unique (hasDerivAt_const 0 (∫ x,f x ∂μ))

#print axioms actual_compact_stokes_translate_ray_derivative
#print axioms actual_compact_support_directional_integral_zero
end CannasHarness.Smooth.Ch30ActualVolumeStokes
