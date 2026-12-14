import CannasHarness.Chapter19ActualConservativeWorkIncrement
import Mathlib.Analysis.InnerProductSpace.LinearMap

/-! The missing original §19.1 Fréchet derivative of the actual
reference work. The author erratum changes the mechanical potential
to negative work, so its derivative is the negative force covector. -/

set_option autoImplicit false
set_option warningAsError true
noncomputable section
open Set Filter
open scoped ContDiff Topology RealInnerProductSpace Interval
namespace CannasHarness.Smooth.Ch19ConservativePotential

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

theorem actual_segment_linear_error_le {F : E → E} (hF : Continuous F)
    {x h : E} {ε : ℝ} (hbound : ∀ t ∈ Icc (0 : ℝ) 1, ‖F (x + t • h) - F x‖ ≤ ε) :
    ‖segmentWork F x h - ⟪F x,h⟫‖ ≤ ε * ‖h‖ := by
  have hempty : (∫ _ in (0 : ℝ)..1, ⟪F x,h⟫) = ⟪F x,h⟫ := by simp
  have hc : Continuous (fun _ : ℝ => ⟪F x,h⟫) := continuous_const
  have he : segmentWork F x h - (∫ _ in (0 : ℝ)..1, ⟪F x,h⟫) =
      ∫ t in (0 : ℝ)..1, ⟪F (x + t • h) - F x,h⟫ := by
    unfold segmentWork
    rw [← intervalIntegral.integral_sub
      ((actual_segment_integrand_continuous hF x h).intervalIntegrable 0 1)
      (hc.intervalIntegrable 0 1)]
    simp only [inner_sub_left]
  rw [hempty] at he
  rw [he]
  have hi := intervalIntegral.norm_integral_le_of_norm_le_const
    (a := (0 : ℝ)) (b := (1 : ℝ)) (C := ε * ‖h‖)
    (f := fun t : ℝ => ⟪F (x + t • h) - F x,h⟫) (by
      intro t ht
      have ht' : t ∈ Icc (0 : ℝ) 1 := Ioc_subset_Icc_self
        (by simpa only [uIoc_of_le zero_le_one] using ht)
      exact (norm_inner_le_norm (𝕜 := ℝ) _ _).trans
        (mul_le_mul_of_nonneg_right (hbound t ht') (norm_nonneg h)))
  simpa only [sub_zero,abs_one,mul_one] using hi

theorem actual_reference_work_hasFDerivAt {F : E → E} (hF : Continuous F)
    (hp : SmoothPathIndependent F) (p x : E) :
    HasFDerivAt (referenceWork F p) (innerSL ℝ (F x)) x := by
  rw [hasFDerivAt_iff_isLittleO_nhds_zero]
  apply Asymptotics.IsLittleO.of_bound
  intro ε hε
  obtain ⟨δ,hδ,hδF⟩ := Metric.continuousAt_iff.mp (hF.continuousAt (x := x)) ε hε
  filter_upwards [Metric.ball_mem_nhds (0 : E) hδ] with h hh
  have hh' : ‖h‖ < δ := by simpa only [Metric.mem_ball,dist_zero_right] using hh
  have hm (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) : ‖F (x + t • h) - F x‖ ≤ ε := by
    have ht' : |t| ≤ 1 := by simpa only [abs_of_nonneg ht.1] using ht.2
    have hs : dist (x + t • h) x < δ := by
      rw [dist_eq_norm,add_sub_cancel_left,norm_smul,Real.norm_eq_abs]
      calc
        |t| * ‖h‖ ≤ 1 * ‖h‖ := mul_le_mul_of_nonneg_right ht' (norm_nonneg h)
        _ < δ := by simpa only [one_mul] using hh'
    have hk : ‖F (x + t • h) - F x‖ < ε := by simpa only [dist_eq_norm] using hδF hs
    exact hk.le
  change ‖referenceWork F p (x + h) - referenceWork F p x - (innerSL ℝ (F x)) h‖ ≤ ε * ‖h‖
  rw [actual_reference_work_increment hF hp p x h,add_sub_cancel_left,innerSL_apply_apply]
  exact actual_segment_linear_error_le hF hm

def correctedMechanicalPotential (F : E → E) (p x : E) : ℝ := -referenceWork F p x

theorem actual_corrected_potential_hasFDerivAt {F : E → E} (hF : Continuous F)
    (hp : SmoothPathIndependent F) (p x : E) :
    HasFDerivAt (correctedMechanicalPotential F p) (-(innerSL ℝ (F x))) x :=
  (actual_reference_work_hasFDerivAt hF hp p x).neg

theorem actual_force_eq_neg_potential_differential {F : E → E} (hF : Continuous F)
    (hp : SmoothPathIndependent F) (p x : E) :
    innerSL ℝ (F x) = -fderiv ℝ (correctedMechanicalPotential F p) x := by
  rw [(actual_corrected_potential_hasFDerivAt hF hp p x).fderiv,neg_neg]

#print axioms actual_segment_linear_error_le
#print axioms actual_reference_work_hasFDerivAt
#print axioms actual_corrected_potential_hasFDerivAt
#print axioms actual_force_eq_neg_potential_differential

end CannasHarness.Smooth.Ch19ConservativePotential
