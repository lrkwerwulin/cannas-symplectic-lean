import CannasHarness.Chapter11ViterboActualLpIntegratedUnique

/-! The actual square-integrable velocity is a weak derivative against
all C¹-periodic scalar test values, by the true integrated product rule. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 65000000
set_option synthInstance.maxHeartbeats 300000
noncomputable section
open Set Function Filter Topology MeasureTheory
open scoped ContDiff ENNReal

namespace CannasHarness.Smooth.Ch11ViterboActualLpWeakDerivative
open Ch11ViterboActualSmoothPeriodicInverse Ch11ViterboActualPeriodicLpRepresentative
open Ch11ViterboActualLpIntegratedODE Ch11ViterboActualLpIntegratedUnique
open Ch11ViterboActualIntegrableProductRule

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

theorem actual_viterbo_integral_solution_weak_derivative (J : E→L[ℝ]E) (k T : ℝ) (hT : 0≤T)
    (f : ActualViterboLpForcing E T) (x : ℝ→E)
    (hx : ActualViterboCyclicIntegralSolution J k T f x)
    (φ : ℝ→ℝ) (hφ : ContDiff ℝ 1 φ) (hφT : φ T=φ 0) :
    (∫ u in (0:ℝ)..T,deriv φ u•x u) =
      -(∫ u in (0:ℝ)..T,φ u•actualViterboIntegratedVelocity J k f x u) := by
  let g := actualViterboIntegratedVelocity J k f x
  let I := ContinuousLinearMap.id ℝ E
  let A (u : ℝ) := φ u•I
  let D (u : ℝ) := deriv φ u•I
  have hA : Continuous A := hφ.continuous.smul continuous_const
  have hD : Continuous D := (hφ.continuous_deriv le_rfl).smul continuous_const
  have hDer (t : ℝ) : HasDerivAt A (D t) t :=
    ((hφ.differentiable (by norm_num) t).hasDerivAt).smul_const I
  have hg : IntervalIntegrable g volume 0 T :=
    actual_viterbo_integrated_velocity_intervalIntegrable J k T f x hx.1 le_rfl hT le_rfl
  have hxRep {t : ℝ} (h0 : 0≤t) (ht : t≤T) :
      x t=x 0+∫ u in (0:ℝ)..t,g u := by
    rw [←hx.2.2 0 t le_rfl h0 ht]
    abel
  have hp := actual_viterbo_integrable_product_rule hT A D hA hD hDer g hg (x 0)
  rw [←hxRep hT le_rfl] at hp
  have heq : A T (x T)-A 0 (x 0)=0 := by simp [A,hφT,hx.2.1]
  rw [heq] at hp
  have hI :
      (∫ u in (0:ℝ)..T,D u (x 0+∫ v in (0:ℝ)..u,g v)+A u (g u))=
        ∫ u in (0:ℝ)..T,deriv φ u•x u+φ u•g u := by
    apply intervalIntegral.integral_congr
    intro u hu
    rw [uIcc_of_le hT] at hu
    change D u (x 0+∫ v in (0:ℝ)..u,g v)+A u (g u)=deriv φ u•x u+φ u•g u
    rw [←hxRep hu.1 hu.2]
    rfl
  rw [hI] at hp
  have hi₁ : IntervalIntegrable (fun u=>deriv φ u•x u) volume 0 T := by
    have hcont := (hφ.continuous_deriv le_rfl).continuousOn.smul hx.1
    rw [←uIcc_of_le hT] at hcont
    exact hcont.intervalIntegrable
  have hi₂ : IntervalIntegrable (fun u=>φ u•g u) volume 0 T :=
    actual_viterbo_continuous_operator_apply_integrable hT A hA g hg
  rw [intervalIntegral.integral_add hi₁ hi₂] at hp
  exact eq_neg_iff_add_eq_zero.mpr hp.symm

theorem actual_viterbo_Lp_inverse_weak_derivative (J : E→L[ℝ]E)
    (hJ : ∀v,J (J v)=-v) (k T : ℝ) (hT : 0≤T)
    (hn : ∀m : ℤ,(m:ℝ)*(2*Real.pi)≠k*T) (f : ActualViterboLpForcing E T)
    (φ : ℝ→ℝ) (hφ : ContDiff ℝ 1 φ) (hφT : φ T=φ 0) :
    let x := actualViterboPeriodicInverse J k T f
    (∫ u in (0:ℝ)..T,deriv φ u•x u) =
      -(∫ u in (0:ℝ)..T,φ u•actualViterboIntegratedVelocity J k f x u) :=
  actual_viterbo_integral_solution_weak_derivative J k T hT f _
    (actual_viterbo_Lp_integrated_ode_exists_unique J hJ k T hT hn f).1 φ hφ hφT

#print axioms actual_viterbo_integral_solution_weak_derivative
#print axioms actual_viterbo_Lp_inverse_weak_derivative
end CannasHarness.Smooth.Ch11ViterboActualLpWeakDerivative

