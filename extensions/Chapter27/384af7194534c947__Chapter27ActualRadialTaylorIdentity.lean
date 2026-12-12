import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 18000000
noncomputable section
open Set Filter Topology MeasureTheory
open scoped ContDiff Interval
namespace CannasHarness.Ch27MorseTaylor

/-- Actual native second derivative remainder identity, proved by FTC
and integration by parts. No Taylor identity/remainder witness input. -/
theorem actual_scalar_quadratic_remainder (U : Set ℝ) (hU : IsOpen U)
    (φ : ℝ → ℝ) (hφ : ContDiffOn ℝ ∞ φ U) (hsub : Icc (0 : ℝ) 1 ⊆ U) :
    φ 1 = φ 0 + deriv φ 0 + ∫ t : ℝ in 0..1, (1-t) * deriv (deriv φ) t := by
  let D := deriv φ
  let H := deriv D
  have hD : ContDiffOn ℝ ∞ D U := hφ.deriv_of_isOpen hU (by simp)
  have hH : ContDiffOn ℝ ∞ H U := hD.deriv_of_isOpen hU (by simp)
  have hdφ (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) : DifferentiableAt ℝ φ t :=
    (hφ.differentiableOn (by simp) t (hsub ht)).differentiableAt (hU.mem_nhds (hsub ht))
  have hdD (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) : HasDerivAt D (H t) t :=
    ((hD.differentiableOn (by simp) t (hsub ht)).differentiableAt
      (hU.mem_nhds (hsub ht))).hasDerivAt
  have hiD : IntervalIntegrable D volume 0 1 :=
    (hD.continuousOn.mono hsub).intervalIntegrable_of_Icc zero_le_one
  have hiH : IntervalIntegrable H volume 0 1 :=
    (hH.continuousOn.mono hsub).intervalIntegrable_of_Icc zero_le_one
  have hW : ContinuousOn (fun t : ℝ => 1-t) (Icc (0 : ℝ) 1) := by fun_prop
  have hiW : IntervalIntegrable (fun t : ℝ => (1-t)*H t) volume 0 1 :=
    (hW.mul (hH.continuousOn.mono hsub)).intervalIntegrable_of_Icc zero_le_one
  have hFTC : (∫ t : ℝ in 0..1, D t) = φ 1 - φ 0 :=
    intervalIntegral.integral_deriv_eq_sub (by simpa only [uIcc_of_le zero_le_one] using hdφ) hiD
  have hProd := intervalIntegral.integral_deriv_mul_eq_sub_of_hasDerivAt
    (a := (0 : ℝ)) (b := 1) (u := fun t : ℝ => 1-t) (v := D)
    (u' := fun _ : ℝ => -1) (v' := H)
    (by simpa only [uIcc_of_le zero_le_one] using hW)
    (by simpa only [uIcc_of_le zero_le_one] using hD.continuousOn.mono hsub)
    (fun t _ => by simpa only [Pi.sub_apply,id_eq,zero_sub] using!
      (hasDerivAt_const (x := t) (c := (1 : ℝ))).sub (hasDerivAt_id t))
    (fun t ht => hdD t (Ioo_subset_Icc_self (by simpa using ht)))
    intervalIntegrable_const hiH
  rw [intervalIntegral.integral_add (hiD.const_mul (-1)) hiW,
    intervalIntegral.integral_const_mul,hFTC] at hProd
  dsimp only [D,H] at hProd ⊢
  linarith

section Native
variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- Actual native multidimensional Hessian Taylor identity along the
TRUE segment in a genuine open smooth domain. Both derivatives of the
actual line restriction are derived from native chain rules; no local
Taylor/coefficient/derivative formula is supplied. -/
theorem actual_native_hessian_remainder (U : Set V) (hU : IsOpen U)
    (f : V → ℝ) (hf : ContDiffOn ℝ ∞ f U) (z w : V)
    (hs : MapsTo (fun t : ℝ => z+t • w) (Icc (0 : ℝ) 1) U) :
    f (z+w) = f z + fderiv ℝ f z w +
      ∫ t : ℝ in 0..1, (1-t) * fderiv ℝ (fderiv ℝ f) (z+t • w) w w := by
  let line : ℝ → V := fun t => z+t • w
  let T : Set ℝ := line ⁻¹' U
  let φ : ℝ → ℝ := f ∘ line
  let D : ℝ → ℝ := fun t => fderiv ℝ f (line t) w
  have hl (t : ℝ) : HasDerivAt line w t := by
    simpa only [line,zero_add,one_smul] using!
      (hasDerivAt_const (𝕜 := ℝ) (c := z) (x := t)).add ((hasDerivAt_id t).smul_const w)
  have hline : ContDiff ℝ ∞ line := by dsimp [line]; fun_prop
  have hT : IsOpen T := hU.preimage hline.continuous
  have hφ : ContDiffOn ℝ ∞ φ T := hf.comp hline.contDiffOn (fun _ ht => ht)
  have hfirst (t : ℝ) (ht : t ∈ T) : deriv φ t = D t := by
    have hd := (hf.differentiableOn (by simp) _ ht).differentiableAt (hU.mem_nhds ht)
    exact (hd.hasFDerivAt.comp_hasDerivAt t (hl t)).deriv
  have hsecond (t : ℝ) (ht : t ∈ T) :
      deriv (deriv φ) t = fderiv ℝ (fderiv ℝ f) (line t) w w := by
    have hF2 : ContDiffOn ℝ ∞ (fderiv ℝ f) U := hf.fderiv_of_isOpen hU (by simp)
    have hd := (hF2.differentiableOn (by simp) _ ht).differentiableAt (hU.mem_nhds ht)
    have hdD : HasDerivAt D (fderiv ℝ (fderiv ℝ f) (line t) w w) t := by
      simpa only [map_zero,add_zero,zero_add] using!
        (hd.hasFDerivAt.comp_hasDerivAt t (hl t)).clm_apply
          (hasDerivAt_const (𝕜 := ℝ) (c := w) (x := t))
    have heq : deriv φ =ᶠ[𝓝 t] D := by
      filter_upwards [hT.mem_nhds ht] with r hr
      exact hfirst r hr
    exact heq.deriv_eq.trans hdD.deriv
  have hI := actual_scalar_quadratic_remainder T hT φ hφ hs
  have hzero : (0 : ℝ) ∈ T := hs ⟨le_rfl,zero_le_one⟩
  rw [hfirst 0 hzero] at hI
  have hint : (∫ t : ℝ in 0..1, (1-t)*deriv (deriv φ) t) =
      ∫ t : ℝ in 0..1, (1-t)*fderiv ℝ (fderiv ℝ f) (z+t • w) w w := by
    apply intervalIntegral.integral_congr
    intro t ht
    exact congrArg (fun r : ℝ => (1-t)*r)
      (hsecond t (hs (by simpa only [uIcc_of_le zero_le_one] using ht)))
  rw [hint] at hI
  simpa only [φ,Function.comp_apply,line,D,zero_smul,one_smul,add_zero] using hI
end Native
#print axioms actual_scalar_quadratic_remainder
#print axioms actual_native_hessian_remainder
end CannasHarness.Ch27MorseTaylor
