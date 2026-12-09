import CannasHarness.CodexAIGCChapter30NativeWeightedRadialCutoffIntegral
import CannasHarness.CodexAIGCChapter30NativePolarCompactChart

/-! The exact ordinary radial shell integral versus a fixed interval.
The squared-radius profile has total derivative mass one. -/

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 4200000

noncomputable section
open scoped Manifold ContDiff Topology Interval
open Metric Set Filter MeasureTheory Module
open CannasHarness.Smooth.NativeCutoffStokes

namespace CannasHarness.Smooth.NativeCartanExcision

def flatSquaredProfile (t : ℝ) : ℝ := nativeFlatAnnulusProfile (t^2)

def flatSquaredScaledCutoff (ε : ℝ) (s : ℝ) : ℝ := nativeFlatAnnulusProfile (s / ε^2)

theorem flatSquaredProfile_smooth : ContDiff ℝ ∞ flatSquaredProfile :=
  nativeFlatAnnulusProfile_smooth.comp (contDiff_id.pow 2)

theorem flatSquaredScaledCutoff_smooth (ε : ℝ) : ContDiff ℝ ∞ (flatSquaredScaledCutoff ε) :=
  nativeFlatAnnulusProfile_smooth.comp (contDiff_id.div_const _)

theorem flatSquaredProfile_deriv (t : ℝ) :
    deriv flatSquaredProfile t = 2*t*deriv nativeFlatAnnulusProfile (t^2) := by
  have h := (nativeFlatAnnulusProfile_smooth.differentiable (by simp) (t^2)).hasDerivAt.comp t
    ((hasDerivAt_id t).pow 2)
  change HasDerivAt flatSquaredProfile (deriv nativeFlatAnnulusProfile (t^2) * (2*t^(2-1)*1)) t at h
  rw [h.deriv]
  ring

theorem flatSquaredScaledCutoff_deriv (ε s : ℝ) :
    deriv (flatSquaredScaledCutoff ε) s =
      (ε^2)⁻¹ * deriv nativeFlatAnnulusProfile (s/ε^2) := by
  have h := (nativeFlatAnnulusProfile_smooth.differentiable (by simp) (s/ε^2)).hasDerivAt.comp s
    ((hasDerivAt_id s).div_const (ε^2))
  change HasDerivAt (flatSquaredScaledCutoff ε)
    (deriv nativeFlatAnnulusProfile (s/ε^2) * (1 / ε^2)) s at h
  rw [h.deriv,one_div,mul_comm]

theorem flatSquaredScaledCutoffRate (ε r : ℝ) (he : ε ≠ 0) :
    squaredRadialCutoffRate (flatSquaredScaledCutoff ε) r =
      ε⁻¹ * deriv flatSquaredProfile (r/ε) := by
  unfold squaredRadialCutoffRate
  rw [flatSquaredScaledCutoff_deriv,flatSquaredProfile_deriv,div_pow]
  field_simp [he]

theorem flatSquaredProfile_deriv_off {r : ℝ} (hr : 0 ≤ r)
    (hout : r ∉ Ioo (1 : ℝ) 2) : deriv flatSquaredProfile r = 0 := by
  rw [flatSquaredProfile_deriv,nativeFlatAnnulusProfile_deriv_off, mul_zero]
  intro hx
  have h1 : 1 < r := by
    by_contra! h
    exact (not_lt_of_ge (by nlinarith [mul_nonneg hr (sub_nonneg.mpr h)] : r^2 ≤ 1)) hx.1
  have h2 : r < 2 := by
    by_contra! h
    exact (not_lt_of_ge (by nlinarith : 2 ≤ r^2)) hx.2
  exact hout ⟨h1,h2⟩

/-- For positive epsilon the actual oriented shell integral equals the
fixed-profile average using the true boundary function at radius εt. -/
theorem flatSquaredShell_rescaled (g : ℝ → ℝ) {ε : ℝ} (hε : 0 < ε) :
    (∫ r in Ioi (0:ℝ), squaredRadialCutoffRate (flatSquaredScaledCutoff ε) r * g r) =
      ∫ t in (1:ℝ)..(2:ℝ), deriv flatSquaredProfile t * g (ε*t) := by
  let F : ℝ → ℝ := fun r => deriv flatSquaredProfile (r/ε) * g r
  have hε2 : ε ≤ 2*ε := by linarith
  have hsub : Ioc ε (2*ε) ⊆ Ioi (0:ℝ) := fun _ hr => hε.trans hr.1
  have hp := setIntegral_eq_of_subset_of_forall_sdiff_eq_zero (μ := volume)
    measurableSet_Ioi hsub (f := fun r => squaredRadialCutoffRate (flatSquaredScaledCutoff ε) r * g r)
    (fun r hr => by
      rw [flatSquaredScaledCutoffRate ε r hε.ne',flatSquaredProfile_deriv_off,mul_zero,zero_mul]
      · exact div_nonneg hr.1.le hε.le
      · intro h
        have hlo : ε < r := by simpa only [one_mul] using (lt_div_iff₀ hε).mp h.1
        exact hr.2 ⟨hlo,((div_lt_iff₀ hε).mp h.2).le⟩)
  calc
    _ = ∫ r in ε..2*ε, squaredRadialCutoffRate (flatSquaredScaledCutoff ε) r * g r := by
      rw [intervalIntegral.integral_of_le hε2]
      exact hp
    _ = ε⁻¹ * ∫ r in ε..2*ε, F r := by
      rw [← intervalIntegral.integral_const_mul]
      apply intervalIntegral.integral_congr
      intro r _
      change squaredRadialCutoffRate (flatSquaredScaledCutoff ε) r * g r = ε⁻¹ * F r
      rw [flatSquaredScaledCutoffRate ε r hε.ne']
      dsimp [F]
      ring
    _ = ∫ t in (1:ℝ)..(2:ℝ), F (ε*t) := by
      rw [intervalIntegral.integral_comp_mul_left F hε.ne',smul_eq_mul,mul_one,mul_comm ε 2]
    _ = _ := by
      apply intervalIntegral.integral_congr
      intro t _
      dsimp [F]
      rw [mul_comm ε t,mul_div_cancel_right₀ t hε.ne',mul_comm t ε]

theorem flatSquaredShell_tendsto (g : ℝ → ℝ) (hg : Continuous g) :
    Tendsto (fun ε => ∫ r in Ioi (0:ℝ),
      squaredRadialCutoffRate (flatSquaredScaledCutoff ε) r * g r)
      (𝓝[>] (0:ℝ)) (𝓝 (g 0)) := by
  let G (ε : ℝ) := ∫ t in (1:ℝ)..(2:ℝ), deriv flatSquaredProfile t * g (ε*t)
  have hD := flatSquaredProfile_smooth.continuous_deriv (by simp)
  have hG : Continuous G :=
    intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
      ((hD.comp (continuous_snd : Continuous (Prod.snd : ℝ×ℝ → ℝ))).mul
        (hg.comp (continuous_fst.mul continuous_snd))) 1 2
  have hφ0 : flatSquaredProfile 1 = 0 := by
    unfold flatSquaredProfile
    rw [one_pow,nativeFlatAnnulusProfile_eq_zero le_rfl]
  have hφ1 : flatSquaredProfile 2 = 1 := nativeFlatAnnulusProfile_eq_one (by norm_num)
  have hG0 : G 0 = g 0 := by
    have hFTC := intervalIntegral.integral_deriv_eq_sub (f := flatSquaredProfile) (a := 1) (b := 2)
      (fun r _ => flatSquaredProfile_smooth.differentiable (by simp) r) (hD.intervalIntegrable 1 2)
    unfold G
    simp only [zero_mul]
    rw [intervalIntegral.integral_mul_const,hFTC,hφ0,hφ1,sub_zero,one_mul]
  have ht : Tendsto G (𝓝[>] (0:ℝ)) (𝓝 (g 0)) := hG0 ▸ hG.continuousAt.continuousWithinAt
  apply ht.congr'
  filter_upwards [self_mem_nhdsWithin (a := (0:ℝ)) (s := Ioi 0)] with ε hε
  exact (flatSquaredShell_rescaled g hε).symm

end CannasHarness.Smooth.NativeCartanExcision
