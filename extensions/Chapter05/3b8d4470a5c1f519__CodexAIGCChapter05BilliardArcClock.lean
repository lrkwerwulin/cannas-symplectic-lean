import CannasHarness.CodexAIGCChapter05BilliardAnnulusSet
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff

set_option autoImplicit false
noncomputable section
open scoped ContDiff Manifold Topology
open Set Filter MeasureTheory

namespace CannasHarness.Smooth.Ch05Billiard

/-- Signed arclength from the marked origin. Negative parameter values retain
their orientation via the signed interval integral. -/
def arclengthClock (ρ : ℝ → Plane) (t : ℝ) : ℝ :=
  ∫ s in (0 : ℝ)..t, ‖deriv ρ s‖

theorem arclengthClock_zero (ρ : ℝ → Plane) : arclengthClock ρ 0 = 0 := by
  simp [arclengthClock]

theorem hasDerivAt_arclengthClock
    (ρ : ℝ → Plane) (hρ : ContDiff ℝ ∞ ρ) (t : ℝ) :
    HasDerivAt (arclengthClock ρ) ‖deriv ρ t‖ t := by
  have hcont : Continuous (fun s ↦ ‖deriv ρ s‖) :=
    ((contDiff_infty_iff_deriv.mp hρ).2.continuous).norm
  exact intervalIntegral.integral_hasDerivAt_right
    (hcont.intervalIntegrable 0 t) hcont.aestronglyMeasurable.stronglyMeasurableAtFilter
    hcont.continuousAt

theorem arclengthClock_smooth (ρ : ℝ → Plane) (hρ : ContDiff ℝ ∞ ρ)
    (hreg : ∀ t, deriv ρ t ≠ 0) : ContDiff ℝ ∞ (arclengthClock ρ) := by
  have heq : deriv (arclengthClock ρ) = fun t ↦ ‖deriv ρ t‖ :=
    funext fun t ↦ (hasDerivAt_arclengthClock ρ hρ t).deriv
  refine contDiff_infty_iff_deriv.mpr ⟨fun t ↦ (hasDerivAt_arclengthClock ρ hρ t).differentiableAt,?_⟩
  rw [heq]
  exact ContDiff.norm ℝ (contDiff_infty_iff_deriv.mp hρ).2 hreg

theorem arclengthClock_strictMono (ρ : ℝ → Plane) (hρ : ContDiff ℝ ∞ ρ)
    (hreg : ∀ t, deriv ρ t ≠ 0) : StrictMono (arclengthClock ρ) :=
  strictMono_of_hasDerivAt_pos (hasDerivAt_arclengthClock ρ hρ)
    (fun t ↦ norm_pos_iff.mpr (hreg t))

theorem periodic_deriv_of_periodic (ρ : ℝ → Plane) (T : ℝ)
    (h : Function.Periodic ρ T) : Function.Periodic (deriv ρ) T := by
  intro t
  rw [← deriv_comp_add_const]
  exact congrArg (fun f : ℝ → Plane ↦ deriv f t) (funext h)

/-- An old period translates the arclength coordinate by the total length.
This holds for every integer multiple, positive or negative. -/
theorem arclengthClock_add_zsmul (ρ : ℝ → Plane) (T : ℝ)
    (hρ : ContDiff ℝ ∞ ρ) (hper : Function.Periodic ρ T) (t : ℝ) (n : ℤ) :
    arclengthClock ρ (t+n • T) = arclengthClock ρ t+n • arclengthClock ρ T := by
  let f : ℝ → ℝ := fun t ↦ ‖deriv ρ t‖
  have hf : Function.Periodic f T := fun t ↦ congrArg norm ((periodic_deriv_of_periodic ρ T hper) t)
  have hc : Continuous f := ((contDiff_infty_iff_deriv.mp hρ).2.continuous).norm
  have hi : ∀ a b, IntervalIntegrable f volume a b := fun a b ↦ hc.intervalIntegrable a b
  change (∫ s in 0..t+n • T, f s) = (∫ s in 0..t, f s) + n • ∫ s in 0..T, f s
  calc
    (∫ s in 0..t+n • T, f s) = (∫ s in 0..t, f s) + ∫ s in t..t+n • T, f s :=
      (intervalIntegral.integral_add_adjacent_intervals (hi 0 t) (hi t (t+n • T))).symm
    _ = _ := by
      rw [hf.intervalIntegral_add_zsmul_eq n t hi,hf.intervalIntegral_add_eq t 0,zero_add]

theorem arclengthClock_length_pos (ρ : ℝ → Plane) (T : ℝ) (hT : 0 < T)
    (hρ : ContDiff ℝ ∞ ρ) (hreg : ∀ t, deriv ρ t ≠ 0) : 0 < arclengthClock ρ T := by
  simpa only [arclengthClock_zero] using (arclengthClock_strictMono ρ hρ hreg) hT

theorem arclengthClock_surjective (ρ : ℝ → Plane) (T : ℝ) (hT : 0 < T)
    (hρ : ContDiff ℝ ∞ ρ) (hreg : ∀ t, deriv ρ t ≠ 0)
    (hper : Function.Periodic ρ T) : Function.Surjective (arclengthClock ρ) := by
  intro y
  let L := arclengthClock ρ T
  have hL : 0 < L := arclengthClock_length_pos ρ T hT hρ hreg
  obtain ⟨n,hn⟩ := exists_nat_gt (|y|/L)
  have hN : |y| < (n : ℝ)*L := (div_lt_iff₀ hL).mp hn
  have hLle : -((n : ℝ)* L) ≤ y := by
    have := neg_abs_le y
    linarith
  have hRle : y ≤ (n : ℝ)*L := (le_abs_self y).trans hN.le
  have hg (m : ℤ) : arclengthClock ρ (m • T) = (m : ℝ)*L := by
    simpa only [zero_add,arclengthClock_zero,zsmul_eq_mul] using
      arclengthClock_add_zsmul ρ T hρ hper 0 m
  let a := -(n : ℤ) • T
  let b := (n : ℤ) • T
  have ha : arclengthClock ρ a = -(n : ℝ)*L := by
    simpa only [Int.cast_neg,Int.cast_natCast] using hg (-(n : ℤ))
  have hb : arclengthClock ρ b = (n : ℝ)*L := by simpa only [Int.cast_natCast] using hg (n : ℤ)
  have hab : a ≤ b := (arclengthClock_strictMono ρ hρ hreg).le_iff_le.mp
    (show arclengthClock ρ a ≤ arclengthClock ρ b by rw [ha,hb]; linarith)
  have hy : y ∈ Icc (arclengthClock ρ a) (arclengthClock ρ b) := by
    rw [ha,hb]
    exact ⟨by linarith,hRle⟩
  obtain ⟨t,_,ht⟩ := intermediate_value_Icc hab (arclengthClock_smooth ρ hρ hreg).continuous.continuousOn hy
  exact ⟨t,ht⟩

def arclengthOrderIso (ρ : ℝ → Plane) (T : ℝ) (hT : 0 < T)
    (hρ : ContDiff ℝ ∞ ρ) (hreg : ∀ t, deriv ρ t ≠ 0)
    (hper : Function.Periodic ρ T) : ℝ ≃o ℝ :=
  StrictMono.orderIsoOfSurjective _ (arclengthClock_strictMono ρ hρ hreg)
    (arclengthClock_surjective ρ T hT hρ hreg hper)

theorem arclengthOrderIso_apply (ρ : ℝ → Plane) (T : ℝ) (hT : 0 < T)
    (hρ : ContDiff ℝ ∞ ρ) (hreg : ∀ t, deriv ρ t ≠ 0)
    (hper : Function.Periodic ρ T) (t : ℝ) :
    arclengthOrderIso ρ T hT hρ hreg hper t = arclengthClock ρ t := rfl

end CannasHarness.Smooth.Ch05Billiard
