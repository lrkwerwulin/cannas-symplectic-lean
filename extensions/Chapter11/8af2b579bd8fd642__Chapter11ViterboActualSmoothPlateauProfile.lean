import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-! Smooth radial plateau with positive slope beyond the plateau
and an exactly affine tail. The slope is the actual smooth
transition, not an additional hypothesis of the profile. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 280000
noncomputable section
open Set Function Filter Topology MeasureTheory
open scoped ContDiff

namespace CannasHarness.Smooth.Ch11ViterboActualSmoothPlateauProfile

def actualViterboRamp (s : ℝ) : ℝ := Real.smoothTransition (s-1)

def actualViterboFlatRadialProfile (a s : ℝ) : ℝ :=
  a*(∫ u in (0:ℝ)..s,actualViterboRamp u)

theorem actual_viterbo_ramp_contDiff : ContDiff ℝ ∞ actualViterboRamp :=
  Real.smoothTransition.contDiff.comp (contDiff_id.sub contDiff_const)

theorem actual_viterbo_ramp_zero {s : ℝ} (hs : s≤1) : actualViterboRamp s=0 :=
  Real.smoothTransition.zero_of_nonpos (sub_nonpos.mpr hs)

theorem actual_viterbo_ramp_one {s : ℝ} (hs : 2≤s) : actualViterboRamp s=1 :=
  Real.smoothTransition.one_of_one_le (by linarith only [hs])

theorem actual_viterbo_ramp_pos {s : ℝ} (hs : 1<s) : 0<actualViterboRamp s :=
  Real.smoothTransition.pos_of_pos (sub_pos.mpr hs)

theorem actual_viterbo_flat_profile_hasDerivAt (a s : ℝ) :
    HasDerivAt (actualViterboFlatRadialProfile a) (a*actualViterboRamp s) s := by
  have hc := actual_viterbo_ramp_contDiff.continuous
  have h := intervalIntegral.integral_hasDerivAt_right (hc.intervalIntegrable 0 s)
    hc.stronglyMeasurable.stronglyMeasurableAtFilter hc.continuousAt
  exact h.const_mul a

theorem actual_viterbo_flat_profile_contDiff (a : ℝ) :
    ContDiff ℝ ∞ (actualViterboFlatRadialProfile a) := by
  apply contDiff_infty_iff_deriv.mpr
  refine ⟨fun s=>(actual_viterbo_flat_profile_hasDerivAt a s).differentiableAt,?_⟩
  rw [show deriv (actualViterboFlatRadialProfile a)=fun s=>a*actualViterboRamp s from
    funext fun s=>(actual_viterbo_flat_profile_hasDerivAt a s).deriv]
  exact contDiff_const.mul actual_viterbo_ramp_contDiff

theorem actual_viterbo_flat_profile_zero (a : ℝ) {s : ℝ} (hs : s≤1) :
    actualViterboFlatRadialProfile a s=0 := by
  have h : (∫ u in (0:ℝ)..s,actualViterboRamp u)=∫ _u in (0:ℝ)..s,(0:ℝ) := by
    apply intervalIntegral.integral_congr
    intro z hz
    rcases mem_uIcc.mp hz with hh|hh
    · exact actual_viterbo_ramp_zero (hh.2.trans hs)
    · exact actual_viterbo_ramp_zero (hh.2.trans zero_le_one)
  simp only [actualViterboFlatRadialProfile,h,intervalIntegral.integral_zero,mul_zero]

theorem actual_viterbo_flat_profile_strict_after (a : ℝ) (ha : 0<a) :
    StrictMonoOn (actualViterboFlatRadialProfile a) (Ici 1) := by
  apply strictMonoOn_of_deriv_pos (convex_Ici 1) (actual_viterbo_flat_profile_contDiff a).continuous.continuousOn
  intro s hs
  rw [interior_Ici] at hs
  rw [(actual_viterbo_flat_profile_hasDerivAt a s).deriv]
  exact mul_pos ha (actual_viterbo_ramp_pos hs)

theorem actual_viterbo_flat_profile_pos (a : ℝ) (ha : 0<a) {s : ℝ} (hs : 1<s) :
    0<actualViterboFlatRadialProfile a s := by
  have hh := actual_viterbo_flat_profile_strict_after a ha (self_mem_Ici) (mem_Ici.mpr hs.le) hs
  rwa [actual_viterbo_flat_profile_zero a (le_refl (1:ℝ))] at hh

theorem actual_viterbo_flat_profile_exact_tail (a : ℝ) {s : ℝ} (hs : 2≤s) :
    actualViterboFlatRadialProfile a s=
      a*s+(actualViterboFlatRadialProfile a 2-a*2) := by
  have hc := actual_viterbo_ramp_contDiff.continuous
  have h : (∫ u in (2:ℝ)..s,actualViterboRamp u)=∫ _u in (2:ℝ)..s,(1:ℝ) := by
    apply intervalIntegral.integral_congr
    rw [uIcc_of_le hs]
    intro z hz
    exact actual_viterbo_ramp_one hz.1
  unfold actualViterboFlatRadialProfile
  rw [←intervalIntegral.integral_add_adjacent_intervals
    (hc.intervalIntegrable 0 2) (hc.intervalIntegrable 2 s),h,intervalIntegral.integral_const,smul_eq_mul,mul_one]
  ring

#print axioms actual_viterbo_flat_profile_strict_after
#print axioms actual_viterbo_flat_profile_exact_tail
end CannasHarness.Smooth.Ch11ViterboActualSmoothPlateauProfile
