import CannasHarness.Chapter18CompactPathIntegral
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-! NEW narrow rechecked transport adapter. Historical source is
unchanged; every formerly missing linear/path primitive used here is
provided by the separately checked new reconstruction modules. -/

/-!
# Exact contact scalar transport up to both endpoints

Gray's pullback computation uses ordinary derivatives only in
the interior. Continuity of the actual coefficient and trajectory
evaluation carries the transport law to both original endpoints,
with the same positive integrating factor.
-/

set_option autoImplicit false

noncomputable section

open Set MeasureTheory
open scoped Interval

namespace CannasHarness.Smooth.Ch10GrayScalarTransportRepair

open Ch18CompactPathIntegral

theorem scalar_ODE_closed_from_interior (k f : ℝ → ℝ)
    (hk : ContinuousOn k (Icc (0 : ℝ) 1))
    (hf : ContinuousOn f (Icc (0 : ℝ) 1))
    (hODE : ∀ t ∈ Ioo (0 : ℝ) 1, HasDerivAt f (k t*f t) t)
    (t : UnitTime) :
    f t.1 = Real.exp (∫ s in (0 : ℝ)..t.1, k s) * f 0 := by
  let J := Icc (0 : ℝ) 1
  let kP : C(UnitTime,ℝ) := ⟨fun t ↦ k t.1,continuousOn_iff_continuous_restrict.mp hk⟩
  let K := extendPath kP
  have hK : Continuous K := extendPath_continuous kP
  have hKEq (s : ℝ) (hs : s ∈ J) : K s = k s := extendPath_of_mem kP hs
  let H : ℝ → ℝ := fun s ↦ ∫ u in (0 : ℝ)..s, K u
  have hH : Continuous H := intervalIntegral.continuous_primitive (fun a b ↦ hK.intervalIntegrable a b) 0
  let g : ℝ → ℝ := fun x ↦ Real.exp (-(H x)) * f x
  have hg : ContinuousOn g J := (Real.continuous_exp.comp hH.neg).continuousOn.mul hf
  have hgd (s : ℝ) (hs : s ∈ Ioo (0 : ℝ) 1) : HasDerivAt g 0 s := by
    have hD : HasDerivAt H (K s) s := intervalIntegral.integral_hasDerivAt_right
      (hK.intervalIntegrable 0 s) hK.aestronglyMeasurable.stronglyMeasurableAtFilter hK.continuousAt
    have hgD := hD.neg.exp.mul (hODE s hs)
    rw [hKEq s ⟨hs.1.le,hs.2.le⟩] at hgD
    have hz : Real.exp (-H s) * (-k s) * f s + Real.exp (-H s) * (k s*f s) = 0 := by ring
    exact hgD.congr_deriv hz
  have hEq : g t.1 = g 0 := by
    rcases eq_or_lt_of_le t.2.1 with hz | hpos
    · exact congrArg g hz.symm
    have hcc : Icc (0 : ℝ) t.1 ⊆ J := Icc_subset_Icc_right t.2.2
    have hoo : Ioo (0 : ℝ) t.1 ⊆ Ioo (0 : ℝ) 1 := Ioo_subset_Ioo_right t.2.2
    obtain ⟨s,hs,he⟩ := exists_hasDerivAt_eq_slope g (fun _ ↦ (0 : ℝ)) hpos
      (hg.mono hcc) (fun u hu ↦ hgd u (hoo hu))
    have hh : (g t.1 - g 0) / (t.1 - 0) = 0 := he.symm
    exact sub_eq_zero.mp ((div_eq_zero_iff.mp hh).resolve_right (sub_ne_zero.mpr hpos.ne'))
  have hg0 : g 0 = f 0 := by
    change Real.exp (-(∫ u in (0 : ℝ)..0, K u)) * f 0 = _
    rw [intervalIntegral.integral_same,neg_zero,Real.exp_zero,one_mul]
  have htEq : H t.1 = ∫ s in (0 : ℝ)..t.1, k s := by
    have hT : uIcc (0 : ℝ) t.1 ⊆ J := by
      rw [uIcc_of_le t.2.1]
      exact Icc_subset_Icc_right t.2.2
    exact intervalIntegral.integral_congr (fun s hs ↦ hKEq s (hT hs))
  calc
    f t.1 = Real.exp (H t.1) * g t.1 := by
      change _ = Real.exp (H t.1) * (Real.exp (-H t.1) * f t.1)
      rw [← mul_assoc,← Real.exp_add,add_neg_cancel,Real.exp_zero,one_mul]
    _ = _ := by rw [hEq,hg0,htEq]

end CannasHarness.Smooth.Ch10GrayScalarTransportRepair
