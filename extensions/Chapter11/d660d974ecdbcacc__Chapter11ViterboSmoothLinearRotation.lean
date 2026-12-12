import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Algebra.Ring.Periodic
import Mathlib.Tactic.Module

/-! Exact evolution and nonresonant monodromy of the genuine
periodic linear operator in Viterbo 1987 §2. This is the smooth
category and does not assert a Sobolev completion. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 36000000
noncomputable section
open Set Filter Function Topology MeasureTheory
open scoped ContDiff

namespace CannasHarness.Smooth.Ch11ViterboSmoothLinearRotation
open ContinuousLinearMap
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

def actualViterboRotation (J : E→L[ℝ]E) (t : ℝ) : E→L[ℝ]E :=
  Real.cos t • ContinuousLinearMap.id ℝ E + Real.sin t • J

theorem actual_viterbo_rotation_eval (J : E→L[ℝ]E) (t : ℝ) (v : E) :
    actualViterboRotation J t v=Real.cos t • v+Real.sin t • J v := rfl

@[simp] theorem actual_viterbo_rotation_zero (J : E→L[ℝ]E) :
    actualViterboRotation J 0=ContinuousLinearMap.id ℝ E := by simp [actualViterboRotation]

theorem actual_viterbo_rotation_add (J : E→L[ℝ]E)
    (hJ : ∀ v,J (J v)=-v) (s t : ℝ) :
    (actualViterboRotation J s).comp (actualViterboRotation J t)=
      actualViterboRotation J (s+t) := by
  apply ContinuousLinearMap.ext
  intro v
  simp only [ContinuousLinearMap.comp_apply,actual_viterbo_rotation_eval,map_add,map_smul,hJ,
    Real.cos_add,Real.sin_add]
  module

theorem actual_viterbo_rotation_left_inverse (J : E→L[ℝ]E)
    (hJ : ∀ v,J (J v)=-v) (t : ℝ) (v : E) :
    actualViterboRotation J (-t) (actualViterboRotation J t v)=v := by
  have h := actual_viterbo_rotation_add J hJ (-t) t
  rw [neg_add_cancel,actual_viterbo_rotation_zero] at h
  exact congrArg (fun L : E→L[ℝ]E=>L v) h

theorem actual_viterbo_rotation_derivative (J : E→L[ℝ]E)
    (hJ : ∀ v,J (J v)=-v) (k t : ℝ) :
    HasDerivAt (fun s=>actualViterboRotation J (k*s))
      (k • J.comp (actualViterboRotation J (k*t))) t := by
  let I := ContinuousLinearMap.id ℝ E
  have hJac : J.comp J=-I := by
    apply ContinuousLinearMap.ext
    exact hJ
  have hk : HasDerivAt (fun s : ℝ=>k*s) k t := by
    simpa only [id_eq,mul_one] using (hasDerivAt_id t).const_mul k
  have hc : HasDerivAt (fun s=>Real.cos (k*s)) (-Real.sin (k*t)*k) t :=
    (Real.hasDerivAt_cos (k*t)).comp t hk
  have hs : HasDerivAt (fun s=>Real.sin (k*s)) (Real.cos (k*t)*k) t :=
    (Real.hasDerivAt_sin (k*t)).comp t hk
  have h := (hc.smul_const I).add (hs.smul_const J)
  have he : (-Real.sin (k*t)*k) • I+(Real.cos (k*t)*k) • J=
      k • J.comp (actualViterboRotation J (k*t)) := by
    apply ContinuousLinearMap.ext
    intro v
    change (-Real.sin (k*t)*k) • v+(Real.cos (k*t)*k) • J v=
      k • J (Real.cos (k*t) • v+Real.sin (k*t) • J v)
    rw [map_add,map_smul,map_smul,hJ]
    module
  exact he ▸ h

theorem actual_viterbo_rotation_smooth (J : E→L[ℝ]E) (k : ℝ) :
    ContDiff ℝ ∞ (fun t=>actualViterboRotation J (k*t)) :=
  (Real.contDiff_cos.comp (contDiff_const.mul contDiff_id)).smul contDiff_const |>.add
    ((Real.contDiff_sin.comp (contDiff_const.mul contDiff_id)).smul contDiff_const)

def actualViterboMonodromy (J : E→L[ℝ]E) (a : ℝ) : E→L[ℝ]E :=
  actualViterboRotation J a-ContinuousLinearMap.id ℝ E

def actualViterboMonodromyNumerator (J : E→L[ℝ]E) (a : ℝ) : E→L[ℝ]E :=
  (Real.cos a-1) • ContinuousLinearMap.id ℝ E-Real.sin a • J

def actualViterboSpectralDenom (a : ℝ) : ℝ := (Real.cos a-1)^2+(Real.sin a)^2

theorem actual_viterbo_monodromy_eval (J : E→L[ℝ]E) (a : ℝ) (u : E) :
    actualViterboMonodromy J a u=(Real.cos a-1) • u+Real.sin a • J u := by
  change (Real.cos a • u+Real.sin a • J u)-u=_
  module

theorem actual_viterbo_monodromy_numerator_eval (J : E→L[ℝ]E) (a : ℝ) (u : E) :
    actualViterboMonodromyNumerator J a u=(Real.cos a-1) • u-Real.sin a • J u := rfl

theorem actual_viterbo_spectral_denominator_pos {a : ℝ}
    (h : Real.cos a≠1 ∨ Real.sin a≠0) : 0<actualViterboSpectralDenom a := by
  unfold actualViterboSpectralDenom
  rcases h with ha|ha
  · exact add_pos_of_pos_of_nonneg (sq_pos_of_ne_zero (sub_ne_zero.mpr ha)) (sq_nonneg _)
  · exact add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_of_ne_zero ha)

theorem actual_viterbo_monodromy_mul_numerator (J : E→L[ℝ]E)
    (hJ : ∀v,J (J v)=-v) (a : ℝ) (u : E) :
    actualViterboMonodromy J a (actualViterboMonodromyNumerator J a u)=
      actualViterboSpectralDenom a • u := by
  rw [actual_viterbo_monodromy_eval,actual_viterbo_monodromy_numerator_eval,map_sub,map_smul,map_smul,hJ]
  unfold actualViterboSpectralDenom
  module

theorem actual_viterbo_numerator_mul_monodromy (J : E→L[ℝ]E)
    (hJ : ∀v,J (J v)=-v) (a : ℝ) (u : E) :
    actualViterboMonodromyNumerator J a (actualViterboMonodromy J a u)=
      actualViterboSpectralDenom a • u := by
  rw [actual_viterbo_monodromy_numerator_eval,actual_viterbo_monodromy_eval,map_add,map_smul,map_smul,hJ]
  unfold actualViterboSpectralDenom
  module

def actualViterboMonodromyInverse (J : E→L[ℝ]E) (a : ℝ) : E→L[ℝ]E :=
  (actualViterboSpectralDenom a)⁻¹ • actualViterboMonodromyNumerator J a

theorem actual_viterbo_monodromy_right_inverse (J : E→L[ℝ]E)
    (hJ : ∀v,J (J v)=-v) {a : ℝ} (ha : Real.cos a≠1 ∨ Real.sin a≠0) (u : E) :
    actualViterboMonodromy J a (actualViterboMonodromyInverse J a u)=u := by
  change actualViterboMonodromy J a
    ((actualViterboSpectralDenom a)⁻¹ • actualViterboMonodromyNumerator J a u)=u
  rw [map_smul,actual_viterbo_monodromy_mul_numerator J hJ,smul_smul,
    inv_mul_cancel₀ (actual_viterbo_spectral_denominator_pos ha).ne',one_smul]

theorem actual_viterbo_monodromy_left_inverse (J : E→L[ℝ]E)
    (hJ : ∀v,J (J v)=-v) {a : ℝ} (ha : Real.cos a≠1 ∨ Real.sin a≠0) (u : E) :
    actualViterboMonodromyInverse J a (actualViterboMonodromy J a u)=u := by
  change (actualViterboSpectralDenom a)⁻¹ •
    actualViterboMonodromyNumerator J a (actualViterboMonodromy J a u)=u
  rw [actual_viterbo_numerator_mul_monodromy J hJ,smul_smul,
    inv_mul_cancel₀ (actual_viterbo_spectral_denominator_pos ha).ne',one_smul]

#print axioms actual_viterbo_rotation_add
#print axioms actual_viterbo_rotation_derivative
#print axioms actual_viterbo_monodromy_left_inverse
#print axioms actual_viterbo_monodromy_right_inverse
end CannasHarness.Smooth.Ch11ViterboSmoothLinearRotation

