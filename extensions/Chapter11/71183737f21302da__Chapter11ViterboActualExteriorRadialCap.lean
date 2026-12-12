import CannasHarness.Chapter11ViterboActualCriticalActionDensity
import CannasHarness.Chapter11ViterboActualSmoothPlateauProfile
import Mathlib.Analysis.InnerProductSpace.Calculus

/-! Explicit quadratic completion outside a collar: its action
density is everywhere nonpositive after placing it above a sufficiently
high plateau. Hence positive action in the original dual minimax
cannot be accounted for by the auxiliary exterior radial tail. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2900000
set_option synthInstance.maxHeartbeats 420000
noncomputable section
open Set Function Filter MeasureTheory
open scoped ContDiff RealInnerProductSpace

namespace CannasHarness.Smooth.Ch11ViterboActualExteriorRadialCap
open Ch11ViterboActualSmoothPlateauProfile Ch11ViterboActualCriticalActionDensity
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

def actualViterboExteriorRadialH (B a C : ℝ) (x : E) : ℝ :=
  C+actualViterboFlatRadialProfile a (‖x‖^2-B+1)

def actualViterboExteriorRadialP (B a : ℝ) (x : E) : E :=
  (2*a*actualViterboRamp (‖x‖^2-B+1))•x

theorem actual_viterbo_exterior_radial_H_smooth (B a C : ℝ) :
    ContDiff ℝ ∞ (actualViterboExteriorRadialH (E:=E) B a C) :=
  contDiff_const.add ((actual_viterbo_flat_profile_contDiff a).comp
    (((contDiff_norm_sq ℝ).sub contDiff_const).add contDiff_const))

theorem actual_viterbo_exterior_radial_H_actual_gradient (B a C : ℝ) (x : E) :
    HasFDerivAt (actualViterboExteriorRadialH B a C)
      (innerSL ℝ (actualViterboExteriorRadialP B a x)) x := by
  let s : E→ℝ := fun y=>‖y‖^2-B+1
  have hS : HasFDerivAt s ((2:ℝ)•innerSL ℝ x) x := by
    exact (by simpa only [two_smul] using
      ((hasStrictFDerivAt_norm_sq x).hasFDerivAt.sub_const B).add_const (1:ℝ))
  have h := ((actual_viterbo_flat_profile_hasDerivAt a (s x)).comp_hasFDerivAt x hS).const_add C
  have hL : (a*actualViterboRamp (s x))•((2:ℝ)•innerSL ℝ x)=
      innerSL ℝ (actualViterboExteriorRadialP B a x) := by
    apply ContinuousLinearMap.ext
    intro v
    change (a*actualViterboRamp (s x))*(2*inner ℝ x v)=
      inner ℝ ((2*a*actualViterboRamp (s x))•x) v
    rw [real_inner_smul_left]
    ring
  change HasFDerivAt (actualViterboExteriorRadialH B a C)
    ((a*actualViterboRamp (s x))•((2:ℝ)•innerSL ℝ x)) x at h
  rwa [hL] at h

omit [InnerProductSpace ℝ E] in
theorem actual_viterbo_exterior_H_at_least_plateau (B a C : ℝ) (ha : 0<a) (x : E) :
    C≤actualViterboExteriorRadialH B a C x := by
  let s := ‖x‖^2-B+1
  have hF : 0≤actualViterboFlatRadialProfile a s := by
    by_cases hs : s≤1
    · rw [actual_viterbo_flat_profile_zero a hs]
    · exact (actual_viterbo_flat_profile_pos a ha (lt_of_not_ge hs)).le
  exact le_add_of_nonneg_right hF

theorem actual_viterbo_exterior_radial_plateau (B a C : ℝ) (x : E) (hx : ‖x‖^2≤B) :
    actualViterboExteriorRadialH B a C x=C ∧ actualViterboExteriorRadialP B a x=0 := by
  have hS : ‖x‖^2-B+1≤1 := by linarith only [hx]
  constructor
  · rw [actualViterboExteriorRadialH,actual_viterbo_flat_profile_zero a hS,add_zero]
  · rw [actualViterboExteriorRadialP,actual_viterbo_ramp_zero hS,mul_zero,zero_smul]

theorem actual_viterbo_exterior_radial_exact_quadratic_tail (B a C : ℝ) (x : E)
    (hx : B+1≤‖x‖^2) :
    actualViterboExteriorRadialH B a C x=
      a*‖x‖^2+(C+actualViterboFlatRadialProfile a 2-a*(B+1)) ∧
      actualViterboExteriorRadialP B a x=(2*a)•x := by
  have hS : 2≤‖x‖^2-B+1 := by linarith only [hx]
  constructor
  · rw [actualViterboExteriorRadialH,actual_viterbo_flat_profile_exact_tail a hS]
    ring
  · rw [actualViterboExteriorRadialP,actual_viterbo_ramp_one hS,mul_one]

theorem actual_viterbo_exterior_radial_action_nonpositive (B a C : ℝ) (ha : 0<a)
    (hC : a*(B+1)≤C) (x : E) :
    actualViterboCriticalActionDensity (actualViterboExteriorRadialH B a C)
      (actualViterboExteriorRadialP B a) x≤0 := by
  by_cases hx : B+1≤‖x‖^2
  · obtain ⟨hH,hP⟩ := actual_viterbo_exterior_radial_exact_quadratic_tail B a C x hx
    have hF : 0<actualViterboFlatRadialProfile a 2 :=
      actual_viterbo_flat_profile_pos a ha (by norm_num)
    rw [actualViterboCriticalActionDensity,hH,hP,real_inner_smul_left,real_inner_self_eq_norm_sq]
    linarith only [hC,hF]
  · let s := ‖x‖^2-B+1
    have hRamp : actualViterboRamp s≤1 := Real.smoothTransition.le_one _
    have hPos : 0≤a*‖x‖^2 := mul_nonneg ha.le (sq_nonneg _)
    have hub : (a*‖x‖^2)*actualViterboRamp s≤a*(B+1) := by
      calc
        _≤(a*‖x‖^2)*1 := mul_le_mul_of_nonneg_left hRamp hPos
        _=a*‖x‖^2 := mul_one _
        _≤_ := mul_le_mul_of_nonneg_left (le_of_not_ge hx) ha.le
    have hHC := actual_viterbo_exterior_H_at_least_plateau B a C ha x
    rw [actualViterboCriticalActionDensity,actualViterboExteriorRadialP,
      real_inner_smul_left,real_inner_self_eq_norm_sq]
    change (1/2:ℝ)*((2*a*actualViterboRamp s)*‖x‖^2)-
      actualViterboExteriorRadialH B a C x≤0
    linarith only [hC,hub,hHC,show (1/2:ℝ)*((2*a*actualViterboRamp s)*‖x‖^2)=
      (a*‖x‖^2)*actualViterboRamp s from by ring]

#print axioms actual_viterbo_exterior_radial_H_actual_gradient
#print axioms actual_viterbo_exterior_radial_exact_quadratic_tail
#print axioms actual_viterbo_exterior_radial_action_nonpositive
end CannasHarness.Smooth.Ch11ViterboActualExteriorRadialCap

