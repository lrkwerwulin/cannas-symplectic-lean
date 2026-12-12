import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 3500000
noncomputable section
open Set Filter Topology Complex ComplexConjugate
open scoped RealInnerProductSpace
namespace CannasHarness.Smooth.Ch05NativePlaneReflection

/-- Actual Euclidean mirror reflection across the unit tangent line. -/
def tangentReflection (t a:ℂ):ℂ := (2*inner ℝ a t) • t-a

/-- In actual rotated Euclidean coordinates the tangent mirror is complex
conjugation. No reflection formula is a premise. -/
theorem reflection_rotated (t a:ℂ) (ht:‖t‖=1) :
    tangentReflection t a * conj t=conj (a*conj t) := by
  have hu:t*conj t=1 := by rw [Complex.mul_conj',ht];norm_num
  have hi:inner ℝ a t=(a*conj t).re := by
    rw [real_inner_comm,Complex.inner]
  calc
    tangentReflection t a*conj t=
        (((2*inner ℝ a t:ℝ):ℂ)*(t*conj t)-a*conj t) := by
      simp only [tangentReflection,Complex.real_smul]
      ring
    _=(((2*(a*conj t).re:ℝ):ℂ)-a*conj t) := by rw [hu,hi,mul_one]
    _=conj (a*conj t) := by apply Complex.ext <;> simp <;> ring

/-- A true tangent mirror preserves the tangential component. -/
theorem reflection_inner (t a:ℂ) (ht:‖t‖=1) :
    inner ℝ (tangentReflection t a) t=inner ℝ a t := by
  rw [tangentReflection,inner_sub_left,real_inner_smul_left,
    real_inner_self_eq_norm_sq,ht]
  ring

/-- A true tangent mirror preserves actual Euclidean speed. -/
theorem reflection_norm (t a:ℂ) (ht:‖t‖=1) : ‖tangentReflection t a‖=‖a‖ := by
  have h:=congrArg norm (reflection_rotated t a ht)
  simpa only [norm_mul,Complex.norm_conj,ht,mul_one] using h

/-- Two genuine unit plane directions with equal tangential components
are either the SAME direction or actual mirror reflections. -/
theorem unit_projection_dichotomy (t a b:ℂ) (ht:‖t‖=1) (ha:‖a‖=1) (hb:‖b‖=1)
    (hp:inner ℝ a t=inner ℝ b t) : b=a ∨ b=tangentReflection t a := by
  let A:=a*conj t
  let B:=b*conj t
  have hA:‖A‖=1 := by simp only [A,norm_mul,Complex.norm_conj,ha,ht,one_mul]
  have hB:‖B‖=1 := by simp only [B,norm_mul,Complex.norm_conj,hb,ht,one_mul]
  have hre:A.re=B.re := by
    change (a*conj t).re=(b*conj t).re
    simpa only [←Complex.inner,real_inner_comm] using hp
  have hAs:=Complex.normSq_eq_norm_sq A
  have hBs:=Complex.normSq_eq_norm_sq B
  rw [Complex.normSq_apply,hA] at hAs
  rw [Complex.normSq_apply,hB] at hBs
  have him:B.im^2=A.im^2 := by
    rw [hre] at hAs
    nlinarith
  have ht0:t≠0 := by intro h;rw [h,norm_zero] at ht;norm_num at ht
  have hct0:conj t≠0 := by simpa using ht0
  rcases eq_or_eq_neg_of_sq_eq_sq _ _ him with he|he
  · left
    apply mul_right_cancel₀ hct0
    exact Complex.ext hre.symm he
  · right
    apply mul_right_cancel₀ hct0
    calc
      b*conj t=conj A := Complex.ext hre.symm he
      _=tangentReflection t a*conj t := (reflection_rotated t a ht).symm

/-- Once actual geometry excludes straight passage, tangential matching
is EXACTLY specular reflection, not merely a necessary condition. -/
theorem reflection_iff_matching (t a b:ℂ) (ht:‖t‖=1) (ha:‖a‖=1) (hb:‖b‖=1)
    (hne:b≠a) : inner ℝ a t=inner ℝ b t ↔ b=tangentReflection t a := by
  constructor
  · intro hp
    exact (unit_projection_dichotomy t a b ht ha hb hp).resolve_left hne
  · intro h
    rw [h,reflection_inner t a ht]

/-- The non-straight unit reflection really lies in the OPEN billiard
velocity interval; grazing is ruled out, not an input hypothesis. -/
theorem reflection_nongrazing (t a b:ℂ) (ht:‖t‖=1) (ha:‖a‖=1)
    (hne:b≠a) (hr:b=tangentReflection t a) :
    (-1:ℝ) < inner ℝ a t ∧ inner ℝ a t < 1 := by
  let A:=a*conj t
  have hA:‖A‖=1 := by simp only [A,norm_mul,Complex.norm_conj,ha,ht,one_mul]
  have ht0:t≠0 := by intro h;rw [h,norm_zero] at ht;norm_num at ht
  have hct0:conj t≠0 := by simpa using ht0
  have him:A.im≠0 := by
    intro h
    apply hne
    apply mul_right_cancel₀ hct0
    rw [hr,reflection_rotated t a ht]
    change conj A=A
    exact Complex.ext (by simp) (by simp only [conj_im,h,neg_zero])
  have hs:=Complex.normSq_eq_norm_sq A
  rw [Complex.normSq_apply,hA] at hs
  have hi:inner ℝ a t=A.re := by rw [real_inner_comm,Complex.inner]
  rw [hi]
  have hsq:A.re^2<1 := by nlinarith [sq_pos_of_ne_zero him]
  constructor <;> nlinarith [sq_nonneg (A.re-1),sq_nonneg (A.re+1)]

#print axioms reflection_rotated
#print axioms reflection_inner
#print axioms reflection_norm
#print axioms unit_projection_dichotomy
#print axioms reflection_iff_matching
#print axioms reflection_nongrazing
end CannasHarness.Smooth.Ch05NativePlaneReflection
